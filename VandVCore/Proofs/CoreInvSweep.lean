module

public import VandVCore.Proofs.CoreInvSweepHelpers

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

theorem list_filter_nodup_eq_singleton
    {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) {xs : List α} {a : α} {k : β}
    (hNd : (xs.map f).Nodup) (ha : a ∈ xs) (hk : f a = k) :
    xs.filter (fun x => f x == k) = [a] := by
  induction xs with
  | nil => cases ha
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | hIn
    · simp only [hk, beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      apply List.filter_eq_nil_iff.mpr
      intro z hz hbeq
      have heq := beq_iff_eq.mp hbeq
      exact hNd.1 (List.mem_map.mpr ⟨z, hz, heq.trans hk.symm⟩)
    · have hne : (f y == k) = false := by
        cases h : (f y == k) with
        | false => rfl
        | true =>
          exfalso; have heq := beq_iff_eq.mp h
          exact hNd.1 (List.mem_map.mpr ⟨a, hIn, hk.trans heq.symm⟩)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hNd.2 hIn

theorem list_filter_eq_nil_of_forall_ne
    {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) {xs : List α} {k : β}
    (h : ∀ x ∈ xs, f x ≠ k) :
    xs.filter (fun x => f x == k) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx hbeq => h x hx (beq_iff_eq.mp hbeq)

theorem seenOccAuthors_eq_of_same_seen
    {led1 led0 : RepoLedger}
    (hCA : led1.changeAuthors = led0.changeAuthors)
    (hNd1 : (led1.sm1.map (·.source)).Nodup) (hNd0 : (led0.sm1.map (·.source)).Nodup)
    (hSrcs : ∀ r0 ∈ led0.sm1, ∃ r1 ∈ led1.sm1, r1.source = r0.source)
    (hSeen : ∀ r1 ∈ led1.sm1, ∃ r0 ∈ led0.sm1, r1.source = r0.source ∧ r1.seenOccurrences = r0.seenOccurrences)
    (src : DefectSource) :
    (led1.sm1.filter fun r => r.source == src).flatMap (fun r => r.seenOccurrences.toList.flatMap fun occ => lookupLedgerAuthors led1 occ []) =
    (led0.sm1.filter fun r => r.source == src).flatMap (fun r => r.seenOccurrences.toList.flatMap fun occ => lookupLedgerAuthors led0 occ []) := by
  have hL : ∀ occ, lookupLedgerAuthors led1 occ [] = lookupLedgerAuthors led0 occ [] := by
    intro occ; unfold lookupLedgerAuthors; dsimp only; rw [hCA]
  cases hF0 : led0.sm1.find? (fun r => r.source == src) with
  | none =>
    have hNone0 : ∀ r0 ∈ led0.sm1, r0.source ≠ src := fun r0 hr0 heq =>
      absurd (beq_iff_eq.mpr heq) (List.find?_eq_none.mp hF0 r0 hr0)
    have hNone1 : ∀ r1 ∈ led1.sm1, r1.source ≠ src := fun r1 hr1 heq => by
      obtain ⟨r0, hr0, hsr, _⟩ := hSeen r1 hr1
      exact hNone0 r0 hr0 (hsr.symm.trans heq)
    rw [list_filter_eq_nil_of_forall_ne (fun r : SM1Record => r.source) hNone1,
        list_filter_eq_nil_of_forall_ne (fun r : SM1Record => r.source) hNone0]; rfl
  | some r0 =>
    have hr0In := List.mem_of_find?_eq_some hF0
    have hr0Src : r0.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hF0)
    obtain ⟨r1, hr1In, hsr1⟩ := hSrcs r0 hr0In
    obtain ⟨r0', hr0'In, hsr0', hso0'⟩ := hSeen r1 hr1In
    have hEq0 := mem_eq_of_map_nodup hNd0 hr0'In hr0In (hsr0'.symm.trans hsr1); subst hEq0
    rw [list_filter_nodup_eq_singleton (fun r : SM1Record => r.source) hNd1 hr1In (hsr1.trans hr0Src),
        list_filter_nodup_eq_singleton (fun r : SM1Record => r.source) hNd0 hr0In hr0Src]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hso0']
    apply list_flatMap_congr; intro occ _; exact hL occ

theorem evaluateSingleProposal_led_br_congr
    {runs : List BranchRunState} {led1 led0 : RepoLedger} {br1 br0 : BranchRunState}
    {sweptHead : CommitSha} {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record}
    {prop : PersistedClosureProposal}
    (hRepo : led1.repo = led0.repo) (hOwn : led1.ownership = led0.ownership)
    (hCA : led1.changeAuthors = led0.changeAuthors) (hEj : led1.ejectedDefects = led0.ejectedDefects)
    (hNd1 : (led1.sm1.map (·.source)).Nodup) (hNd0 : (led0.sm1.map (·.source)).Nodup)
    (hSm1Nd : (sm1s.map (·.source)).Nodup)
    (hSrcs : ∀ r0 ∈ led0.sm1, ∃ r1 ∈ led1.sm1, r1.source = r0.source)
    (hSeen : ∀ r1 ∈ led1.sm1, ∃ r0 ∈ led0.sm1, r1.source = r0.source ∧ r1.seenOccurrences = r0.seenOccurrences)
    (hStateOrRisk : ∀ r1 ∈ led1.sm1, ∀ r0 ∈ led0.sm1, r1.source = r0.source →
      r1.state = r0.state ∨
      ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh))
    (hAccRisk : ∀ r1 ∈ led1.sm1, (∃ a rat, r1.state = .ownerAcceptedRisk a rat) → r1 ∈ sm1s)
    (hRunId : br1.runId = br0.runId) (hCh : br1.changes = br0.changes)
    (hEjCh : br1.ejectedChanges = br0.ejectedChanges)
    (hVer : br1.verifiedUpstreamCommits = br0.verifiedUpstreamCommits) :
    evaluateSingleProposal runs led1 br1 sweptHead defs sm1s expSm1s prop =
    evaluateSingleProposal runs led0 br0 sweptHead defs sm1s expSm1s prop := by
  have hLookup : ∀ occ extra, lookupLedgerAuthors led1 occ extra = lookupLedgerAuthors led0 occ extra := by
    intro occ extra; unfold lookupLedgerAuthors; dsimp only; rw [hCA]
  have hAct : ∀ occ, activeAuthorsForOccurrence led1 br1 occ = activeAuthorsForOccurrence led0 br0 occ := by
    intro occ; unfold activeAuthorsForOccurrence; rw [hCh, hEjCh, hLookup]
  have hElim : ∀ src, activeAuthorsForSourceAcrossRuns runs led1 br1 defs src =
      activeAuthorsForSourceAcrossRuns runs led0 br0 defs src := by
    intro src; unfold activeAuthorsForSourceAcrossRuns; dsimp only
    rw [hRunId, hEj]
    have hCur : (defs.filter fun d => d.source == src).flatMap (fun d => activeAuthorsForOccurrence led1 br1 d.attributedChanges) =
        (defs.filter fun d => d.source == src).flatMap (fun d => activeAuthorsForOccurrence led0 br0 d.attributedChanges) :=
      list_flatMap_congr fun d _ => hAct d.attributedChanges
    have hOth : (runs.filter fun b => !b.phase.isTerminal && b.runId != br0.runId).flatMap
          (fun b => (b.defects.filter fun d => d.source == src).flatMap fun d => activeAuthorsForOccurrence led1 b d.attributedChanges) =
        (runs.filter fun b => !b.phase.isTerminal && b.runId != br0.runId).flatMap
          (fun b => (b.defects.filter fun d => d.source == src).flatMap fun d => activeAuthorsForOccurrence led0 b d.attributedChanges) :=
      list_flatMap_congr fun b _ => list_flatMap_congr fun d _ => by unfold activeAuthorsForOccurrence; exact hLookup _ _
    have hEjA : (led0.ejectedDefects.filter fun d => d.source == src).flatMap (fun d => lookupLedgerAuthors led1 d.attributedChanges []) =
        (led0.ejectedDefects.filter fun d => d.source == src).flatMap (fun d => lookupLedgerAuthors led0 d.attributedChanges []) :=
      list_flatMap_congr fun d _ => hLookup _ _
    have hSeenEq := seenOccAuthors_eq_of_same_seen hCA hNd1 hNd0 hSrcs hSeen src
    rw [hCur, hOth, hEjA, hSeenEq]
  have hDefRuns : ∀ src pred, defectsAuthorsForSourceInRuns runs led1 src pred =
      defectsAuthorsForSourceInRuns runs led0 src pred := by
    intro src pred; unfold defectsAuthorsForSourceInRuns; dsimp only; rw [hEj]
    have h1 : (led0.ejectedDefects.filter fun d => d.source == src && pred d).flatMap (fun d => lookupLedgerAuthors led1 d.attributedChanges []) =
        (led0.ejectedDefects.filter fun d => d.source == src && pred d).flatMap (fun d => lookupLedgerAuthors led0 d.attributedChanges []) :=
      list_flatMap_congr fun d _ => hLookup _ _
    have h2 : runs.flatMap (fun b => (b.defects.filter fun d => d.source == src && pred d).flatMap
          fun d => lookupLedgerAuthors led1 d.attributedChanges (b.changes ++ b.ejectedChanges)) =
        runs.flatMap (fun b => (b.defects.filter fun d => d.source == src && pred d).flatMap
          fun d => lookupLedgerAuthors led0 d.attributedChanges (b.changes ++ b.ejectedChanges)) :=
      list_flatMap_congr fun b _ => list_flatMap_congr fun d _ => hLookup _ _
    rw [h1, h2]
  have hSrcWide : ∀ src sm, sourceWideAuthorsInRuns runs led1 src sm =
      sourceWideAuthorsInRuns runs led0 src sm := by
    intro src sm; unfold sourceWideAuthorsInRuns; dsimp only; rw [hEj]
    have h1 : (runs.filter fun b => !b.phase.isTerminal).flatMap
          (fun b => (b.defects.filter fun d => d.source == src).flatMap
            fun d => lookupLedgerAuthors led1 d.attributedChanges (b.changes ++ b.ejectedChanges)) =
        (runs.filter fun b => !b.phase.isTerminal).flatMap
          (fun b => (b.defects.filter fun d => d.source == src).flatMap
            fun d => lookupLedgerAuthors led0 d.attributedChanges (b.changes ++ b.ejectedChanges)) :=
      list_flatMap_congr fun b _ => list_flatMap_congr fun d _ => hLookup _ _
    have h2 : (led0.ejectedDefects.filter fun d => d.source == src).flatMap (fun d => lookupLedgerAuthors led1 d.attributedChanges []) =
        (led0.ejectedDefects.filter fun d => d.source == src).flatMap (fun d => lookupLedgerAuthors led0 d.attributedChanges []) :=
      list_flatMap_congr fun d _ => hLookup _ _
    have h3 : sm.seenOccurrences.toList.flatMap (fun occ => lookupLedgerAuthors led1 occ []) =
        sm.seenOccurrences.toList.flatMap (fun occ => lookupLedgerAuthors led0 occ []) :=
      list_flatMap_congr fun occ _ => hLookup _ _
    rw [h1, h2, h3]
  have hFindSm1None : ∀ src, findSM1? led1.sm1 src = none → findSM1? led0.sm1 src = none := by
    intro src hf1
    cases hf0 : findSM1? led0.sm1 src with
    | none => rfl
    | some r0 =>
      exfalso
      obtain ⟨r1, hr1, hsr1⟩ := hSrcs r0 (List.mem_of_find?_eq_some hf0)
      have hr0s : r0.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hf0)
      exact absurd (beq_iff_eq.mpr (hsr1.trans hr0s)) (List.find?_eq_none.mp hf1 r1 hr1)
  have hFindSm1Some : ∀ src r1, findSM1? led1.sm1 src = some r1 →
      ∃ r0, findSM1? led0.sm1 src = some r0 ∧ r1 ∈ led1.sm1 ∧ r1.source = src ∧
        (r1.state = r0.state ∨
          ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh)) := by
    intro src r1 hf1
    have hr1In := List.mem_of_find?_eq_some hf1
    have hr1s : r1.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hf1)
    obtain ⟨r0, hr0In, hsr10, _⟩ := hSeen r1 hr1In
    have hf0 : findSM1? led0.sm1 src = some r0 := by
      unfold findSM1?; rw [← hr1s, hsr10]; exact find?_eq_some_of_mem_nodup hNd0 hr0In
    exact ⟨r0, hf0, hr1In, hr1s, hStateOrRisk r1 hr1In r0 hr0In hsr10⟩
  have hInst : ∀ d authors isExp,
      evalInstanceProposal led1 sweptHead d authors prop isExp =
      evalInstanceProposal led0 sweptHead d authors prop isExp := by
    intro d authors isExp; unfold evalInstanceProposal
    cases prop.instanceAction with
    | fixedBeforeLanding => dsimp only; rw [hRepo, hOwn]
    | requestScopedShippedException _ => dsimp only; rw [hOwn, hRepo]
  have hSys : ∀ d sm authors elimA isExp instCl, sm ∈ sm1s → sm.source = d.source →
      evalSystemicProposal runs led1 br1 sweptHead d sm authors elimA sm1s expSm1s prop isExp instCl =
      evalSystemicProposal runs led0 br0 sweptHead d sm authors elimA sm1s expSm1s prop isExp instCl := by
    intro d sm authors elimA isExp instCl hsmIn hsmSrc
    unfold evalSystemicProposal
    split
    · rfl
    · cases prop.systemicAction with
      | keepStanding =>
        dsimp only; unfold evalKeepStandingSystemic
        cases hsmSt : sm.state with
        | ownerAcceptedRisk _ _ => dsimp only; rw [hOwn]
        | eliminatedUpstream _ _ _ =>
          dsimp only; rw [hOwn]
          cases hf1 : findSM1? led1.sm1 d.source with
          | none => rw [hFindSm1None d.source hf1]
          | some r1 =>
            obtain ⟨r0, hf0, _, _, hst⟩ := hFindSm1Some d.source r1 hf1
            rw [hf0]; dsimp only
            rcases r1 with ⟨s1, st1, so1, ri1, wm1, ct1, tv1⟩
            rcases r0 with ⟨s0, st0, so0, ri0, wm0, ct0, tv0⟩
            dsimp only at hst ⊢
            rcases hst with rfl | ⟨⟨a, rat, rfl⟩, hr0Ne⟩
            · rfl
            · cases st0 with
              | eliminatedUpstream f c sh => exact absurd rfl (hr0Ne f c sh)
              | defectDetected | deferredActive _ _ _ | deferredExpired _ _
              | eliminationFalsified _ _ | ownerAcceptedRisk _ _ | reopenedByOwner _ _ _ => rfl
        | deferredActive b c o =>
          dsimp only; rw [hOwn]
          cases hf1 : findSM1? led1.sm1 d.source with
          | none => rw [hFindSm1None d.source hf1]
          | some r1 =>
            obtain ⟨r0, hf0, hr1In, hr1s, hst⟩ := hFindSm1Some d.source r1 hf1
            rw [hf0]; dsimp only
            rcases hst with hstEq | ⟨⟨a, rat, hr1St⟩, _⟩
            · rcases r1 with ⟨s1, st1, so1, ri1, wm1, ct1, tv1⟩
              rcases r0 with ⟨s0, st0, so0, ri0, wm0, ct0, tv0⟩
              dsimp only at hstEq ⊢; rw [hstEq]
            · exfalso
              have hr1InS : r1 ∈ sm1s := hAccRisk r1 hr1In ⟨a, rat, hr1St⟩
              have hEq := mem_eq_of_map_nodup hSm1Nd hr1InS hsmIn (hr1s.trans hsmSrc.symm)
              rw [hEq, hsmSt] at hr1St; cases hr1St
        | defectDetected | eliminationFalsified _ _ | deferredExpired _ _ | reopenedByOwner _ _ _ => rfl
      | proposeEliminatedUpstream _ _ =>
        dsimp only; unfold evalProposeEliminatedSystemic
        rw [hOwn, hVer]
      | proposeDeferredWithinBounds _ => dsimp only; unfold evalProposeDeferredSystemic; rw [hOwn]
      | requestOwnerAcceptedRisk _ =>
        dsimp only; split
        · rw [hOwn]
          cases validatePersistedAuthorityRecord led0.ownership prop.certifierRecord true authors false with
          | error _ => rfl
          | ok u =>
            cases u; dsimp only
            unfold validateOwnerAcceptedRiskCrossBranch; dsimp only
            rw [hOwn, hSrcWide, hDefRuns]
        · rfl
  unfold evaluateSingleProposal
  cases defs.find? (fun x => x.defectId == prop.defectId) with
  | none => rfl
  | some d =>
    dsimp only
    rw [hAct, hElim, hOwn]
    have hTail : ∀ (reqO bE : Bool) (cA : List ActorId),
        (match validatePersistedAuthorityRecord led0.ownership prop.certifierRecord reqO cA bE with
         | Except.error err => Except.error err
         | Except.ok () =>
           match findSM1? sm1s d.source with
           | none => Except.error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
           | some sm =>
             match evalInstanceProposal led1 sweptHead d (activeAuthorsForOccurrence led0 br0 d.attributedChanges) prop
                 (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) with
             | Except.error err => Except.error err
             | Except.ok instRes =>
               match evalSystemicProposal runs led1 br1 sweptHead d sm
                   (activeAuthorsForOccurrence led0 br0 d.attributedChanges)
                   (activeAuthorsForSourceAcrossRuns runs led0 br0 defs d.source)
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
        (match validatePersistedAuthorityRecord led0.ownership prop.certifierRecord reqO cA bE with
         | Except.error err => Except.error err
         | Except.ok () =>
           match findSM1? sm1s d.source with
           | none => Except.error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
           | some sm =>
             match evalInstanceProposal led0 sweptHead d (activeAuthorsForOccurrence led0 br0 d.attributedChanges) prop
                 (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == ResponseOrigin.explicitInteractive) with
             | Except.error err => Except.error err
             | Except.ok instRes =>
               match evalSystemicProposal runs led0 br0 sweptHead d sm
                   (activeAuthorsForOccurrence led0 br0 d.attributedChanges)
                   (activeAuthorsForSourceAcrossRuns runs led0 br0 defs d.source)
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
      intro reqO bE cA
      cases validatePersistedAuthorityRecord led0.ownership prop.certifierRecord reqO cA bE with
      | error _ => rfl
      | ok u =>
        cases u; dsimp only
        cases hfm : findSM1? sm1s d.source with
        | none => rfl
        | some sm =>
          have hsmIn := List.mem_of_find?_eq_some hfm
          have hsmSrc : sm.source = d.source := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == d.source) hfm)
          dsimp only; rw [hInst]
          cases evalInstanceProposal led0 sweptHead d (activeAuthorsForOccurrence led0 br0 d.attributedChanges) prop
              (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive) with
          | error _ => rfl
          | ok instRes => dsimp only; rw [hSys _ _ _ _ _ _ hsmIn hsmSrc]
    exact hTail _ _ _

theorem evaluateSingleProposal_sm1_nodup_and_risk
    {runs : List BranchRunState} {ledger : RepoLedger} {br : BranchRunState} {sweptHead : CommitSha}
    {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record}
    {prop : PersistedClosureProposal} {res : ProposalEvalOutcome}
    (hNd : (sm1s.map (·.source)).Nodup)
    (heval : evaluateSingleProposal runs ledger br sweptHead defs sm1s expSm1s prop = .ok res) :
    (res.sm1s.map (·.source)).Nodup ∧
    (∀ r ∈ sm1s, ∃ r' ∈ res.sm1s, r'.source = r.source) ∧
    (∀ r ∈ sm1s, (∃ a1 r1, r.state = .ownerAcceptedRisk a1 r1) → r ∈ res.sm1s) := by
  unfold evaluateSingleProposal at heval
  cases hfd : defs.find? (fun x => x.defectId == prop.defectId) with
  | none => rw [hfd] at heval; cases heval
  | some d =>
    rw [hfd] at heval; dsimp only at heval
    split at heval
    · cases heval
    · cases hfm : findSM1? sm1s d.source with
      | none => rw [hfm] at heval; cases heval
      | some sm =>
        rw [hfm] at heval; dsimp only at heval
        have hsmIn : sm ∈ sm1s := List.mem_of_find?_eq_some hfm
        split at heval
        · cases heval
        · cases hSys : evalSystemicProposal runs ledger br sweptHead d sm _ _ sm1s expSm1s prop _ _ with
          | error _ => rw [hSys] at heval; cases heval
          | ok sysRes =>
            rw [hSys] at heval; injection heval with heq; subst heq; dsimp only
            have hUp : ∀ (sm' : SM1Record), sm'.source = sm.source →
                (∀ a1 r1, sm.state ≠ .ownerAcceptedRisk a1 r1) →
                ((upsertSM1 sm1s sm').map (·.source)).Nodup ∧
                (∀ r ∈ sm1s, ∃ r' ∈ upsertSM1 sm1s sm', r'.source = r.source) ∧
                (∀ r ∈ sm1s, (∃ a1 r1, r.state = .ownerAcceptedRisk a1 r1) → r ∈ upsertSM1 sm1s sm') := by
              intro sm' hsrc hnr
              refine ⟨upsertSM1_sources_nodup hNd, fun r hr => ?_, fun r hr hrisk => ?_⟩
              · by_cases hs : r.source = sm'.source
                · exact ⟨sm', self_mem_upsertSM1 _ _, hs.symm⟩
                · exact ⟨r, upsertSM1_preserves_other hr hs, rfl⟩
              · have hne : r.source ≠ sm'.source := fun heq => by
                  have hEq := mem_eq_of_map_nodup hNd hr hsmIn (heq.trans hsrc); subst hEq
                  obtain ⟨a1, r1, hst⟩ := hrisk; exact hnr a1 r1 hst
                exact upsertSM1_preserves_other hr hne
            unfold evalSystemicProposal at hSys
            split at hSys
            · injection hSys with e; subst e; exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩
            · cases hsa : prop.systemicAction with
              | keepStanding =>
                rw [hsa] at hSys; injection hSys with e; subst e; unfold evalKeepStandingSystemic
                cases hst : sm.state with
                | ownerAcceptedRisk _ _ =>
                  dsimp only
                  repeat (first | split | exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩)
                | eliminatedUpstream _ _ _ =>
                  dsimp only; split
                  · exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
                  · split
                    · exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩
                    · split
                      · exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
                      · exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩
                | deferredActive _ _ _ =>
                  dsimp only; split
                  · split <;> exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩
                  · exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
                | defectDetected | eliminationFalsified _ _ | deferredExpired _ _ | reopenedByOwner _ _ _ =>
                  exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩
              | proposeEliminatedUpstream _ _ =>
                rw [hsa] at hSys; dsimp only at hSys; unfold evalProposeEliminatedSystemic at hSys
                split at hSys
                · injection hSys with e; subst e; exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩
                · cases hApp : sm1ApplyEliminatedUpstream sm d.attributedChanges d.repairIntroduced _ _ prop.certifierRecord prop.churnAck with
                  | error _ => rw [hApp] at hSys; cases hSys
                  | ok out =>
                    rcases out with ⟨sm', sc⟩; rw [hApp] at hSys; dsimp only at hSys
                    split at hSys
                    · cases hSys
                    · injection hSys with e; subst e
                      unfold sm1ApplyEliminatedUpstream at hApp
                      cases hst : sm.state with
                      | ownerAcceptedRisk _ _ => rw [hst] at hApp; cases hApp
                      | eliminatedUpstream _ _ _ =>
                        rw [hst] at hApp; dsimp only at hApp; split at hApp
                        · injection hApp with hp; injection hp with h1 _; subst h1
                          exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
                        · split at hApp
                          · injection hApp with hp; injection hp with h1 _; subst h1
                            exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
                          · cases hApp
                      | defectDetected | eliminationFalsified _ _ | deferredActive _ _ _
                      | deferredExpired _ _ | reopenedByOwner _ _ _ =>
                        rw [hst] at hApp; dsimp only at hApp
                        split at hApp
                        · cases hApp
                        · split at hApp
                          · cases hApp
                          · injection hApp with hp; injection hp with h1 _; subst h1
                            exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
              | proposeDeferredWithinBounds _ =>
                rw [hsa] at hSys; dsimp only at hSys; unfold evalProposeDeferredSystemic at hSys
                cases hApp : sm1ApplyDeferredWithinBounds sm d.attributedChanges d.repairIntroduced _ prop.certifierRecord with
                | error e =>
                  rw [hApp] at hSys
                  cases e <;> try cases hSys
                  all_goals exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩
                | ok out =>
                  rcases out with ⟨sm', sc⟩; rw [hApp] at hSys; dsimp only at hSys
                  split at hSys
                  · cases hSys
                  · injection hSys with e; subst e
                    unfold sm1ApplyDeferredWithinBounds at hApp
                    cases hst : sm.state with
                    | deferredExpired _ _ | eliminationFalsified _ _ | reopenedByOwner _ _ _
                    | eliminatedUpstream _ _ _ | ownerAcceptedRisk _ _ => rw [hst] at hApp; cases hApp
                    | defectDetected =>
                      rw [hst] at hApp; dsimp only at hApp; split at hApp
                      · cases hApp
                      · split at hApp
                        · cases hApp
                        · injection hApp with hp; injection hp with h1 _; subst h1
                          exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
                    | deferredActive _ _ _ =>
                      rw [hst] at hApp; dsimp only at hApp; split at hApp
                      · injection hApp with hp; injection hp with h1 _; subst h1
                        exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
                      · cases hApp
              | requestOwnerAcceptedRisk _ =>
                rw [hsa] at hSys; dsimp only at hSys
                split at hSys
                · split at hSys
                  · cases hSys
                  · split at hSys
                    · cases hSys
                    · cases hApp : sm1ApplyOwnerAcceptedRisk sm prop.certifierRecord _ with
                      | error _ => rw [hApp] at hSys; cases hSys
                      | ok out =>
                        rcases out with ⟨sm', sc⟩; rw [hApp] at hSys; injection hSys with e; subst e
                        unfold sm1ApplyOwnerAcceptedRisk at hApp
                        split at hApp
                        · cases hApp
                        · cases hst : sm.state with
                          | eliminatedUpstream _ _ _ => rw [hst] at hApp; cases hApp
                          | ownerAcceptedRisk _ _ =>
                            rw [hst] at hApp; injection hApp with hp; injection hp with h1 _; subst h1
                            refine ⟨upsertSM1_sources_nodup hNd, fun r hr => ?_, fun r hr _ => ?_⟩
                            · by_cases hs : r.source = sm.source
                              · exact ⟨sm, self_mem_upsertSM1 _ _, hs.symm⟩
                              · exact ⟨r, upsertSM1_preserves_other hr hs, rfl⟩
                            · by_cases hs : r.source = sm.source
                              · have hEq := mem_eq_of_map_nodup hNd hr hsmIn hs; subst hEq; exact self_mem_upsertSM1 _ _
                              · exact upsertSM1_preserves_other hr hs
                          | defectDetected | eliminationFalsified _ _ | deferredActive _ _ _
                          | deferredExpired _ _ | reopenedByOwner _ _ _ =>
                            rw [hst] at hApp; injection hApp with hp; injection hp with h1 _; subst h1
                            exact hUp _ rfl (fun _ _ h => by rw [hst] at h; cases h)
                · injection hSys with e; subst e; exact ⟨hNd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr _ => hr⟩

theorem foldStagedProposals_led_br_congr
    {runs : List BranchRunState} {led1 led0 : RepoLedger} {br1 br0 : BranchRunState}
    {sweptHead : CommitSha} {allowStale : Bool} {newPropIds : List DefectId}
    {acc : StagedFoldAcc} {ps : List PersistedClosureProposal}
    (hRepo : led1.repo = led0.repo) (hOwn : led1.ownership = led0.ownership)
    (hCA : led1.changeAuthors = led0.changeAuthors) (hEj : led1.ejectedDefects = led0.ejectedDefects)
    (hNd1 : (led1.sm1.map (·.source)).Nodup) (hNd0 : (led0.sm1.map (·.source)).Nodup)
    (hAccNd : (acc.sm1s.map (·.source)).Nodup)
    (hImmNd : (acc.immediateSm1s.map (·.source)).Nodup)
    (hSrcs : ∀ r0 ∈ led0.sm1, ∃ r1 ∈ led1.sm1, r1.source = r0.source)
    (hSeen : ∀ r1 ∈ led1.sm1, ∃ r0 ∈ led0.sm1, r1.source = r0.source ∧ r1.seenOccurrences = r0.seenOccurrences)
    (hStateOrRisk : ∀ r1 ∈ led1.sm1, ∀ r0 ∈ led0.sm1, r1.source = r0.source →
      r1.state = r0.state ∨
      ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh))
    (hAccRisk : ∀ r1 ∈ led1.sm1, (∃ a rat, r1.state = .ownerAcceptedRisk a rat) → r1 ∈ acc.sm1s)
    (hRunId : br1.runId = br0.runId) (hCh : br1.changes = br0.changes)
    (hEjCh : br1.ejectedChanges = br0.ejectedChanges)
    (hVer : br1.verifiedUpstreamCommits = br0.verifiedUpstreamCommits) :
    foldStagedProposals runs led1 br1 sweptHead allowStale newPropIds acc ps =
    foldStagedProposals runs led0 br0 sweptHead allowStale newPropIds acc ps := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    unfold foldStagedProposals
    rw [evaluateSingleProposal_led_br_congr hRepo hOwn hCA hEj hNd1 hNd0 hAccNd hSrcs hSeen hStateOrRisk hAccRisk hRunId hCh hEjCh hVer]
    cases hev : evaluateSingleProposal runs led0 br0 sweptHead acc.defs acc.sm1s acc.expSm1s p with
    | ok res =>
      dsimp only
      obtain ⟨hResNd, _, hResRisk⟩ := evaluateSingleProposal_sm1_nodup_and_risk hAccNd hev
      have hImmEq : evaluateSingleProposal runs { led1 with sm1 := acc.immediateSm1s } br1 sweptHead
            acc.defs acc.immediateSm1s acc.immediateSm1s p =
          evaluateSingleProposal runs { led0 with sm1 := acc.immediateSm1s } br0 sweptHead
            acc.defs acc.immediateSm1s acc.immediateSm1s p :=
        evaluateSingleProposal_led_br_congr hRepo hOwn hCA hEj hImmNd hImmNd hImmNd
          (fun r hr => ⟨r, hr, rfl⟩) (fun r hr => ⟨r, hr, rfl, rfl⟩)
          (fun r1 hr1 r0 hr0 hsr => .inl (by have := mem_eq_of_map_nodup hImmNd hr1 hr0 hsr; rw [this]))
          (fun _ hr _ => hr) hRunId hCh hEjCh hVer
      have hImmNdNext : ∀ (canApp : Bool),
          ((if canApp then
              match res.defects.find? (fun x => x.defectId == p.defectId) with
              | some d =>
                match findSM1? res.sm1s d.source with
                | some smUpd => upsertSM1 acc.immediateSm1s smUpd
                | none => acc.immediateSm1s
              | none => acc.immediateSm1s
            else acc.immediateSm1s).map (·.source)).Nodup := by
        intro canApp
        cases canApp with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hImmNd
        | true =>
          simp only [↓reduceIte]
          split
          · split
            · exact upsertSM1_sources_nodup hImmNd
            · exact hImmNd
          · exact hImmNd
      cases p.systemicAction with
      | keepStanding =>
        dsimp only
        cases acc.defs.find? (fun x => x.defectId == p.defectId) with
        | none => exact ih hResNd (hImmNdNext _) (fun r1 hr1 hrisk => hResRisk r1 (hAccRisk r1 hr1 hrisk) hrisk)
        | some d =>
          dsimp only; rw [hImmEq]
          exact ih hResNd (hImmNdNext _) (fun r1 hr1 hrisk => hResRisk r1 (hAccRisk r1 hr1 hrisk) hrisk)
      | proposeEliminatedUpstream _ _ | proposeDeferredWithinBounds _ | requestOwnerAcceptedRisk _ =>
        exact ih hResNd (hImmNdNext _) (fun r1 hr1 hrisk => hResRisk r1 (hAccRisk r1 hr1 hrisk) hrisk)
    | error e =>
      dsimp only
      split
      · cases stagedEvalStaleReason? e with
        | none => rfl
        | some _ => exact ih hAccNd hImmNd hAccRisk
      · rfl

theorem evaluateSingleProposal_upsert_self_eq_for_src
    {runs : List BranchRunState} {ledger : RepoLedger} {br0 br : BranchRunState} {sweptHead : CommitSha}
    {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record}
    {prop : PersistedClosureProposal}
    (hbr0 : br0 ∈ runs) (hNd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefEqForProp : ∀ d, defs.find? (fun x => x.defectId == prop.defectId) = some d →
      (br.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
      (br0.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)))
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
      · have heq := mem_eq_of_map_nodup hNd hb hbr0 (beq_iff_eq.mp h); subst heq; simp [hrid]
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
  have hDefRunsEq : ∀ (src : DefectSource) (pred : ChangeDefect → Bool),
      (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
      (br.defects.filter (fun x => x.source == src)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
      (br0.defects.filter (fun x => x.source == src)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) →
      defectsAuthorsForSourceInRuns runs ledger src pred =
      defectsAuthorsForSourceInRuns (upsertBranchRun runs br) ledger src pred := by
    intro src pred hPred hFltEq
    have hFilterAnd : ∀ (xs : List ChangeDefect),
        xs.filter (fun d => d.source == src && pred d) = (xs.filter (fun d => d.source == src)).filter pred := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xt ih =>
        simp only [List.filter_cons]
        cases hs : (x.source == src) with
        | false => simp [ih]
        | true => simp [List.filter_cons, ih]
    have hgo : ∀ (xs ys : List ChangeDefect),
        xs.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
          ys.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) →
        (xs.filter pred).flatMap (fun d => lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) =
        (ys.filter pred).flatMap (fun d => lookupLedgerAuthors ledger d.attributedChanges (br0.changes ++ br0.ejectedChanges)) := by
      intro xs
      induction xs with
      | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => cases h
      | cons x xt ih =>
        intro ys h; cases ys with
        | nil => cases h
        | cons y yt =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨_, ha, hsc⟩, hrest⟩ := h
          simp only [List.filter_cons, hPred x y hsc]
          split
          · rw [List.flatMap_cons, List.flatMap_cons, ha, hAuthEq, ih yt hrest]
          · exact ih yt hrest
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
        simp only [h, ↓reduceIte, hFilterAnd]
        exact (hgo _ _ hFltEq).symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hFm]
  have hSrcWideEq : ∀ (src : DefectSource) (sm : SM1Record),
      (br.defects.filter (fun x => x.source == src)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
      (br0.defects.filter (fun x => x.source == src)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) →
      sourceWideAuthorsInRuns runs ledger src sm =
      sourceWideAuthorsInRuns (upsertBranchRun runs br) ledger src sm := by
    intro src sm hFltEq
    have hgo : ∀ (xs ys : List ChangeDefect),
        xs.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
          ys.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) →
        xs.flatMap (fun d => lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)) =
        ys.flatMap (fun d => lookupLedgerAuthors ledger d.attributedChanges (br0.changes ++ br0.ejectedChanges)) := by
      intro xs
      induction xs with
      | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => cases h
      | cons x xt ih =>
        intro ys h; cases ys with
        | nil => cases h
        | cons y yt =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          rw [List.flatMap_cons, List.flatMap_cons, h.1.2.1, hAuthEq, ih yt h.2]
    unfold sourceWideAuthorsInRuns; dsimp only
    rw [upsertBranchRun_replace_map hbr0 hbb, List.filter_map, List.flatMap_map]
    have hF : runs.filter ((fun b => !b.phase.isTerminal) ∘ fun b => if b.branch.branch == br0.branch.branch then br else b) =
        runs.filter fun b => !b.phase.isTerminal := by
      apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
      by_cases h : (b.branch.branch == br0.branch.branch) = true
      · have heq := mem_eq_of_map_nodup hNd hb hbr0 (beq_iff_eq.mp h); subst heq
        simp only [h, ↓reduceIte, hTerm]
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
        exact (hgo _ _ hFltEq).symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hFm]
  unfold evaluateSingleProposal
  cases hfd : defs.find? (fun x => x.defectId == prop.defectId) with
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
          dsimp only; split
          · cases validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord true
                (activeAuthorsForOccurrence ledger br d.attributedChanges) false with
            | error _ => rfl
            | ok u2 =>
              cases u2; dsimp only
              unfold validateOwnerAcceptedRiskCrossBranch; dsimp only
              rw [hSrcWideEq d.source sm (hDefEqForProp d hfd),
                  hDefRunsEq d.source _ (fun d1 d2 hsc => by simp [hsc]) (hDefEqForProp d hfd)]
          · rfl
    have hTail : ∀ (reqO bE : Bool) (cA : List ActorId),
        (match validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord reqO cA bE with
         | Except.error err => Except.error err
         | Except.ok () =>
           match findSM1? sm1s d.source with
           | none => Except.error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
           | some sm =>
             match evalInstanceProposal ledger sweptHead d (activeAuthorsForOccurrence ledger br d.attributedChanges) prop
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
        (match validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord reqO cA bE with
         | Except.error err => Except.error err
         | Except.ok () =>
           match findSM1? sm1s d.source with
           | none => Except.error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
           | some sm =>
             match evalInstanceProposal ledger sweptHead d (activeAuthorsForOccurrence ledger br d.attributedChanges) prop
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
      intro reqO bE cA
      cases validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord reqO cA bE with
      | error _ => rfl
      | ok u =>
        cases u; dsimp only
        cases findSM1? sm1s d.source with
        | none => rfl
        | some sm =>
          dsimp only
          cases evalInstanceProposal ledger sweptHead d (activeAuthorsForOccurrence ledger br d.attributedChanges) prop
              (prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive) with
          | error _ => rfl
          | ok instRes => dsimp only; rw [hSysEq sm instRes.instClosure?]
    exact hTail _ _ _

theorem foldStagedProposals_upsert_self_eq_for_src
    {runs : List BranchRunState} {ledger : RepoLedger} {br0 br : BranchRunState} {sweptHead : CommitSha}
    {allowStale : Bool} {newPropIds : List DefectId} {acc : StagedFoldAcc} {ps : List PersistedClosureProposal}
    (hbr0 : br0 ∈ runs) (hNd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefNd : (br.defects.map (·.defectId)).Nodup)
    (hShape : acc.defs.map (fun d => (d.defectId, d.source)) = br.defects.map (fun d => (d.defectId, d.source)))
    (hDefEqForPs : ∀ p ∈ ps, ∀ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d →
      (br.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
      (br0.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)))
    (hAuthEq : ∀ occ, lookupLedgerAuthors ledger occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors ledger occ (br0.changes ++ br0.ejectedChanges)) :
    foldStagedProposals runs ledger br sweptHead allowStale newPropIds acc ps =
    foldStagedProposals (upsertBranchRun runs br) ledger br sweptHead allowStale newPropIds acc ps := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    unfold foldStagedProposals
    have hFindSrc : ∀ (xs ys : List ChangeDefect) (did : DefectId) (d : ChangeDefect),
        xs.map (fun x => (x.defectId, x.source)) = ys.map (fun x => (x.defectId, x.source)) →
        xs.find? (fun x => x.defectId == did) = some d →
        ∃ d0, ys.find? (fun x => x.defectId == did) = some d0 ∧ d0.source = d.source := by
      intro xs
      induction xs with
      | nil => intro ys did d _ h; cases h
      | cons x xt ixh =>
        intro ys did d hEq h
        cases ys with
        | nil => cases hEq
        | cons y yt =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hEq
          simp only [List.find?_cons] at h ⊢
          rw [hEq.1.1] at h
          cases hc : (y.defectId == did) with
          | true => rw [hc] at h; injection h with heq; subst heq; exact ⟨y, rfl, hEq.1.2.symm⟩
          | false => rw [hc] at h; exact ixh yt did d hEq.2 h
    have hDefForP : ∀ d, acc.defs.find? (fun x => x.defectId == p.defectId) = some d →
        (br.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
        (br0.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) := by
      intro d hfd
      obtain ⟨d0, hfd0, hs0⟩ := hFindSrc acc.defs br.defects p.defectId d hShape hfd
      rw [← hs0]; exact hDefEqForPs p List.mem_cons_self d0 hfd0
    have hOne := evaluateSingleProposal_upsert_self_eq_for_src (sweptHead := sweptHead) (defs := acc.defs) (sm1s := acc.sm1s) (expSm1s := acc.expSm1s) (prop := p)
      hbr0 hNd hbb hrid hTerm hDefForP hAuthEq
    rw [hOne]
    cases hev : evaluateSingleProposal (upsertBranchRun runs br) ledger br sweptHead acc.defs acc.sm1s acc.expSm1s p with
    | ok res =>
      dsimp only
      have hImmEq := evaluateSingleProposal_upsert_self_eq_for_src (ledger := { ledger with sm1 := acc.immediateSm1s })
        (sweptHead := sweptHead) (defs := acc.defs) (sm1s := acc.immediateSm1s) (expSm1s := acc.immediateSm1s) (prop := p)
        hbr0 hNd hbb hrid hTerm hDefForP hAuthEq
      have hResShape : res.defects.map (fun d => (d.defectId, d.source)) = acc.defs.map (fun d => (d.defectId, d.source)) := by
        unfold evaluateSingleProposal at hev
        cases hfd : acc.defs.find? (fun x => x.defectId == p.defectId) with
        | none => rw [hfd] at hev; cases hev
        | some d =>
          rw [hfd] at hev; dsimp only at hev
          split at hev
          · cases hev
          · split at hev
            · cases hev
            · split at hev
              · cases hev
              · split at hev
                · cases hev
                · injection hev with heq; subst heq; dsimp only
                  have hAccNd : (acc.defs.map (·.defectId)).Nodup := by
                    have hIds : acc.defs.map (·.defectId) = br.defects.map (·.defectId) := by
                      have h1 := congrArg (List.map Prod.fst) hShape
                      simp only [List.map_map] at h1; exact h1
                    rw [hIds]; exact hDefNd
                  have hdIn := List.mem_of_find?_eq_some hfd
                  rw [List.map_map]; apply List.map_congr_left; intro x hx; dsimp only [Function.comp_def]
                  by_cases h : (x.defectId == d.defectId) = true
                  · have hEq := mem_eq_of_map_nodup hAccNd hx hdIn (beq_iff_eq.mp h); subst hEq; simp
                  · simp [h]
      cases p.systemicAction with
      | keepStanding =>
        dsimp only
        cases acc.defs.find? (fun x => x.defectId == p.defectId) with
        | none => exact ih (hResShape.trans hShape) (fun q hq => hDefEqForPs q (List.mem_cons_of_mem _ hq))
        | some d =>
          dsimp only; rw [hImmEq]
          exact ih (hResShape.trans hShape) (fun q hq => hDefEqForPs q (List.mem_cons_of_mem _ hq))
      | proposeEliminatedUpstream _ _ | proposeDeferredWithinBounds _ | requestOwnerAcceptedRisk _ =>
        exact ih (hResShape.trans hShape) (fun q hq => hDefEqForPs q (List.mem_cons_of_mem _ hq))
    | error e =>
      dsimp only
      split
      · cases stagedEvalStaleReason? e with
        | none => rfl
        | some _ => exact ih hShape (fun q hq => hDefEqForPs q (List.mem_cons_of_mem _ hq))
      · rfl

theorem ingest_openIds_nil_general
    {s : KernelState} {ledger : RepoLedger} {brOrig br : BranchRunState}
    {detectedAtHead : CommitSha} {findings : List ConfirmedDefectFinding}
    {sIng : KernelState} {br1 : BranchRunState}
    (hbrOrig : brOrig ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (_hbb : br.branch.branch = brOrig.branch.branch) (hrid : br.runId = brOrig.runId)
    (hDefNd : (br.defects.map (·.defectId)).Nodup)
    (hing : ingestConfirmedDefects s ledger br detectedAtHead findings = .ok (sIng, br1, [])) :
    br1.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
      br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) ∧
    brOrig ∈ sIng.branchRuns ∧
    (sIng.branchRuns.map (·.branch.branch)).Nodup := by
  have hLoop : ∀ (thresh : Nat) (hT : thresh ≥ 2) (fs : List ConfirmedDefectFinding) (acc acc' : IngestAcc),
      (acc.defects.map (·.defectId)).Nodup →
      brOrig ∈ acc.sibRuns →
      (acc.sibRuns.map (·.branch.branch)).Nodup →
      acc'.openIds = [] →
      ingestConfirmedDefectsLoop s ledger br detectedAtHead thresh hT acc fs = .ok acc' →
      acc.openIds = [] ∧
      acc'.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
        acc.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) ∧
      brOrig ∈ acc'.sibRuns ∧
      (acc'.sibRuns.map (·.branch.branch)).Nodup := by
    intro thresh hT fs
    induction fs with
    | nil =>
      intro acc acc' _ hIn hSNd hNil hL
      unfold ingestConfirmedDefectsLoop at hL; injection hL with heq; subst heq
      exact ⟨hNil, rfl, hIn, hSNd⟩
    | cons f rest ih =>
      intro acc acc' hAccNd hIn hSNd hNil hL
      unfold ingestConfirmedDefectsLoop at hL
      cases hs1 : ingestSingleConfirmedDefect s ledger br detectedAtHead thresh hT acc f with
      | error _ => rw [hs1] at hL; cases hL
      | ok acc1 =>
        rw [hs1] at hL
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
                unfold ingestSingleConfirmedDefect at hs0; dsimp only at hs0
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
        unfold ingestSingleConfirmedDefect at hs1; dsimp only at hs1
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
                  exact absurd hNil (hGrow rest _ acc' (by simp) hL)
              | some existing =>
                rw [hfd] at hs1; dsimp only at hs1
                split at hs1
                · injection hs1 with heq; subst heq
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
                  have hPruneSelf : pruneSingleSib br.runId f.source (activeAuthorsForOccurrence ledger br f.attributedChanges) brOrig = brOrig :=
                    (pruneSingleSib_fields br.runId f.source (activeAuthorsForOccurrence ledger br f.attributedChanges) brOrig).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrid.symm
                  have hIn1 : brOrig ∈ pruneConflictingSiblingElimStaged acc.sibRuns br.runId f.source (activeAuthorsForOccurrence ledger br f.attributedChanges) := by
                    unfold pruneConflictingSiblingElimStaged
                    exact List.mem_map.mpr ⟨brOrig, hIn, hPruneSelf⟩
                  have hSNd1 : ((pruneConflictingSiblingElimStaged acc.sibRuns br.runId f.source (activeAuthorsForOccurrence ledger br f.attributedChanges)).map (·.branch.branch)).Nodup := by
                    unfold pruneConflictingSiblingElimStaged
                    rw [List.map_map]
                    have hEq : (acc.sibRuns.map ((·.branch.branch) ∘ pruneSingleSib br.runId f.source (activeAuthorsForOccurrence ledger br f.attributedChanges))) = acc.sibRuns.map (·.branch.branch) := by
                      apply List.map_congr_left; intro b _; dsimp only [Function.comp_def]
                      exact congrArg (·.branch) (pruneSingleSib_fields br.runId f.source (activeAuthorsForOccurrence ledger br f.attributedChanges) b).1
                    exact hEq ▸ hSNd
                  obtain ⟨h1Nil, h1Def, h1In, h1Nd⟩ := ih _ acc' (hIdsEq ▸ hAccNd) hIn1 hSNd1 hNil hL
                  refine ⟨h1Nil, ?_, h1In, h1Nd⟩
                  rw [h1Def, List.map_map]
                  apply List.map_congr_left; intro x hx; dsimp only [Function.comp_def]
                  by_cases h : (x.defectId == existing.defectId) = true
                  · have heq := mem_eq_of_map_nodup hAccNd hx hExIn (beq_iff_eq.mp h); subst heq; simp
                  · simp [h]
  unfold ingestConfirmedDefects at hing; dsimp only at hing
  split at hing
  · cases hing
  · rename_i res hLoopOk
    injection hing with hp; injection hp with h1 h2; injection h2 with h3 h4
    subst h1; subst h3
    have hResNil : res.openIds = [] := by
      cases hL : res.openIds with
      | nil => rfl
      | cons x _ =>
        have hx : x ∈ res.openIds.eraseDups := (mem_eraseDups_iff _ _).mpr (by rw [hL]; exact List.mem_cons_self)
        rw [h4] at hx; cases hx
    obtain ⟨_, hDefM, hInM, hNdM⟩ := hLoop _ _ findings _ res hDefNd hbrOrig hNd hResNil hLoopOk
    exact ⟨hDefM, hInM, hNdM⟩

theorem ite_error_eq_ok {α β : Type} {c : Bool} {e : α} {y : Except α β} {v : β}
    (h : (if c = true then Except.error e else y) = Except.ok v) : y = Except.ok v := by
  cases c <;> simp at h; exact h

theorem sm1PastDeferMono_of_expStepS {s : KernelState} {a b : List SM1Record}
    (hnd : (a.map (·.source)).Nodup) (hexp : sm1ExpStepS s a b) :
    sm1PastDeferMono a b := by
  refine ⟨hexp.2.1, fun r hr hpd r' hr' hsr => ?_⟩
  rcases hexp.2.2 r' hr' with hIn | ⟨r0, hr0, hsr0, _, _, _, hexpState⟩
  · have heq := mem_eq_of_map_nodup hnd hIn hr hsr; exact heq ▸ hpd
  · have heq := mem_eq_of_map_nodup hnd hr0 hr (hsr0.symm.trans hsr); subst heq
    rcases hexpState with ⟨_, _, hde⟩ | ⟨_, _, hde⟩
    · unfold sm1PastDefer; rw [hde.1]; exact ⟨(fun h => by cases h), (fun _ _ _ h => by cases h)⟩
    · unfold sm1PastDefer; rw [hde.1]; exact ⟨(fun h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem eraseDups_drop_mid_of_sub {α : Type} [BEq α] [LawfulBEq α]
    (xs ys ws : List α) (hsub : ∀ y ∈ ys, y ∈ xs) :
    (xs ++ ys ++ ws).eraseDups = (xs ++ ws).eraseDups := by
  have hLoopApp : ∀ (as bs cs acc : List α),
      (∀ y ∈ bs, y ∈ acc ∨ y ∈ as) →
      List.eraseDupsBy.loop (· == ·) (as ++ bs ++ cs) acc =
      List.eraseDupsBy.loop (· == ·) (as ++ cs) acc := by
    intro as
    induction as with
    | nil =>
      intro bs cs acc hsub0
      dsimp only [List.nil_append]
      induction bs with
      | nil => rfl
      | cons b bt ihb =>
        rw [List.cons_append]
        conv => lhs; unfold List.eraseDupsBy.loop
        have hb : b ∈ acc := (hsub0 b List.mem_cons_self).elim id (fun h => by cases h)
        have hAny : acc.any (fun x2 => b == x2) = true := List.any_eq_true.mpr ⟨b, hb, beq_self_eq_true _⟩
        rw [hAny]; dsimp only
        exact ihb (fun x hx => hsub0 x (List.mem_cons_of_mem _ hx))
    | cons a atail iha =>
      intro bs cs acc hsub0
      simp only [List.cons_append]
      unfold List.eraseDupsBy.loop
      cases hAny : acc.any (fun x2 => a == x2) with
      | true =>
        dsimp only
        have haAcc : a ∈ acc := by
          obtain ⟨x, hx, hbx⟩ := List.any_eq_true.mp hAny
          exact (beq_iff_eq.mp hbx).symm ▸ hx
        exact iha bs cs acc (fun y hy => match hsub0 y hy with
          | .inl h => .inl h
          | .inr (.head _) => .inl haAcc
          | .inr (.tail _ h) => .inr h)
      | false =>
        dsimp only
        exact iha bs cs (a :: acc) (fun y hy => match hsub0 y hy with
          | .inl h => .inl (List.mem_cons_of_mem _ h)
          | .inr (.head _) => .inl List.mem_cons_self
          | .inr (.tail _ h) => .inr h)
  simpa [List.eraseDups, List.eraseDupsBy] using hLoopApp xs ys ws [] (fun y hy => .inr (hsub y hy))

theorem nodup_upsertSM1_local {sm1s : List SM1Record} (rec : SM1Record)
    (hN : (sm1s.map (·.source)).Nodup) : ((upsertSM1 sm1s rec).map (·.source)).Nodup := by
  unfold upsertSM1
  split
  · rw [List.map_map]
    have hMap : sm1s.map ((·.source) ∘ fun r => if r.source == rec.source then rec else r) = sm1s.map (·.source) := by
      apply List.map_congr_left; intro x _; dsimp only [Function.comp_def]
      by_cases h : (x.source == rec.source) = true
      · simp [beq_iff_eq.mp h]
      · simp [h]
    rw [hMap]; exact hN
  · rename_i hNot
    rw [List.map_append, List.map_singleton]
    refine List.nodup_append.mpr ⟨hN, List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil, fun x hx y hy hEq => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    rw [hEq] at hx
    obtain ⟨r0, hr0, hsr0⟩ := List.mem_map.mp hx
    exact hNot (List.any_eq_true.mpr ⟨r0, hr0, beq_iff_eq.mpr hsr0⟩)

def sm1PreservesExpired (a b : List SM1Record) : Prop :=
  ∀ r ∈ a,
    ((∃ pb trig, r.state = .deferredExpired pb trig) →
      ∃ r' ∈ b, r'.source = r.source ∧ ∃ pb' trig', r'.state = .deferredExpired pb' trig') ∧
    ((∃ pf fals, r.state = .eliminationFalsified pf fals) →
      ∃ r' ∈ b, r'.source = r.source ∧ ∃ pf' fals', r'.state = .eliminationFalsified pf' fals')

theorem sm1PreservesExpired_refl (a : List SM1Record) : sm1PreservesExpired a a :=
  fun r hr => ⟨fun h => ⟨r, hr, rfl, h⟩, fun h => ⟨r, hr, rfl, h⟩⟩

theorem sm1PreservesExpired_trans {a b c : List SM1Record}
    (h1 : sm1PreservesExpired a b) (h2 : sm1PreservesExpired b c) : sm1PreservesExpired a c := by
  intro r hr
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r1, hr1, hsr1, hst1⟩ := (h1 r hr).1 h
    obtain ⟨r2, hr2, hsr2, hst2⟩ := (h2 r1 hr1).1 hst1
    exact ⟨r2, hr2, hsr2.trans hsr1, hst2⟩
  · obtain ⟨r1, hr1, hsr1, hst1⟩ := (h1 r hr).2 h
    obtain ⟨r2, hr2, hsr2, hst2⟩ := (h2 r1 hr1).2 hst1
    exact ⟨r2, hr2, hsr2.trans hsr1, hst2⟩

theorem upsertSM1_preservesExpired {sm1s : List SM1Record} {rec : SM1Record}
    (hRec : ∀ r ∈ sm1s, r.source = rec.source →
      ((∃ pb trig, r.state = .deferredExpired pb trig) → ∃ pb' trig', rec.state = .deferredExpired pb' trig') ∧
      ((∃ pf fals, r.state = .eliminationFalsified pf fals) → ∃ pf' fals', rec.state = .eliminationFalsified pf' fals')) :
    sm1PreservesExpired sm1s (upsertSM1 sm1s rec) := by
  intro r hr
  unfold upsertSM1
  split
  · by_cases h : (r.source == rec.source) = true
    · have hs := beq_iff_eq.mp h
      have hMem : rec ∈ sm1s.map (fun x => if x.source == rec.source then rec else x) :=
        List.mem_map.mpr ⟨r, hr, by simp [h]⟩
      have hE := hRec r hr hs
      exact ⟨fun hd => ⟨rec, hMem, hs.symm, hE.1 hd⟩, fun hf => ⟨rec, hMem, hs.symm, hE.2 hf⟩⟩
    · have hMem : r ∈ sm1s.map (fun x => if x.source == rec.source then rec else x) :=
        List.mem_map.mpr ⟨r, hr, by simp [h]⟩
      exact ⟨fun hd => ⟨r, hMem, rfl, hd⟩, fun hf => ⟨r, hMem, rfl, hf⟩⟩
  · exact ⟨fun hd => ⟨r, List.mem_append_left _ hr, rfl, hd⟩, fun hf => ⟨r, List.mem_append_left _ hr, rfl, hf⟩⟩

theorem sm1ObserveOccurrence_preservesExpired
    {sm1s : List SM1Record} {source : DefectSource} {occ : OccurrenceKey}
    {rep : Bool} {th : Nat} {hth : th >= 2}
    (hNd : (sm1s.map (·.source)).Nodup) :
    sm1PreservesExpired sm1s (sm1ObserveOccurrence sm1s source occ rep th hth) ∧
    ((sm1ObserveOccurrence sm1s source occ rep th hth).map (·.source)).Nodup := by
  unfold sm1ObserveOccurrence
  cases hfd : findSM1? sm1s source with
  | none =>
    refine ⟨upsertSM1_preservesExpired (fun r hr hsr => ?_), nodup_upsertSM1_local _ hNd⟩
    exact absurd (beq_iff_eq.mpr hsr) (List.find?_eq_none.mp hfd r hr)
  | some r0 =>
    have hr0In : r0 ∈ sm1s := List.mem_of_find?_eq_some hfd
    by_cases hRep : rep = true
    · simp only [hRep, ↓reduceIte]
      let r1 : SM1Record :=
        if sm1CoversOccurrence r0 occ then { r0 with repairIntroducedCount := r0.repairIntroducedCount + 1 }
        else { r0 with seenOccurrences := r0.seenOccurrences.appendList [occ] }
      have hr1s : r1.source = r0.source := by dsimp only [r1]; split <;> rfl
      have hr1st : r1.state = r0.state := by dsimp only [r1]; split <;> rfl
      refine ⟨upsertSM1_preservesExpired (fun r hr hsr => ?_), nodup_upsertSM1_local _ hNd⟩
      have heq := mem_eq_of_map_nodup hNd hr0In hr (hr1s.symm.trans hsr.symm); subst heq
      dsimp only; rw [hr1st]
      exact ⟨fun ⟨pb, trig, hst⟩ => ⟨pb, trig, by rw [hst]⟩, fun ⟨pf, fals, hst⟩ => ⟨pf, fals, by rw [hst]⟩⟩
    · simp only [hRep, Bool.false_eq_true, ↓reduceIte]
      by_cases hC : sm1CoversOccurrence r0 occ = true
      · simp only [hC, ↓reduceIte]; exact ⟨sm1PreservesExpired_refl sm1s, hNd⟩
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        refine ⟨upsertSM1_preservesExpired (fun r hr hsr => ?_), nodup_upsertSM1_local _ hNd⟩
        have heq := mem_eq_of_map_nodup hNd hr0In hr hsr.symm; subst heq
        dsimp only
        exact ⟨fun ⟨pb, trig, hst⟩ => ⟨pb, trig, by rw [hst]⟩, fun ⟨pf, fals, hst⟩ => ⟨pf, fals, by rw [hst]⟩⟩

theorem ingestConfirmedDefects_preservesExpired
    {s sIng : KernelState} {ledger : RepoLedger} {br br1 : BranchRunState}
    {head : CommitSha} {findings : List ConfirmedDefectFinding} {openIds : List DefectId}
    (hNd : (ledger.sm1.map (·.source)).Nodup)
    (hing : ingestConfirmedDefects s ledger br head findings = .ok (sIng, br1, openIds)) :
    sm1PreservesExpired ledger.sm1 sIng.ledger.sm1 := by
  have hFals : ∀ (sm1s : List SM1Record) (sm : SM1Record) (forms : NonEmptyList EliminationForm) (occ : OccurrenceKey),
      (sm1s.map (·.source)).Nodup →
      sm ∈ sm1s → (∃ c o, sm.state = .eliminatedUpstream forms c o) →
      sm1PreservesExpired sm1s (upsertSM1 sm1s { sm with state := .eliminationFalsified forms occ }) ∧
      ((upsertSM1 sm1s { sm with state := .eliminationFalsified forms occ }).map (·.source)).Nodup := by
    intro sm1s sm forms occ hN hsmIn ⟨_, _, hsmSt⟩
    refine ⟨upsertSM1_preservesExpired (fun r hr hsr => ?_), nodup_upsertSM1_local _ hN⟩
    have heq := mem_eq_of_map_nodup hN hr hsmIn hsr; subst heq
    exact ⟨(fun ⟨_, _, h⟩ => by rw [hsmSt] at h; cases h), (fun ⟨_, _, h⟩ => by rw [hsmSt] at h; cases h)⟩
  have hStep : ∀ (th : Nat) (hth : th >= 2) (acc acc1 : IngestAcc) (f : ConfirmedDefectFinding),
      (acc.sm1s.map (·.source)).Nodup →
      ingestSingleConfirmedDefect s ledger br head th hth acc f = .ok acc1 →
      sm1PreservesExpired acc.sm1s acc1.sm1s ∧ (acc1.sm1s.map (·.source)).Nodup := by
    intro th hth acc acc1 f hANd hs1
    unfold ingestSingleConfirmedDefect at hs1; dsimp only at hs1
    split at hs1
    · cases hs1
    · split at hs1
      · cases hs1
      · split at hs1
        · cases hs1
        · split at hs1
          · cases hs1
          · split at hs1
            · split at hs1
              · injection hs1 with e; subst e; dsimp only
                split
                · split
                  · rename_i sm hfd
                    have hsmIn := List.mem_of_find?_eq_some hfd
                    split
                    · rename_i forms c o hst
                      exact hFals _ sm forms _ hANd hsmIn ⟨c, o, hst⟩
                    · exact ⟨sm1PreservesExpired_refl _, hANd⟩
                  · exact ⟨sm1PreservesExpired_refl _, hANd⟩
                · exact ⟨sm1PreservesExpired_refl _, hANd⟩
              · injection hs1 with e; subst e; exact ⟨sm1PreservesExpired_refl _, hANd⟩
            · split at hs1
              · cases hs1
              · injection hs1 with e; subst e; dsimp only
                obtain ⟨hObsM, hObsNd⟩ := sm1ObserveOccurrence_preservesExpired (source := f.source) (occ := f.attributedChanges) (rep := f.repairIntroduced) (th := th) (hth := hth) hANd
                split
                · rename_i sm hfd
                  have hsmIn := List.mem_of_find?_eq_some hfd
                  split
                  · rename_i forms c o hst
                    split
                    · obtain ⟨hFM, hFNd⟩ := hFals _ sm forms f.attributedChanges hObsNd hsmIn ⟨c, o, hst⟩
                      exact ⟨sm1PreservesExpired_trans hObsM hFM, hFNd⟩
                    · exact ⟨hObsM, hObsNd⟩
                  · exact ⟨hObsM, hObsNd⟩
                · exact ⟨hObsM, hObsNd⟩
  have hLoop : ∀ (th : Nat) (hth : th >= 2) (fs : List ConfirmedDefectFinding) (acc res : IngestAcc),
      (acc.sm1s.map (·.source)).Nodup →
      ingestConfirmedDefectsLoop s ledger br head th hth acc fs = .ok res →
      sm1PreservesExpired acc.sm1s res.sm1s := by
    intro th hth fs
    induction fs with
    | nil =>
      intro acc res _ hl
      unfold ingestConfirmedDefectsLoop at hl; injection hl with e; subst e
      exact sm1PreservesExpired_refl _
    | cons f rest ih =>
      intro acc res hANd hl
      unfold ingestConfirmedDefectsLoop at hl
      cases hs1 : ingestSingleConfirmedDefect s ledger br head th hth acc f with
      | error _ => rw [hs1] at hl; cases hl
      | ok acc1 =>
        rw [hs1] at hl
        obtain ⟨hM1, hNd1⟩ := hStep th hth acc acc1 f hANd hs1
        exact sm1PreservesExpired_trans hM1 (ih acc1 res hNd1 hl)
  unfold ingestConfirmedDefects at hing; dsimp only at hing
  split at hing
  · cases hing
  · rename_i res hLoopOk
    injection hing with hp; injection hp with hS _; subst hS
    exact hLoop _ _ findings _ res hNd hLoopOk

theorem advanceAfterCleanStep_upsert_self_eq
    {runs : List BranchRunState} {led : RepoLedger} {br0 br : BranchRunState}
    {nextSeq nowMs : Nat} {step : CheckStep} {rem : List CheckStep} {head : CommitSha} {lintCov : Bool}
    (hNdSm1 : (led.sm1.map (·.source)).Nodup)
    (hbr0 : br0 ∈ runs) (hNd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDef : br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
      br0.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)))
    (hAuth : ∀ occ, lookupLedgerAuthors led occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors led occ (br0.changes ++ br0.ejectedChanges)) :
    advanceAfterCleanStep runs led nextSeq br step rem head nowMs lintCov =
    advanceAfterCleanStep (upsertBranchRun runs br) led nextSeq br step rem head nowMs lintCov := by
  unfold advanceAfterCleanStep enterSweepStep; dsimp only
  let brSw : BranchRunState := { br with sweepsCompleted := br.sweepsCompleted + 1, stepResumeAttempts := 0 }
  split
  · rfl
  · rfl
  · have hCom : commitStagedClosures runs led brSw head =
        commitStagedClosures (upsertBranchRun runs br) led brSw head := by
      unfold commitStagedClosures; dsimp only [brSw]
      split
      · rfl
      · have hStEq : ∀ r1 ∈ led.sm1, ∀ r0 ∈ led.sm1, r1.source = r0.source →
            r1.state = r0.state ∨
            ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh) :=
          fun r1 hr1 r0 hr0 hsr => .inl (by have := mem_eq_of_map_nodup hNdSm1 hr1 hr0 hsr; rw [this])
        have h1 := foldStagedProposals_led_br_congr (runs := runs) (led1 := led) (led0 := led)
          (br1 := brSw) (br0 := br)
          (sweptHead := head) (allowStale := true) (newPropIds := [])
          (acc := initStagedFoldAcc led brSw)
          (ps := orderProposalsForEval br.stagedClosures)
          rfl rfl rfl rfl hNdSm1 hNdSm1 hNdSm1 hNdSm1 (fun r hr => ⟨r, hr, rfl⟩) (fun r hr => ⟨r, hr, rfl, rfl⟩)
          hStEq (fun _ hr _ => hr) rfl rfl rfl rfl
        have h2 := foldStagedProposals_upsert_self_eq (runs := runs) (ledger := led) (br0 := br0) (br := br)
          (sweptHead := head) (allowStale := true) (newPropIds := [])
          (acc := initStagedFoldAcc led brSw)
          (ps := orderProposalsForEval br.stagedClosures)
          hbr0 hNd hbb hrid hTerm hDef hAuth
        have h3 := foldStagedProposals_led_br_congr (runs := upsertBranchRun runs br) (led1 := led) (led0 := led)
          (br1 := brSw) (br0 := br)
          (sweptHead := head) (allowStale := true) (newPropIds := [])
          (acc := initStagedFoldAcc led brSw)
          (ps := orderProposalsForEval br.stagedClosures)
          rfl rfl rfl rfl hNdSm1 hNdSm1 hNdSm1 hNdSm1 (fun r hr => ⟨r, hr, rfl⟩) (fun r hr => ⟨r, hr, rfl, rfl⟩)
          hStEq (fun _ hr _ => hr) rfl rfl rfl rfl
        rw [h1, h2, ← h3]
    rw [hCom]

theorem dispatchResumeRepair_preserves_self
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState}
    {led' : RepoLedger} {nextSeq nowMs : Nat} {headSha : CommitSha}
    {normRem : List CheckStep} {enf : Bool} {acc : StagedFoldAcc} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hNextSeq : s.seqNo < nextSeq)
    (hRwf : normRem.contains .verify = true → normRem.contains .lint = true)
    (hDisp : dispatchResumeRepair s s.ledger nextSeq br headSha normRem nowMs enf acc = .ok (led', br', cmds)) :
    CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
    br'.branch.branch = br.branch.branch ∧
    sm1StepMono s.ledger.sm1 led'.sm1 ∧
    cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
  have hBrVal := hInv.branchRunsValid br hbr
  unfold dispatchResumeRepair at hDisp
  cases hpol : br.policy with
  | none => rw [hpol] at hDisp; cases hDisp
  | some pol =>
    rw [hpol] at hDisp; dsimp only at hDisp
    cases hDis : pol.disableProjectSettings with
    | true =>
      rw [hDis] at hDisp; simp only [↓reduceIte] at hDisp
      injection hDisp with hp; injection hp with h1 h2; injection h2 with h3 h4
      subst h1; subst h3; subst h4
      let brNew : BranchRunState :=
        { br with
          phase := .parkedForOwner (NonEmptyList.singleton (.externalFixRequired (inferRepairStep normRem)
            "in-gate fixer turn disabled under disable_project_settings; apply fix externally and resume")) (.resumeTwoPartClosure headSha normRem)
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }
      have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
          rfl rfl rfl rfl rfl rfl (fun _ => hnt)
          hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
          (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
          hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
          ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
          (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
      rw [← hpol]
      exact ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, cmds_nil_safe _⟩
    | false =>
      rw [hDis] at hDisp; simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
      let repairStep := inferRepairStep normRem
      let chargeAutoFix := enf && (acc.anyNonOwnerRepair || br.stagedClosures.any (fun p => !(p.certifierRecord.wasOwnerAuthority && p.certifierRecord.origin == .explicitInteractive)))
      cases hAuto : (chargeAutoFix && decide (autoFixUsedForStep br.autoFixUsed repairStep ≥ autoFixBudgetForStep pol.autoFixBudgets repairStep)) with
      | true =>
        change (if (chargeAutoFix && decide (autoFixUsedForStep br.autoFixUsed repairStep ≥ autoFixBudgetForStep pol.autoFixBudgets repairStep)) = true then _ else _) = _ at hDisp
        rw [hAuto] at hDisp; simp only [↓reduceIte] at hDisp
        injection hDisp with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        let brNew : BranchRunState :=
          { br with
            phase := .parkedForOwner (NonEmptyList.singleton (.autoFixBudgetExhausted (inferRepairStep normRem))) (.resumeTwoPartClosure headSha normRem)
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
            rfl rfl rfl rfl rfl rfl (fun _ => hnt)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
            (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        rw [← hpol]
        exact ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, cmds_nil_safe _⟩
      | false =>
        change (if (chargeAutoFix && decide (autoFixUsedForStep br.autoFixUsed repairStep ≥ autoFixBudgetForStep pol.autoFixBudgets repairStep)) = true then _ else _) = _ at hDisp
        rw [hAuto] at hDisp; simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
        let roundPair := match repairStep with | .verify => (br.verifyRepairRounds, pol.verifyMaxFixRounds) | _ => (br.reviewRepairRounds, pol.reviewMaxFixRounds)
        by_cases hMax : roundPair.1 + 1 > roundPair.2
        · change (if roundPair.1 + 1 > roundPair.2 then _ else _) = _ at hDisp
          simp only [hMax, ↓reduceIte] at hDisp
          injection hDisp with hp; injection hp with h1 h2; injection h2 with h3 h4
          subst h1; subst h3; subst h4
          let brNew : BranchRunState :=
            { br with
              phase := .parkedForOwner (NonEmptyList.singleton (.boundedEffortExhausted (inferRepairStep normRem))) (.resumeTwoPartClosure headSha normRem)
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs }
          have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
              rfl rfl rfl rfl rfl rfl (fun _ => hnt)
              hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
              (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
              (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
          rw [← hpol]
          exact ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, cmds_nil_safe _⟩
        · change (if roundPair.1 + 1 > roundPair.2 then _ else _) = _ at hDisp
          simp only [hMax, ↓reduceIte] at hDisp
          cases hFix : acc.firstFixer? with
          | none =>
            rw [hFix] at hDisp; dsimp only at hDisp
            injection hDisp with hp; injection hp with h1 h2; injection h2 with h3 h4
            subst h1; subst h3; subst h4
            let rs := (NonEmptyList.ofList? (acc.repairDefectIds.eraseDups.map ParkingReason.missingTwoPartClosure)).getD
              (NonEmptyList.singleton (.checkerProtocolViolation .verify "instance closure required"))
            let brNew : BranchRunState :=
              { br with
                phase := .parkedForOwner rs (.resumeTwoPartClosure headSha CheckStep.allCore)
                stepStartedAtMs := nowMs
                lastActivityAtMs := nowMs }
            have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } :=
              coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
                rfl rfl rfl rfl rfl rfl (fun _ => hnt)
                hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
                (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
                hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
                (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
            rw [← hpol]
            exact ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, cmds_nil_safe _⟩
          | some fixer =>
            rw [hFix] at hDisp; dsimp only at hDisp
            cases hVal : validateActorsCompatibleWithExistingCertifiers
                { s with ledger := s.ledger, branchRuns := upsertBranchRun s.branchRuns br }
                (br.changes.map (·.changeId)) [fixer] (some (br, br.stagedClosures)) with
            | error e =>
              rw [hVal] at hDisp
              cases e with
              | authorityRejected ae =>
                cases ae with
                | authorFixerConflict a =>
                  dsimp only at hDisp
                  injection hDisp with hp; injection hp with h1 h2; injection h2 with h3 h4
                  subst h1; subst h3; subst h4
                  let brNew : BranchRunState :=
                    { br with
                      stagedClosures := br.stagedClosures.filter fun p => p.fixerActor != some fixer
                      phase := .parkedForOwner (NonEmptyList.singleton (.checkerProtocolViolation .verify s!"staged repair fixer conflicts with active certifiers ({a})"))
                        (.resumeTwoPartClosure headSha CheckStep.allCore)
                      stepStartedAtMs := nowMs
                      lastActivityAtMs := nowMs }
                  have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } :=
                    coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
                      rfl rfl rfl rfl rfl rfl (fun _ => hnt)
                      hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
                      (fun hne => by
                        have hBrNe : br.stagedClosures ≠ [] := fun h0 => by
                          apply hne; dsimp only [brNew]; rw [h0]; rfl
                        obtain ⟨_, hNdS, hAllS⟩ := hBrVal.2.2.2.2.2.2.2.1 hBrNe
                        exact ⟨rfl, nodup_map_filter hNdS, fun p hp => hAllS p (List.mem_filter.mp hp).1⟩)
                      hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                      ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                      ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                      ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                      (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
                      (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
                  rw [← hpol]
                  exact ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, cmds_nil_safe _⟩
                | _ => cases hDisp
              | _ => cases hDisp
            | ok u =>
              cases u; rw [hVal] at hDisp; dsimp only at hDisp
              let b1 : BranchRunState := if repairStep == .verify then
                { br with verifyRepairRounds := br.verifyRepairRounds + 1 }
                else { br with reviewRepairRounds := br.reviewRepairRounds + 1 }
              let brBumped : BranchRunState := if chargeAutoFix then { b1 with autoFixUsed := bumpAutoFixUsed b1.autoFixUsed repairStep } else b1
              have hB1F : b1.branch = br.branch ∧ b1.runId = br.runId ∧ b1.policy = br.policy ∧
                  b1.changes = br.changes ∧ b1.ejectedChanges = br.ejectedChanges ∧
                  b1.sweptChanges = br.sweptChanges ∧ b1.defects = br.defects ∧
                  b1.stagedClosures = br.stagedClosures ∧ b1.phase = br.phase ∧
                  b1.settledEffects = br.settledEffects ∧ b1.passedWithOverride = br.passedWithOverride ∧
                  b1.ciOverrideRationale = br.ciOverrideRationale ∧ b1.custody = br.custody := by
                by_cases hv : (repairStep == .verify) = true <;> simp [b1, hv]
              have hBumpF : brBumped.branch = br.branch ∧ brBumped.runId = br.runId ∧ brBumped.policy = br.policy ∧
                  brBumped.changes = br.changes ∧ brBumped.ejectedChanges = br.ejectedChanges ∧
                  brBumped.sweptChanges = br.sweptChanges ∧ brBumped.defects = br.defects ∧
                  brBumped.stagedClosures = br.stagedClosures ∧ brBumped.phase = br.phase ∧
                  brBumped.settledEffects = br.settledEffects ∧ brBumped.passedWithOverride = br.passedWithOverride ∧
                  brBumped.ciOverrideRationale = br.ciOverrideRationale ∧ brBumped.custody = br.custody := by
                dsimp only [brBumped]; by_cases hc : chargeAutoFix = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] <;> exact hB1F
              let sBump : KernelState := { s with branchRuns := upsertBranchRun s.branchRuns brBumped }
              have hCoreBump : CoreInv ownership sBump :=
                coreInv_of_meta_update hInv hbr (br' := brBumped)
                  (congrArg (·.branch) hBumpF.1) hBumpF.2.1 hBumpF.2.2.2.1 hBumpF.2.2.2.2.1
                  hBumpF.2.2.2.2.2.1 hBumpF.2.2.2.2.2.2.1 (fun _ => hnt)
                  (by rw [hBumpF.2.2.1, hBumpF.1]; exact hBrVal.2.2.1)
                  (by rw [hBumpF.2.2.2.2.2.2.2.2.2.1, hBumpF.2.1]; exact hBrVal.2.2.2.2.2.1)
                  (by rw [hBumpF.2.2.2.2.2.2.2.2.1, hBumpF.2.1]; exact hBrVal.2.2.2.2.2.2.1)
                  (by unfold stagedProposalAuthors; rw [hBumpF.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.1, hBumpF.2.2.2.1, hBumpF.2.2.2.2.1]; exact hBrVal.2.2.2.2.2.2.2.1)
                  (by unfold hasBranchRunOverride; rw [hBumpF.2.2.2.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.2.2.2.2.2.1]; exact hBrVal.2.2.2.2.2.2.2.2.1)
                  (by rw [hBumpF.2.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.1]; exact hBrVal.2.2.2.2.2.2.2.2.2.1)
                  (by unfold branchRunPhaseConsistency hasBranchRunOverride; rw [hBumpF.2.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.2.2.2.2.2.1]; exact hBrVal.2.2.2.2.2.2.2.2.2.2)
                  (by unfold isSafePhase isSafePending isSafeAgentCmd; rw [hBumpF.2.2.2.2.2.2.2.2.1, hBumpF.2.1, hBumpF.2.2.1]; exact hInv.pendingAgentSafe br hbr)
                  (by unfold prePushPhaseInv; rw [hBumpF.2.2.2.2.2.2.2.2.1, hBumpF.2.1, hBumpF.2.2.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.2.2.2.2.2.2]; exact hInv.prePushSafe br hbr)
                  (by rw [hBumpF.2.2.2.2.2.2.2.2.1]; exact hInv.recheckWF br hbr)
                  (by rw [hBumpF.2.2.2.2.2.2.2.2.2.1]; exact hInv.settledSeqLe br hbr)
                  (fun p tgt hph => by
                    rw [hBumpF.2.2.2.2.2.2.2.2.1] at hph
                    have pm := hInv.pendingMetaValid br hbr p tgt hph
                    unfold pendingMetaFor at pm ⊢
                    refine ⟨pm.1, by rw [hBumpF.2.2.2.2.2.2.2.2.2.1]; exact pm.2.1, ?_, pm.2.2.2.1, pm.2.2.2.2⟩
                    have hCmdEq : validatePendingEffectCommand s.ledger brBumped p.command = validatePendingEffectCommand s.ledger br p.command := by
                      cases p.command <;> simp [validatePendingEffectCommand, hBumpF.2.1]
                    rw [hCmdEq]; exact pm.2.2.1)
                  (by rw [hBumpF.2.2.2.2.2.2.2.2.2.2.2.2]; exact hInv.custodyValid br hbr)
              have hCompatB : validateActorsCompatibleWithExistingCertifiers sBump (brBumped.changes.map (·.changeId)) [fixer] none = .ok () := by
                have hUpEq : { s with ledger := s.ledger, branchRuns := upsertBranchRun s.branchRuns br } = s := by
                  have hId : upsertBranchRun s.branchRuns br = s.branchRuns := by
                    rw [upsertBranchRun_replace_map hbr rfl]
                    conv => rhs; rw [← List.map_id s.branchRuns]
                    apply List.map_congr_left; intro x hx
                    by_cases h : (x.branch.branch == br.branch.branch) = true
                    · have heq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp h); subst heq; simp
                    · simp [h]
                  cases s; dsimp only at hId ⊢; rw [hId]
                rw [hUpEq] at hVal
                rw [hBumpF.2.2.2.1]
                exact validateActorsCompat_replace_br_staged hbr hInv.branchNamesNodup
                  (congrArg (·.branch) hBumpF.1) hBumpF.2.2.2.2.2.2.1
                  (congrArg SM2Phase.isTerminal hBumpF.2.2.2.2.2.2.2.2.1)
                  hBumpF.2.2.2.2.2.2.2.2.1 (hBumpF.2.2.2.2.2.2.2.1.symm ▸ hVal)
              have hEm : emitRepairCommitEffect sBump.ledger nextSeq brBumped repairStep fixer headSha CheckStep.allCore nowMs = .ok (led', br', cmds) := by
                have hC : ∀ (rs : CheckStep), inferRepairStep normRem = rs →
                    emitRepairCommitEffect sBump.ledger nextSeq brBumped repairStep fixer headSha CheckStep.allCore nowMs = .ok (led', br', cmds) := by
                  intro rs hrs
                  dsimp only [sBump, brBumped, b1, chargeAutoFix, repairStep]
                  simp only [hrs] at hDisp ⊢
                  cases br; dsimp only at hpol hDisp ⊢; rw [hpol]
                  cases rs <;> dsimp only at hDisp ⊢ <;> exact hDisp
                exact hC (inferRepairStep normRem) rfl
              obtain ⟨hCoreEm, hSm1Em, hAgEm, hPubEm, hPushEm⟩ :=
                emitRepairCommitEffect_preserves hCoreBump (self_mem_upsertBranchRun s.branchRuns brBumped)
                  (hBumpF.2.2.2.2.2.2.2.2.1 ▸ hnt) hNextSeq checkStep_allCore_wf hCompatB hEm
              have hBr'bb : br'.branch.branch = brBumped.branch.branch := by
                unfold emitRepairCommitEffect at hEm
                rw [hBumpF.2.2.1, hpol] at hEm; dsimp only at hEm
                split at hEm
                · cases hEm
                · split at hEm
                  · cases hEm
                  · injection hEm with hp; injection hp with _ h2; injection h2 with h3 _; subst h3; rfl
              have hUpId : upsertBranchRun sBump.branchRuns br' = upsertBranchRun s.branchRuns br' :=
                upsertBranchRun_idem s.branchRuns brBumped br' hBr'bb.symm
              dsimp only [sBump] at hCoreEm hAgEm hPubEm hPushEm
              rw [hUpId] at hCoreEm hAgEm hPubEm hPushEm
              exact ⟨hCoreEm, hBr'bb.trans (congrArg (·.branch) hBumpF.1),
                by rw [hSm1Em]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup, hAgEm, hPubEm, hPushEm⟩

theorem resumeAfterTwoPartUpdate_preserves_self
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState}
    {led' : RepoLedger} {nextSeq nowMs : Nat} {headSha : CommitSha}
    {rem : List CheckStep} {pres : List ParkingReason} {enf swept : Bool}
    {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hNextSeq : s.seqNo < nextSeq)
    (hRwf : rem.contains .verify = true → rem.contains .lint = true)
    (hRes : resumeAfterTwoPartUpdate s s.ledger nextSeq br headSha rem nowMs pres enf swept = .ok (led', br', cmds)) :
    CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
    br'.branch.branch = br.branch.branch ∧
    sm1StepMono s.ledger.sm1 led'.sm1 ∧
    cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
  have hBrVal := hInv.branchRunsValid br hbr
  unfold resumeAfterTwoPartUpdate at hRes
  cases hEmp : br.stagedClosures.isEmpty with
  | true =>
    simp only [hEmp, ↓reduceIte] at hRes
    cases hUnr : NonEmptyList.ofList? (pres ++ collectUnresolvedParkingReasons s.ledger.sm1 br.defects).eraseDups with
    | some rs =>
      rw [hUnr] at hRes; injection hRes with hp; injection hp with h1 h2; injection h2 with h3 h4
      subst h1; subst h3; subst h4
      let brNew : BranchRunState :=
        { br with
          phase := .parkedForOwner rs (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }
      have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
          rfl rfl rfl rfl rfl rfl (fun _ => hnt)
          hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
          (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
          hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
          ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨normalizeCheckSteps_wf rem hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
          (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
      exact ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, cmds_nil_safe _⟩
    | none =>
      rw [hUnr] at hRes
      exact enterSweepStep_preserves_self hInv hbr hnt hNextSeq hRwf hRes
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hRes
    have hNe : br.stagedClosures ≠ [] := fun h => by rw [h] at hEmp; cases hEmp
    have hNdOrd : ((orderProposalsForEval br.stagedClosures).map (·.defectId)).Nodup :=
      orderProposalsForEval_nodup (hBrVal.2.2.2.2.2.2.2.1 hNe).2.1
    cases hFold : foldStagedProposals s.branchRuns s.ledger br headSha true [] (initStagedFoldAcc s.ledger br) (orderProposalsForEval br.stagedClosures) with
    | error _ => rw [hFold] at hRes; cases hRes
    | ok acc =>
      rw [hFold] at hRes; dsimp only at hRes
      obtain ⟨_, _, hExpA, _, _, hUnvA, _, _, _⟩ :=
        foldStagedProposals_init_preserves hInv hbr hnt hNdOrd hFold
      cases hUnr : NonEmptyList.ofList? (pres ++ acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups with
      | some rs =>
        rw [hUnr] at hRes; injection hRes with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        have hExpCore := coreInv_of_sm1ExpStepS hInv hExpA
        have hExpMono := sm1StepMono_of_expStepS hInv.sm1SourcesNodup hExpA
        have hExpBrVal := hExpCore.branchRunsValid br hbr
        let sExp : KernelState := { s with ledger := { s.ledger with sm1 := acc.expSm1s } }
        let brNew : BranchRunState :=
          { br with
            stagedClosures := br.stagedClosures.filter fun p => !acc.conflictingIds.contains p.defectId
            phase := .parkedForOwner rs (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hCore : CoreInv ownership { sExp with seqNo := nextSeq, branchRuns := upsertBranchRun sExp.branchRuns brNew } :=
          coreInv_of_meta_update_seq hExpCore hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
            rfl rfl rfl rfl rfl rfl (fun _ => hnt)
            hExpBrVal.2.2.1 hExpBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
            (fun _ => by
              obtain ⟨_, hNdS, hAllS⟩ := hExpBrVal.2.2.2.2.2.2.2.1 hNe
              exact ⟨rfl, nodup_map_filter hNdS, fun p hp => hAllS p (List.mem_filter.mp hp).1⟩)
            hExpBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf rem hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hExpCore.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
            (fun _ _ h => by cases h) (hExpCore.custodyValid br hbr)
        exact ⟨hCore, rfl, hExpMono, cmds_nil_safe _⟩
      | none =>
        rw [hUnr] at hRes
        cases hUnv : acc.firstUnverified? with
        | some claim =>
          rcases claim with ⟨src, forms, landedSha, certRec, churnAck⟩
          rw [hUnv] at hRes; injection hRes with hp; injection hp with h1 h2; injection h2 with h3 h4
          subst h1; subst h3; subst h4
          obtain ⟨hSrcRepo, hSrcSm1, hCertOk⟩ := hUnvA src forms landedSha certRec churnAck hUnv
          let verifyRem := if (normalizeCheckSteps rem).isEmpty && !swept then CheckStep.allCore else normalizeCheckSteps rem
          have hVRwf : verifyRem.contains .verify = true → verifyRem.contains .lint = true := by
            dsimp only [verifyRem]; split
            · exact checkStep_allCore_wf
            · exact normalizeCheckSteps_wf rem hRwf
          let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .verifyUpstreamCommit
            (.verifyUpstreamCommit br.runId s.ledger.repo src landedSha headSha)
          let brNew : BranchRunState :=
            { br with
              phase := .awaitingEffect pend (.afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha verifyRem)
              reconcileAttempts := 0
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs }
          have hCore : CoreInv ownership { s with seqNo := nextSeq, branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := nextSeq) (Nat.le_of_lt hNextSeq)
              rfl rfl rfl rfl rfl rfl (fun _ => hnt)
              hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
              (fun p tgt hph => by
                injection hph with hp' ht'; subst hp'; subst ht'
                refine ⟨rfl, rfl, fun src' forms' ls' cert' ca' hs' rem' ht => ?_⟩
                injection ht with e1 _ _ e4 e5 _ _; subst e1; subst e4; subst e5
                exact hCertOk)
              (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
              hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩
              (fun p tgt hph => by
                injection hph with hp' _; subst hp'
                exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                  (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                  (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨hVRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_of_lt hNextSeq))
              (fun p tgt hph => by
                injection hph with hp' ht'; subst hp'; subst ht'
                refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInv.settledSeqLe br hbr) hNextSeq, ?_, rfl, ?_⟩
                · simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, brNew, hSrcRepo]
                · intro src' _ _ _ _ _ _ ht; injection ht with e1 _ _ _ _ _ _; subst e1
                  exact ⟨hSrcRepo, hSrcSm1⟩)
              (hInv.custodyValid br hbr)
          refine ⟨hCore, rfl, sm1StepMono_refl _ hInv.sm1SourcesNodup, ?_⟩
          exact cmds_singleton_nonAgent_nonPublish_safe _ _ (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
        | none =>
          rw [hUnv] at hRes; dsimp only at hRes
          split at hRes
          · exact dispatchResumeRepair_preserves_self hInv hbr hnt hNextSeq (normalizeCheckSteps_wf rem hRwf) hRes
          · have hNextWf : (if ((normalizeCheckSteps rem).isEmpty && !swept && br.stagedClosures.any (stagedProposalNeedsFullRecheck s.ledger.repo br.defects)) = true then CheckStep.allCore else normalizeCheckSteps rem).contains .verify = true →
                (if ((normalizeCheckSteps rem).isEmpty && !swept && br.stagedClosures.any (stagedProposalNeedsFullRecheck s.ledger.repo br.defects)) = true then CheckStep.allCore else normalizeCheckSteps rem).contains .lint = true := by
              split
              · exact checkStep_allCore_wf
              · exact normalizeCheckSteps_wf rem hRwf
            exact enterSweepStep_preserves_self hInv hbr hnt hNextSeq hNextWf hRes

theorem handleCleanStepCompleted_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs nextSeq : Nat}
    {runId : RunId} {step : CheckStep} {headSha : CommitSha} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hNextSeq : nextSeq = s.seqNo + 1)
    (hStep : handleCleanStepCompleted s nowMs nextSeq runId step headSha = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleCleanStepCompleted at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    unfold requireBranchRun findBranchRunByRunId? at hReq
    cases hfd : s.branchRuns.find? (fun b => b.runId == runId) with
    | none => rw [hfd] at hReq; cases hReq
    | some b0 =>
      rw [hfd] at hReq; injection hReq with heq; subst b0
      have hbr : br ∈ s.branchRuns := List.mem_of_find?_eq_some hfd
      cases hst : step with
      | rebase | review | verify => rw [hst] at hStep; cases hStep
      | document | lint =>
        rw [hst] at hStep
        cases hph : br.phase with
        | sweeping activeStep pendingRecheck sweptHead =>
          rw [hph] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · split at hStep
            · cases hStep
            · cases hAdv : advanceAfterCleanStep s.branchRuns s.ledger nextSeq br step pendingRecheck headSha nowMs with
              | error _ => rw [hst] at hAdv; rw [hAdv] at hStep; cases hStep
              | ok res =>
                rcases res with ⟨led', br', cmds0⟩
                rw [hst] at hAdv; rw [hAdv] at hStep
                injection hStep with hEq; unfold finalizeTransition at hEq
                injection hEq with hS hC; subst hS; subst hC
                have hRwf := hInv.recheckWF br hbr
                rw [hph] at hRwf
                have hActEq : activeStep = step := by
                  rename_i hne _
                  rw [hst]
                  cases hc : (activeStep == _) with
                  | true => exact beq_iff_eq.mp hc
                  | false => exact absurd (by simp [bne, hc]) hne
                have hNotLint : step = .lint → pendingRecheck.contains .verify = false := by
                  intro hL; subst hL; subst hActEq; exact hRwf.2.1 pendingRecheck sweptHead rfl
                obtain ⟨hCore, _, hMono, hAg, hPub, hPush⟩ :=
                  advanceAfterCleanStep_preserves_self hInv hbr (by rw [hph]; rfl)
                    (by rw [hNextSeq]; exact Nat.lt_succ_self _) hRwf.1 hNotLint (fun h => by cases h) (hst ▸ hAdv)
                exact stepPost_finalize_seq (by rw [hNextSeq]; exact Nat.le_refl _) hCore hMono hAg hPub hPush
        | firstPrinciplesRCA _ _ _ | awaitingEffect _ _ | awaitingCI _ _ | parkedForOwner _ _
        | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
          rw [hph] at hStep; cases hStep

theorem handlePass1AutoEditReported_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs nextSeq : Nat}
    {runId : RunId} {step : CheckStep} {kind : Pass1AutoEditKind} {headSha : CommitSha}
    {modifiedPaths : List String} {editorActor? : Option ActorId}
    {defectsIfFactual : List ConfirmedDefectFinding} {nonDefectFindings : List GateFinding}
    {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hNextSeq : nextSeq = s.seqNo + 1)
    (hStep : handlePass1AutoEditReported s nowMs nextSeq runId step kind headSha modifiedPaths editorActor? defectsIfFactual nonDefectFindings = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handlePass1AutoEditReported at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    unfold requireBranchRun findBranchRunByRunId? at hReq
    cases hfd : s.branchRuns.find? (fun b => b.runId == runId) with
    | none => rw [hfd] at hReq; cases hReq
    | some b0 =>
      rw [hfd] at hReq; injection hReq with heq; subst b0
      have hbr : br ∈ s.branchRuns := List.mem_of_find?_eq_some hfd
      cases hpol : br.policy with
      | none => rw [hpol] at hStep; cases hStep
      | some pol =>
        rw [hpol] at hStep; dsimp only at hStep
        cases hph : br.phase with
        | firstPrinciplesRCA _ _ _ | awaitingEffect _ _ | awaitingCI _ _ | parkedForOwner _ _
        | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
          cases step <;> cases kind <;> dsimp only at hStep <;> (try rw [hph] at hStep) <;> cases hStep
        | sweeping activeStep pendingRecheck sweptHead =>
          let ledObs := recordNonDefectFindings s.ledger nonDefectFindings
          let sObs : KernelState := { s with ledger := ledObs }
          have hInvObs : CoreInv ownership sObs := coreInv_of_recordNonDefectFindings hInv nonDefectFindings
          obtain ⟨_, _, hObsSm1, _, hObsEj, _, _⟩ := recordNonDefectFindings_fields s.ledger nonDefectFindings
          have hEdSpec : ∀ (ledEd : RepoLedger) (brEd : BranchRunState),
              ((editorActor? = none ∧ ledEd = ledObs ∧ brEd = br) ∨
               (∃ ed, editorActor? = some ed ∧
                 validateActorsCompatibleWithExistingCertifiers sObs (br.changes.map (·.changeId)) [ed] = .ok () ∧
                 recordFixerOnRun ledObs br ed = (ledEd, brEd))) →
              let br0 : BranchRunState :=
                { brEd with
                  custody := updateCustodyHead brEd.custody brEd.submittedHead headSha .clean
                  verifiedUpstreamCommits := if headSha != sweptHead then [] else brEd.verifiedUpstreamCommits }
              CoreInv ownership { sObs with ledger := ledEd, branchRuns := upsertBranchRun sObs.branchRuns br0 } ∧
              ledEd.sm1 = s.ledger.sm1 ∧
              ledEd.ejectedDefects = s.ledger.ejectedDefects ∧
              brEd.branch.branch = br.branch.branch ∧
              brEd.runId = br.runId ∧
              brEd.phase = br.phase ∧
              brEd.defects = br.defects ∧
              (∀ (ledX : RepoLedger), ledX.changeAuthors = ledEd.changeAuthors →
                ∀ occ, lookupLedgerAuthors ledX occ (brEd.changes ++ brEd.ejectedChanges) =
                  lookupLedgerAuthors ledX occ (br.changes ++ br.ejectedChanges)) := by
            intro ledEd brEd hEd
            have hBase :
                CoreInv ownership { sObs with ledger := ledEd, branchRuns := upsertBranchRun sObs.branchRuns brEd } ∧
                ledEd.sm1 = s.ledger.sm1 ∧
                ledEd.ejectedDefects = s.ledger.ejectedDefects ∧
                brEd.branch.branch = br.branch.branch ∧
                brEd.runId = br.runId ∧
                brEd.phase = br.phase ∧
                brEd.defects = br.defects ∧
                (∀ (ledX : RepoLedger), ledX.changeAuthors = ledEd.changeAuthors →
                  ∀ occ, lookupLedgerAuthors ledX occ (brEd.changes ++ brEd.ejectedChanges) =
                    lookupLedgerAuthors ledX occ (br.changes ++ br.ejectedChanges)) := by
              rcases hEd with ⟨_, hLEq, hBEq⟩ | ⟨ed, _, hcv, hRecEq⟩
              · rw [hLEq, hBEq]
                have hUp : upsertBranchRun sObs.branchRuns br = sObs.branchRuns := by
                  rw [upsertBranchRun_replace_map hbr rfl]
                  conv => rhs; rw [← List.map_id sObs.branchRuns]
                  apply List.map_congr_left; intro x hx
                  by_cases h : (x.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInvObs.branchNamesNodup hx hbr (beq_iff_eq.mp h); subst heq; simp
                  · simp [h]
                exact ⟨by rw [hUp]; exact hInvObs, hObsSm1, hObsEj, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
              · have hL1 : ledEd = (recordFixerOnRun ledObs br ed).1 := (congrArg Prod.fst hRecEq).symm
                have hB1 : brEd = (recordFixerOnRun ledObs br ed).2 := (congrArg Prod.snd hRecEq).symm
                subst hL1; subst hB1
                have hFixC := coreInv_of_recordFixerOnRun hInvObs hbr hcv
                obtain ⟨_, _, f3, f4, _, _, _, _, _, hcs', _, hmono', _, _⟩ :=
                  recordFixerOnChanges_spec (ledger := ledObs) (fixer := ed) (cs := br.changes) hInvObs.changeAuthorKeysNodup
                refine ⟨hFixC, f3.trans hObsSm1, f4.trans hObsEj, rfl, rfl, rfl, rfl, fun ledX hCAX occ => ?_⟩
                unfold lookupLedgerAuthors; dsimp only
                rw [List.filter_append, List.flatMap_append, List.filter_append, List.flatMap_append,
                    ← List.append_assoc, ← List.append_assoc]
                have hSub1 : ∀ a ∈ ((recordFixerOnRun ledObs br ed).2.changes.filter (fun c => occ.contains c.changeId)).flatMap (·.authorsAndFixers.toList),
                    a ∈ (ledX.changeAuthors.filter (fun p => occ.contains p.1)).flatMap (·.2.toList) := by
                  intro a ha
                  obtain ⟨c, hcF, haC⟩ := List.mem_flatMap.mp ha
                  obtain ⟨hcIn, hOcc⟩ := List.mem_filter.mp hcF
                  obtain ⟨_, rec, hfdRec, hMemRec⟩ := hcs' c hcIn
                  have hCAEq : (recordFixerOnChanges ledObs ed br.changes).1.changeAuthors = ledX.changeAuthors := hCAX.symm
                  rw [hCAEq] at hfdRec
                  have hRecIn : (c.changeId, rec) ∈ ledX.changeAuthors := List.mem_of_find?_eq_some hfdRec
                  exact List.mem_flatMap.mpr ⟨(c.changeId, rec), List.mem_filter.mpr ⟨hRecIn, hOcc⟩, (nel_contains_iff_mem _ _).mp (hMemRec a haC)⟩
                have hSub2 : ∀ a ∈ (br.changes.filter (fun c => occ.contains c.changeId)).flatMap (·.authorsAndFixers.toList),
                    a ∈ (ledX.changeAuthors.filter (fun p => occ.contains p.1)).flatMap (·.2.toList) := by
                  intro a ha
                  obtain ⟨c, hcF, haC⟩ := List.mem_flatMap.mp ha
                  obtain ⟨hcIn, hOcc⟩ := List.mem_filter.mp hcF
                  obtain ⟨_, rec0, hfd0, hMem0⟩ := (hInvObs.branchRunsValid br hbr).2.2.2.1 c (List.mem_append_left _ hcIn)
                  obtain ⟨rec1, hfd1, hSub01⟩ := hmono' c.changeId rec0 hfd0
                  have hCAEq : (recordFixerOnChanges ledObs ed br.changes).1.changeAuthors = ledX.changeAuthors := hCAX.symm
                  rw [hCAEq] at hfd1
                  have hRecIn : (c.changeId, rec1) ∈ ledX.changeAuthors := List.mem_of_find?_eq_some hfd1
                  exact List.mem_flatMap.mpr ⟨(c.changeId, rec1), List.mem_filter.mpr ⟨hRecIn, hOcc⟩,
                    hSub01 a ((nel_contains_iff_mem _ _).mp (hMem0 a haC))⟩
                rw [eraseDups_drop_mid_of_sub _ _ _ hSub1, eraseDups_drop_mid_of_sub _ _ _ hSub2]; rfl
            obtain ⟨hInvEd, hSm1Ed, hEjEd, hEdBB, hEdRid, hEdPh, hEdDef, hEdAuth⟩ := hBase
            let sEd : KernelState := { sObs with ledger := ledEd, branchRuns := upsertBranchRun sObs.branchRuns brEd }
            have hBrEdIn : brEd ∈ sEd.branchRuns := self_mem_upsertBranchRun sObs.branchRuns brEd
            have hBrEdVal := hInvEd.branchRunsValid brEd hBrEdIn
            let br0 : BranchRunState :=
              { brEd with
                custody := updateCustodyHead brEd.custody brEd.submittedHead headSha .clean
                verifiedUpstreamCommits := if headSha != sweptHead then [] else brEd.verifiedUpstreamCommits }
            have hCore0 : CoreInv ownership { sEd with branchRuns := upsertBranchRun sEd.branchRuns br0 } :=
              coreInv_of_meta_update hInvEd hBrEdIn (br' := br0) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hEdPh, hph]; rfl)
                hBrEdVal.2.2.1 hBrEdVal.2.2.2.2.2.1 hBrEdVal.2.2.2.2.2.2.1 hBrEdVal.2.2.2.2.2.2.2.1
                hBrEdVal.2.2.2.2.2.2.2.2.1 hBrEdVal.2.2.2.2.2.2.2.2.2.1 hBrEdVal.2.2.2.2.2.2.2.2.2.2
                (hInvEd.pendingAgentSafe brEd hBrEdIn)
                ⟨(fun _ _ _ _ h => by dsimp only [br0] at h; rw [hEdPh, hph] at h; cases h),
                 (fun _ _ _ _ h => by dsimp only [br0] at h; rw [hEdPh, hph] at h; cases h)⟩
                (hInvEd.recheckWF brEd hBrEdIn)
                (hInvEd.settledSeqLe brEd hBrEdIn)
                (fun p tgt hph0 => by dsimp only [br0] at hph0; rw [hEdPh, hph] at hph0; cases hph0)
                (validateSnapshotCustody_updateCustodyHead (hInvEd.custodyValid brEd hBrEdIn))
            dsimp only [sEd] at hCore0
            rw [upsertBranchRun_idem sObs.branchRuns brEd br0 rfl] at hCore0
            exact ⟨hCore0, hSm1Ed, hEjEd, hEdBB, hEdRid, hEdPh, hEdDef, hEdAuth⟩
          have hPostEd : ∀ (ledEd : RepoLedger) (brEd : BranchRunState) (st : CheckStep) (k : Pass1AutoEditKind),
              activeStep = st → st ≠ .verify →
              let br0 : BranchRunState :=
                { brEd with
                  custody := updateCustodyHead brEd.custody brEd.submittedHead headSha .clean
                  verifiedUpstreamCommits := if headSha != sweptHead then [] else brEd.verifiedUpstreamCommits }
              CoreInv ownership { sObs with ledger := ledEd, branchRuns := upsertBranchRun sObs.branchRuns br0 } →
              ledEd.sm1 = s.ledger.sm1 →
              ledEd.ejectedDefects = s.ledger.ejectedDefects →
              brEd.branch.branch = br.branch.branch →
              brEd.runId = br.runId →
              brEd.phase = br.phase →
              brEd.defects = br.defects →
              (∀ (ledX : RepoLedger), ledX.changeAuthors = ledEd.changeAuthors →
                ∀ occ, lookupLedgerAuthors ledX occ (brEd.changes ++ brEd.ejectedChanges) =
                  lookupLedgerAuthors ledX occ (br.changes ++ br.ejectedChanges)) →
              (match (if !k.emitsConfirmedDefect then
                  if !defectsIfFactual.isEmpty then
                    Except.error (.invalidPhase "deterministicMechanicalFormat without defect" "non-empty ConfirmedDefectFinding list")
                  else
                    Except.ok ({ sObs with ledger := ledEd }, br0, [])
                else
                  if defectsIfFactual.isEmpty then
                    Except.error .factualPass1MissingDefect
                  else
                    ingestConfirmedDefects sObs ledEd br0 sweptHead defectsIfFactual) with
              | Except.error err => Except.error err
              | Except.ok (sIng, br1, openIds) =>
                match NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
                | some protNel =>
                  let parkRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                  Except.ok (finalizeTransition sIng sIng.ledger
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
                    | Except.error err => Except.error err
                    | Except.ok (brRca, cmds) => Except.ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
                  | none =>
                    match (nonDefectFindings.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none).head? with
                    | some fsrc =>
                      let flakeRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                      Except.ok (finalizeTransition sIng sIng.ledger
                        { br1 with
                          phase := .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake st fsrc))
                            (.resumeSweepStep st headSha flakeRecheck)
                          stepStartedAtMs := nowMs } nowMs [])
                    | none =>
                      if headSha != sweptHead then
                        let brNext := if k.emitsConfirmedDefect then { br1 with sweepsCompleted := br1.sweepsCompleted + 1 } else br1
                        match enterSweepStep sIng.branchRuns sIng.ledger nextSeq brNext CheckStep.allCore headSha nowMs with
                        | Except.error err => Except.error err
                        | Except.ok (led', br', cmds) => Except.ok (finalizeTransition sIng led' br' nowMs cmds)
                      else
                        match advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 st pendingRecheck headSha nowMs with
                        | Except.error err => Except.error err
                        | Except.ok (led', br', cmds) => Except.ok (finalizeTransition sIng led' br' nowMs cmds)) = Except.ok (.appended s' cmds) →
              StepPost ownership s s' cmds := by
            intro ledEd brEd st k hActEq _ br0 hCore0 hSm1Ed hEjEd hEdBB hEdRid hEdPh hEdDef hEdAuth hP
            let s0 : KernelState := { sObs with ledger := ledEd, branchRuns := upsertBranchRun sObs.branchRuns br0 }
            have hBr0In : br0 ∈ s0.branchRuns := self_mem_upsertBranchRun sObs.branchRuns br0
            have hRwf0 := hCore0.recheckWF br0 hBr0In
            dsimp only [br0] at hRwf0; rw [hEdPh, hph] at hRwf0
            have hIngSpec : ∀ (sIng : KernelState) (br1 : BranchRunState) (openIds : List DefectId),
                (if !k.emitsConfirmedDefect then
                  if !defectsIfFactual.isEmpty then
                    Except.error (.invalidPhase "deterministicMechanicalFormat without defect" "non-empty ConfirmedDefectFinding list")
                  else
                    Except.ok ({ sObs with ledger := ledEd }, br0, [])
                else
                  if defectsIfFactual.isEmpty then
                    Except.error .factualPass1MissingDefect
                  else
                    ingestConfirmedDefects sObs ledEd br0 sweptHead defectsIfFactual) = Except.ok (sIng, br1, openIds) →
                CoreInv ownership { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 } ∧
                sm1StepMono s.ledger.sm1 sIng.ledger.sm1 ∧
                sm1PreservesExpired s.ledger.sm1 sIng.ledger.sm1 ∧
                sIng.seqNo = s.seqNo ∧
                br1.branch.branch = br.branch.branch ∧
                br1.runId = br.runId ∧
                br1.phase = br.phase ∧
                (openIds = [] →
                  br1.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
                    br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) ∧
                  br ∈ sIng.branchRuns ∧
                  (sIng.branchRuns.map (·.branch.branch)).Nodup ∧
                  (∀ occ, lookupLedgerAuthors sIng.ledger occ (br1.changes ++ br1.ejectedChanges) =
                    lookupLedgerAuthors sIng.ledger occ (br.changes ++ br.ejectedChanges))) := by
              intro sIng br1 openIds hIng
              by_cases hEm : (!k.emitsConfirmedDefect) = true
              · simp only [hEm, ↓reduceIte] at hIng
                replace hIng := ite_error_eq_ok hIng
                injection hIng with hp; injection hp with h1 h2; injection h2 with h3 h4
                subst h1; subst h3; subst h4
                exact ⟨hCore0, by rw [hSm1Ed]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup,
                  by rw [hSm1Ed]; exact sm1PreservesExpired_refl _, rfl, hEdBB, hEdRid, hEdPh,
                  fun _ => ⟨by dsimp only [br0]; rw [hEdDef], hbr, hInv.branchNamesNodup, hEdAuth ledEd rfl⟩⟩
              · simp only [hEm, Bool.false_eq_true, ↓reduceIte] at hIng
                replace hIng := ite_error_eq_ok hIng
                obtain ⟨hCoreIng, hMonoIng, hSeqIng, _, hBr1B, hBr1Rid, hBr1Ph, _, hBr1Ch, hBr1EjCh, _, _, _, _, _, _⟩ :=
                  ingestConfirmedDefects_preserves (s := sObs) (br := br0) (hObsEj.trans hEjEd.symm) ⟨br, hbr, hEdBB.symm, hEdRid.symm⟩
                    ⟨activeStep, pendingRecheck, sweptHead, by rw [hEdPh, hph]⟩ hCore0 hIng
                have hIngCA : sIng.ledger.changeAuthors = ledEd.changeAuthors := by
                  unfold ingestConfirmedDefects at hIng; dsimp only at hIng
                  split at hIng
                  · cases hIng
                  · injection hIng with hp; injection hp with hS _; rw [← hS]
                refine ⟨hCoreIng, hSm1Ed ▸ hMonoIng, hSm1Ed ▸ ingestConfirmedDefects_preservesExpired hCore0.sm1SourcesNodup hIng,
                  hSeqIng, (congrArg (·.branch) hBr1B).trans hEdBB, hBr1Rid.trans hEdRid, hBr1Ph.trans hEdPh, fun hNil => ?_⟩
                subst hNil
                have hDefNd0 : (br0.defects.map (·.defectId)).Nodup := by
                  have hAll := hCore0.defectIdsNodup
                  rw [List.map_append] at hAll
                  have hBrAll := (List.nodup_append.mp hAll).2.1
                  rw [List.map_flatMap] at hBrAll
                  exact nodup_of_mem_flatMap (f := fun b => b.defects.map (·.defectId)) hBrAll hBr0In
                obtain ⟨hDefEq1, hOrigInIng, hIngNd⟩ :=
                  ingest_openIds_nil_general (s := sObs) (br := br0) hbr hInvObs.branchNamesNodup hEdBB hEdRid hDefNd0 hIng
                refine ⟨by rw [hDefEq1]; dsimp only [br0]; rw [hEdDef], hOrigInIng, hIngNd, fun occ => ?_⟩
                rw [hBr1Ch, hBr1EjCh]; exact hEdAuth sIng.ledger hIngCA occ
            split at hP
            · cases hP
            · rename_i sIng br1 openIds hIng
              obtain ⟨hCoreIng, hMonoIng, hExpIng, hSeqIng, hBr1BB, hBr1Rid, hBr1Ph, hNilSpec⟩ := hIngSpec sIng br1 openIds hIng
              let sIng1 : KernelState := { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 }
              have hBr1In : br1 ∈ sIng1.branchRuns := self_mem_upsertBranchRun sIng.branchRuns br1
              have hBr1Val := hCoreIng.branchRunsValid br1 hBr1In
              have hNextIng : sIng.seqNo < nextSeq := by rw [hSeqIng, hNextSeq]; exact Nat.lt_succ_self _
              have hSeqLeIng : nextSeq ≤ sIng.seqNo + 1 := by rw [hSeqIng, hNextSeq]; exact Nat.le_refl _
              cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
              | some protNel =>
                rw [hProt] at hP; injection hP with hEq; unfold finalizeTransition at hEq
                injection hEq with hS hC; subst hS; subst hC
                let parkRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                have hPRwf : parkRecheck.contains .verify = true → parkRecheck.contains .lint = true := by
                  dsimp only [parkRecheck]; split
                  · exact checkStep_allCore_wf
                  · exact normalizeCheckSteps_wf pendingRecheck hRwf0.1
                let brPark : BranchRunState :=
                  { br1 with
                    stagedClosures := []
                    phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                      (.resumeSweepStep st headSha parkRecheck)
                    stepStartedAtMs := nowMs }
                have hCoreP : CoreInv ownership { sIng1 with branchRuns := upsertBranchRun sIng1.branchRuns brPark } :=
                  coreInv_of_meta_update hCoreIng hBr1In (br' := brPark) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hBr1Ph, hph]; rfl)
                    hBr1Val.2.2.1 hBr1Val.2.2.2.2.2.1 (fun _ _ h => by cases h)
                    (fun h => absurd rfl h) hBr1Val.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                    ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                    ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                    ⟨hPRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    (hCoreIng.settledSeqLe br1 hBr1In) (fun _ _ h => by cases h) (hCoreIng.custodyValid br1 hBr1In)
                dsimp only [sIng1] at hCoreP
                rw [upsertBranchRun_idem sIng.branchRuns br1 brPark rfl] at hCoreP
                have hFin := stepPost_finalize (s := sIng) (nowMs := nowMs) hCoreP (sm1StepMono_refl _ hCoreIng.sm1SourcesNodup)
                  (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSeqIng), sm1Mono := hMonoIng }
              | none =>
                rw [hProt] at hP; dsimp only at hP
                cases hOpen : NonEmptyList.ofList? openIds with
                | some nel =>
                  rw [hOpen] at hP; dsimp only at hP
                  cases hRca : enterFirstPrinciplesRCA br1 nel (if headSha != sweptHead then CheckStep.allCore else pendingRecheck) headSha nowMs with
                  | error _ => rw [hRca] at hP; cases hP
                  | ok rcaOut =>
                    rcases rcaOut with ⟨brRca, cmds0⟩
                    rw [hRca] at hP; injection hP with hEq; unfold finalizeTransition at hEq
                    injection hEq with hS hC; subst hS; subst hC
                    have hEffWf : (if headSha != sweptHead then CheckStep.allCore else pendingRecheck).contains .verify = true →
                        (if headSha != sweptHead then CheckStep.allCore else pendingRecheck).contains .lint = true := by
                      split
                      · exact checkStep_allCore_wf
                      · exact hRwf0.1
                    obtain ⟨hCoreR, hAgR, hPubR, hPushR⟩ :=
                      enterFirstPrinciplesRCA_preserves hCoreIng hBr1In (by rw [hBr1Ph, hph]; rfl) hEffWf hRca
                    have hRcaBB : brRca.branch.branch = br1.branch.branch := by
                      unfold enterFirstPrinciplesRCA at hRca
                      split at hRca
                      · cases hRca
                      · split at hRca
                        · cases hRca
                        · split at hRca
                          · cases hRca
                          · injection hRca with hp; injection hp with h1 _; subst h1; rfl
                    have hUpR : upsertBranchRun sIng1.branchRuns brRca = upsertBranchRun sIng.branchRuns brRca :=
                      upsertBranchRun_idem sIng.branchRuns br1 brRca hRcaBB.symm
                    dsimp only [sIng1] at hCoreR hAgR hPubR hPushR
                    rw [hUpR] at hCoreR hAgR hPubR hPushR
                    have hFin := stepPost_finalize (s := sIng) (nowMs := nowMs) hCoreR (sm1StepMono_refl _ hCoreIng.sm1SourcesNodup) hAgR hPubR hPushR
                    exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSeqIng), sm1Mono := hMonoIng }
                | none =>
                  rw [hOpen] at hP; dsimp only at hP
                  have hOpenNil : openIds = [] := by cases openIds with | nil => rfl | cons _ _ => cases hOpen
                  obtain ⟨hDefEqBr, hOrigInIng, hIngNd, hAuthBr1⟩ := hNilSpec hOpenNil
                  cases hFlk : (nonDefectFindings.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none).head? with
                  | some fsrc =>
                    rw [hFlk] at hP; injection hP with hEq; unfold finalizeTransition at hEq
                    injection hEq with hS hC; subst hS; subst hC
                    let flakeRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                    have hFRwf : flakeRecheck.contains .verify = true → flakeRecheck.contains .lint = true := by
                      dsimp only [flakeRecheck]; split
                      · exact checkStep_allCore_wf
                      · exact normalizeCheckSteps_wf pendingRecheck hRwf0.1
                    let brPark : BranchRunState :=
                      { br1 with
                        phase := .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake st fsrc))
                          (.resumeSweepStep st headSha flakeRecheck)
                        stepStartedAtMs := nowMs }
                    have hCoreP : CoreInv ownership { sIng1 with branchRuns := upsertBranchRun sIng1.branchRuns brPark } :=
                      coreInv_of_meta_update hCoreIng hBr1In (br' := brPark) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hBr1Ph, hph]; rfl)
                        hBr1Val.2.2.1 hBr1Val.2.2.2.2.2.1 (fun _ _ h => by cases h)
                        (fun hne => ⟨rfl, (hBr1Val.2.2.2.2.2.2.2.1 hne).2⟩)
                        hBr1Val.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                        ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                        ⟨hFRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                        (hCoreIng.settledSeqLe br1 hBr1In) (fun _ _ h => by cases h) (hCoreIng.custodyValid br1 hBr1In)
                    dsimp only [sIng1] at hCoreP
                    rw [upsertBranchRun_idem sIng.branchRuns br1 brPark rfl] at hCoreP
                    have hFin := stepPost_finalize (s := sIng) (nowMs := nowMs) hCoreP (sm1StepMono_refl _ hCoreIng.sm1SourcesNodup)
                      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                    exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSeqIng), sm1Mono := hMonoIng }
                  | none =>
                  rw [hFlk] at hP; dsimp only at hP
                  by_cases hHd : (headSha != sweptHead) = true
                  · simp only [hHd, ↓reduceIte] at hP
                    let brNext : BranchRunState := if k.emitsConfirmedDefect then { br1 with sweepsCompleted := br1.sweepsCompleted + 1 } else br1
                    have hBrNextF : brNext.branch = br1.branch ∧ brNext.runId = br1.runId ∧ brNext.policy = br1.policy ∧
                        brNext.changes = br1.changes ∧ brNext.ejectedChanges = br1.ejectedChanges ∧
                        brNext.sweptChanges = br1.sweptChanges ∧ brNext.defects = br1.defects ∧
                        brNext.stagedClosures = br1.stagedClosures ∧ brNext.phase = br1.phase ∧
                        brNext.settledEffects = br1.settledEffects ∧ brNext.passedWithOverride = br1.passedWithOverride ∧
                        brNext.ciOverrideRationale = br1.ciOverrideRationale ∧ brNext.custody = br1.custody := by
                      dsimp only [brNext]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    let sIngSw : KernelState := { sIng1 with branchRuns := upsertBranchRun sIng1.branchRuns brNext }
                    have hCoreSw : CoreInv ownership sIngSw :=
                      coreInv_of_meta_update hCoreIng hBr1In (br' := brNext)
                        (congrArg (·.branch) hBrNextF.1) hBrNextF.2.1 hBrNextF.2.2.2.1 hBrNextF.2.2.2.2.1
                        hBrNextF.2.2.2.2.2.1 hBrNextF.2.2.2.2.2.2.1 (fun _ => by rw [hBr1Ph, hph]; rfl)
                        (by rw [hBrNextF.2.2.1, hBrNextF.1]; exact hBr1Val.2.2.1)
                        (by rw [hBrNextF.2.2.2.2.2.2.2.2.2.1, hBrNextF.2.1]; exact hBr1Val.2.2.2.2.2.1)
                        (by rw [hBrNextF.2.2.2.2.2.2.2.2.1, hBrNextF.2.1]; exact hBr1Val.2.2.2.2.2.2.1)
                        (by unfold stagedProposalAuthors; rw [hBrNextF.2.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.1, hBrNextF.2.2.2.1, hBrNextF.2.2.2.2.1]; exact hBr1Val.2.2.2.2.2.2.2.1)
                        (by unfold hasBranchRunOverride; rw [hBrNextF.2.2.2.2.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.2.2.2.2.2.1]; exact hBr1Val.2.2.2.2.2.2.2.2.1)
                        (by rw [hBrNextF.2.2.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.1]; exact hBr1Val.2.2.2.2.2.2.2.2.2.1)
                        (by unfold branchRunPhaseConsistency hasBranchRunOverride; rw [hBrNextF.2.2.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.2.2.2.2.2.1]; exact hBr1Val.2.2.2.2.2.2.2.2.2.2)
                        (by unfold isSafePhase isSafePending isSafeAgentCmd; rw [hBrNextF.2.2.2.2.2.2.2.2.1, hBrNextF.2.1, hBrNextF.2.2.1]; exact hCoreIng.pendingAgentSafe br1 hBr1In)
                        (by unfold prePushPhaseInv; rw [hBrNextF.2.2.2.2.2.2.2.2.1, hBrNextF.2.1, hBrNextF.2.2.2.2.2.2.2.2.2.1, hBrNextF.2.2.2.2.2.2.2.2.2.2.2.2]; exact hCoreIng.prePushSafe br1 hBr1In)
                        (by rw [hBrNextF.2.2.2.2.2.2.2.2.1]; exact hCoreIng.recheckWF br1 hBr1In)
                        (by rw [hBrNextF.2.2.2.2.2.2.2.2.2.1]; exact hCoreIng.settledSeqLe br1 hBr1In)
                        (fun p tgt hph0 => by rw [hBrNextF.2.2.2.2.2.2.2.2.1, hBr1Ph, hph] at hph0; cases hph0)
                        (by rw [hBrNextF.2.2.2.2.2.2.2.2.2.2.2.2]; exact hCoreIng.custodyValid br1 hBr1In)
                    have hUpSw : sIngSw.branchRuns = upsertBranchRun sIng.branchRuns brNext :=
                      upsertBranchRun_idem sIng.branchRuns br1 brNext (congrArg (·.branch) hBrNextF.1).symm
                    have hEntEq : enterSweepStep sIng.branchRuns sIng.ledger nextSeq brNext CheckStep.allCore headSha nowMs =
                        enterSweepStep sIngSw.branchRuns sIngSw.ledger nextSeq brNext CheckStep.allCore headSha nowMs := by
                      unfold enterSweepStep; dsimp only; rw [hUpSw]
                      split
                      · rfl
                      · rfl
                      · rw [commitStagedClosures_upsert_self_eq (br0 := br) (br := brNext) hOrigInIng hIngNd
                          ((congrArg (·.branch) hBrNextF.1).trans hBr1BB) (hBrNextF.2.1.trans hBr1Rid)
                          (by rw [hBrNextF.2.2.2.2.2.2.2.2.1, hBr1Ph])
                          (by rw [hBrNextF.2.2.2.2.2.2.1]; exact hDefEqBr)
                          (fun occ => by rw [hBrNextF.2.2.2.1, hBrNextF.2.2.2.2.1]; exact hAuthBr1 occ)]
                    rw [hEntEq] at hP
                    cases hEnt : enterSweepStep sIngSw.branchRuns sIngSw.ledger nextSeq brNext CheckStep.allCore headSha nowMs with
                    | error _ => rw [hEnt] at hP; cases hP
                    | ok res =>
                      rcases res with ⟨led', br', cmds0⟩
                      rw [hEnt] at hP; injection hP with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
                        enterSweepStep_preserves_self hCoreSw (self_mem_upsertBranchRun _ _)
                          (by rw [hBrNextF.2.2.2.2.2.2.2.2.1, hBr1Ph, hph]; rfl) hNextIng checkStep_allCore_wf hEnt
                      have hUpF : upsertBranchRun sIngSw.branchRuns br' = upsertBranchRun sIng.branchRuns br' := by
                        rw [hUpSw]; exact upsertBranchRun_idem sIng.branchRuns brNext br' hbb'.symm
                      dsimp only [sIngSw, sIng1] at hCore hMono hAg hPub hPush
                      rw [hUpF] at hCore hAg hPub hPush
                      have hFin := stepPost_finalize_seq (s := sIng) (nowMs := nowMs) hSeqLeIng hCore hMono hAg hPub hPush
                      exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSeqIng), sm1Mono := sm1StepMono_trans hMonoIng hMono hExpIng }
                  · simp only [hHd, Bool.false_eq_true, ↓reduceIte] at hP
                    have hAdvEq : advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 st pendingRecheck headSha nowMs =
                        advanceAfterCleanStep sIng1.branchRuns sIng1.ledger nextSeq br1 st pendingRecheck headSha nowMs :=
                      advanceAfterCleanStep_upsert_self_eq hCoreIng.sm1SourcesNodup hOrigInIng hIngNd hBr1BB hBr1Rid (by rw [hBr1Ph]) hDefEqBr hAuthBr1
                    rw [hAdvEq] at hP
                    cases hAdv : advanceAfterCleanStep sIng1.branchRuns sIng1.ledger nextSeq br1 st pendingRecheck headSha nowMs with
                    | error _ => rw [hAdv] at hP; cases hP
                    | ok res =>
                      rcases res with ⟨led', br', cmds0⟩
                      rw [hAdv] at hP; injection hP with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      have hNotLint : st = .lint → pendingRecheck.contains .verify = false := by
                        intro hL; subst hL; subst hActEq; exact hRwf0.2.1 pendingRecheck sweptHead rfl
                      obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
                        advanceAfterCleanStep_preserves_self hCoreIng hBr1In (by rw [hBr1Ph, hph]; rfl) hNextIng hRwf0.1 hNotLint (fun h => by cases h) hAdv
                      have hUpF : upsertBranchRun sIng1.branchRuns br' = upsertBranchRun sIng.branchRuns br' :=
                        upsertBranchRun_idem sIng.branchRuns br1 br' hbb'.symm
                      dsimp only [sIng1] at hCore hMono hAg hPub hPush
                      rw [hUpF] at hCore hAg hPub hPush
                      have hFin := stepPost_finalize_seq (s := sIng) (nowMs := nowMs) hSeqLeIng hCore hMono hAg hPub hPush
                      exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSeqIng), sm1Mono := sm1StepMono_trans hMonoIng hMono hExpIng }
          cases step <;> cases kind <;> dsimp only at hStep <;> try cases hStep
          · rw [hph] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · split at hStep
              · cases hStep
              · split at hStep
                · cases hStep
                · have hActEq : activeStep = .document := by
                    rename_i hne _ _; cases hc : (activeStep == .document) with
                    | true => exact beq_iff_eq.mp hc | false => exact absurd (by simp [bne, hc]) hne
                  cases he : editorActor? with
                  | none =>
                    rw [he] at hStep; dsimp only at hStep
                    obtain ⟨hCore0, hSm1Ed, hEjEd, hEdBB, hEdRid, hEdPh, hEdDef, hEdAuth⟩ := hEdSpec ledObs br (.inl ⟨he, rfl, rfl⟩)
                    exact hPostEd ledObs br .document .documentFactualDefect hActEq (fun h => by cases h) hCore0 hSm1Ed hEjEd hEdBB hEdRid hEdPh hEdDef hEdAuth hStep
                  | some ed =>
                    rw [he] at hStep; dsimp only at hStep
                    cases hcv : validateActorsCompatibleWithExistingCertifiers sObs (br.changes.map (·.changeId)) [ed] with
                    | error _ => rw [hcv] at hStep; cases hStep
                    | ok u =>
                      cases u; rw [hcv] at hStep; dsimp only at hStep
                      obtain ⟨hCore0, hSm1Ed, hEjEd, hEdBB, hEdRid, hEdPh, hEdDef, hEdAuth⟩ :=
                        hEdSpec (recordFixerOnRun ledObs br ed).1 (recordFixerOnRun ledObs br ed).2 (.inr ⟨ed, he, hcv, rfl⟩)
                      exact hPostEd _ _ .document .documentFactualDefect hActEq (fun h => by cases h) hCore0 hSm1Ed hEjEd hEdBB hEdRid hEdPh hEdDef hEdAuth hStep
          · rw [hph] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · split at hStep
              · cases hStep
              · split at hStep
                · cases hStep
                · have hActEq : activeStep = .lint := by
                    rename_i hne _ _; cases hc : (activeStep == .lint) with
                    | true => exact beq_iff_eq.mp hc | false => exact absurd (by simp [bne, hc]) hne
                  cases he : editorActor? with
                  | none =>
                    rw [he] at hStep; dsimp only at hStep
                    obtain ⟨hCore0, hSm1Ed, hEjEd, hEdBB, hEdRid, hEdPh, hEdDef, hEdAuth⟩ := hEdSpec ledObs br (.inl ⟨he, rfl, rfl⟩)
                    exact hPostEd ledObs br .lint .lintFactualDefect hActEq (fun h => by cases h) hCore0 hSm1Ed hEjEd hEdBB hEdRid hEdPh hEdDef hEdAuth hStep
                  | some ed =>
                    rw [he] at hStep; dsimp only at hStep
                    cases hcv : validateActorsCompatibleWithExistingCertifiers sObs (br.changes.map (·.changeId)) [ed] with
                    | error _ => rw [hcv] at hStep; cases hStep
                    | ok u =>
                      cases u; rw [hcv] at hStep; dsimp only at hStep
                      obtain ⟨hCore0, hSm1Ed, hEjEd, hEdBB, hEdRid, hEdPh, hEdDef, hEdAuth⟩ :=
                        hEdSpec (recordFixerOnRun ledObs br ed).1 (recordFixerOnRun ledObs br ed).2 (.inr ⟨ed, he, hcv, rfl⟩)
                      exact hPostEd _ _ .lint .lintFactualDefect hActEq (fun h => by cases h) hCore0 hSm1Ed hEjEd hEdBB hEdRid hEdPh hEdDef hEdAuth hStep
          · rw [hph] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · split at hStep
              · cases hStep
              · split at hStep
                · cases hStep
                · have hActEq : activeStep = .lint := by
                    rename_i hne _ _; cases hc : (activeStep == .lint) with
                    | true => exact beq_iff_eq.mp hc | false => exact absurd (by simp [bne, hc]) hne
                  cases he : editorActor? with
                  | none =>
                    rw [he] at hStep; dsimp only at hStep
                    obtain ⟨hCore0, hSm1Ed, hEjEd, hEdBB, hEdRid, hEdPh, hEdDef, hEdAuth⟩ := hEdSpec ledObs br (.inl ⟨he, rfl, rfl⟩)
                    exact hPostEd ledObs br .lint .deterministicMechanicalFormat hActEq (fun h => by cases h) hCore0 hSm1Ed hEjEd hEdBB hEdRid hEdPh hEdDef hEdAuth hStep
                  | some ed =>
                    rw [he] at hStep; dsimp only at hStep
                    cases hcv : validateActorsCompatibleWithExistingCertifiers sObs (br.changes.map (·.changeId)) [ed] with
                    | error _ => rw [hcv] at hStep; cases hStep
                    | ok u =>
                      cases u; rw [hcv] at hStep; dsimp only at hStep
                      obtain ⟨hCore0, hSm1Ed, hEjEd, hEdBB, hEdRid, hEdPh, hEdDef, hEdAuth⟩ :=
                        hEdSpec (recordFixerOnRun ledObs br ed).1 (recordFixerOnRun ledObs br ed).2 (.inr ⟨ed, he, hcv, rfl⟩)
                      exact hPostEd _ _ .lint .deterministicMechanicalFormat hActEq (fun h => by cases h) hCore0 hSm1Ed hEjEd hEdBB hEdRid hEdPh hEdDef hEdAuth hStep

theorem handlePass1AutoEditReported_deterministicFormat_forbids_defects
    (s : KernelState) (nowMs nextSeq : Nat) (runId : RunId) (step : CheckStep)
    (headSha : CommitSha) (modifiedPaths : List String) (editorActor? : Option ActorId)
    (f : ConfirmedDefectFinding) (rest : List ConfirmedDefectFinding)
    (nonDefectFindings : List GateFinding) (disp : StepJournalDisposition) :
    handlePass1AutoEditReported s nowMs nextSeq runId step .deterministicMechanicalFormat
      headSha modifiedPaths editorActor? (f :: rest) nonDefectFindings ≠ .ok disp := by
  intro h
  unfold handlePass1AutoEditReported at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hpol : br.policy with
    | none => rw [hpol] at h; cases h
    | some pol =>
      rw [hpol] at h; dsimp only at h
      cases step with
      | rebase | review | document | verify => cases h
      | lint =>
        cases hph : br.phase with
        | sweeping activeStep pendingRecheck sweptHead =>
          rw [hph] at h; dsimp only at h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          replace h := ite_error_eq_ok h
          cases hed : editorActor? with
          | none =>
            rw [hed] at h
            simp [Pass1AutoEditKind.emitsConfirmedDefect] at h
          | some ed =>
            rw [hed] at h; dsimp only at h
            split at h
            · cases h
            · simp [Pass1AutoEditKind.emitsConfirmedDefect] at h
        | _ => rw [hph] at h; cases h

theorem handlePass1AutoEditReported_factual_requires_nonempty_defects
    (s : KernelState) (nowMs nextSeq : Nat) (runId : RunId) (step : CheckStep)
    (kind : Pass1AutoEditKind) (headSha : CommitSha) (modifiedPaths : List String)
    (editorActor? : Option ActorId) (nonDefectFindings : List GateFinding)
    (disp : StepJournalDisposition)
    (hEm : kind.emitsConfirmedDefect = true) :
    handlePass1AutoEditReported s nowMs nextSeq runId step kind
      headSha modifiedPaths editorActor? [] nonDefectFindings ≠ .ok disp := by
  intro h
  unfold handlePass1AutoEditReported at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hpol : br.policy with
    | none => rw [hpol] at h; cases h
    | some pol =>
      rw [hpol] at h; dsimp only at h
      cases kind with
      | deterministicMechanicalFormat => simp [Pass1AutoEditKind.emitsConfirmedDefect] at hEm
      | documentFactualDefect | lintFactualDefect =>
        cases step <;> dsimp only at h <;> try cases h
        all_goals
          cases hph : br.phase with
          | sweeping activeStep pendingRecheck sweptHead =>
            rw [hph] at h; dsimp only at h
            replace h := ite_error_eq_ok h
            replace h := ite_error_eq_ok h
            replace h := ite_error_eq_ok h
            cases hed : editorActor? with
            | none =>
              rw [hed] at h
              simp [Pass1AutoEditKind.emitsConfirmedDefect] at h
            | some ed =>
              rw [hed] at h; dsimp only at h
              split at h
              · cases h
              · simp [Pass1AutoEditKind.emitsConfirmedDefect] at h
          | _ => rw [hph] at h; cases h

theorem handlePass1AutoEditReported_nonDefectFindings_forbids_confirmed
    (s : KernelState) (nowMs nextSeq : Nat) (runId : RunId) (step : CheckStep)
    (kind : Pass1AutoEditKind) (headSha : CommitSha) (modifiedPaths : List String)
    (editorActor? : Option ActorId) (defectsIfFactual : List ConfirmedDefectFinding)
    (nonDefectFindings : List GateFinding) (disp : StepJournalDisposition)
    (hConf : nonDefectFindings.any GateFinding.isConfirmedDefect = true) :
    handlePass1AutoEditReported s nowMs nextSeq runId step kind
      headSha modifiedPaths editorActor? defectsIfFactual nonDefectFindings ≠ .ok disp := by
  intro h
  unfold handlePass1AutoEditReported at h
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at h; cases h
  | ok br =>
    rw [hReq] at h; dsimp only at h
    cases hpol : br.policy with
    | none => rw [hpol] at h; cases h
    | some pol =>
      rw [hpol] at h; dsimp only at h
      cases step <;> cases kind <;> dsimp only at h <;> try cases h
      all_goals
        cases hph : br.phase with
        | sweeping activeStep pendingRecheck sweptHead =>
          rw [hph] at h; dsimp only at h
          replace h := ite_error_eq_ok h
          simp [hConf] at h
        | _ => rw [hph] at h; cases h

theorem handlePass1AutoEditReported_flake_never_advances_clean
    {s s' : KernelState} {nowMs nextSeq : Nat} {runId : RunId} {step : CheckStep}
    {kind : Pass1AutoEditKind} {headSha : CommitSha} {modifiedPaths : List String}
    {editorActor? : Option ActorId} {defectsIfFactual : List ConfirmedDefectFinding}
    {nonDefectFindings : List GateFinding} {fsrc : String} {cmds : List EffectCommand}
    (hFlake : (nonDefectFindings.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none).head? = some fsrc)
    (hStep : handlePass1AutoEditReported s nowMs nextSeq runId step kind headSha modifiedPaths
      editorActor? defectsIfFactual nonDefectFindings = .ok (.appended s' cmds)) :
    ∃ br' ∈ s'.branchRuns, br'.runId = runId ∧
      ((∃ protNel rem, br'.phase = .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
          (.resumeSweepStep step headSha rem)) ∨
       (∃ openIds rem, br'.phase = .firstPrinciplesRCA openIds rem headSha) ∨
       (∃ rem, br'.phase = .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake step fsrc))
          (.resumeSweepStep step headSha rem))) := by
  unfold handlePass1AutoEditReported at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    have hBrRid : br.runId = runId := by
      unfold requireBranchRun findBranchRunByRunId? at hReq
      cases hfd : s.branchRuns.find? (fun b => b.runId == runId) with
      | none => rw [hfd] at hReq; cases hReq
      | some b0 =>
        rw [hfd] at hReq; injection hReq with heq; subst b0
        have hB := List.find?_some hfd
        exact beq_iff_eq.mp hB
    rw [hReq] at hStep; dsimp only at hStep
    cases hpol : br.policy with
    | none => rw [hpol] at hStep; cases hStep
    | some pol =>
      rw [hpol] at hStep; dsimp only at hStep
      have hTail : ∀ (st : CheckStep) (sIng : KernelState) (br1 : BranchRunState) (openIds : List DefectId)
          (pendingRecheck : List CheckStep) (sweptHead : CommitSha),
          br1.runId = runId →
          (match NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
          | some protNel =>
            let parkRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
            Except.ok (finalizeTransition sIng sIng.ledger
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
              | Except.error err => Except.error err
              | Except.ok (brRca, cmds) => Except.ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
            | none =>
              match (nonDefectFindings.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none).head? with
              | some fs =>
                let flakeRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                Except.ok (finalizeTransition sIng sIng.ledger
                  { br1 with
                    phase := .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake st fs))
                      (.resumeSweepStep st headSha flakeRecheck)
                    stepStartedAtMs := nowMs } nowMs [])
              | none =>
                if headSha != sweptHead then
                  let brNext := if kind.emitsConfirmedDefect then { br1 with sweepsCompleted := br1.sweepsCompleted + 1 } else br1
                  match enterSweepStep sIng.branchRuns sIng.ledger nextSeq brNext CheckStep.allCore headSha nowMs with
                  | Except.error err => Except.error err
                  | Except.ok (led', br', cmds) => Except.ok (finalizeTransition sIng led' br' nowMs cmds)
                else
                  match advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 st pendingRecheck headSha nowMs with
                  | Except.error err => Except.error err
                  | Except.ok (led', br', cmds) => Except.ok (finalizeTransition sIng led' br' nowMs cmds)) = Except.ok (.appended s' cmds) →
          ∃ br' ∈ s'.branchRuns, br'.runId = runId ∧
            ((∃ protNel rem, br'.phase = .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                (.resumeSweepStep st headSha rem)) ∨
             (∃ openIds rem, br'.phase = .firstPrinciplesRCA openIds rem headSha) ∨
             (∃ rem, br'.phase = .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake st fsrc))
                (.resumeSweepStep st headSha rem))) := by
        intro st sIng br1 openIds pendingRecheck sweptHead hRid1 ht
        cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
        | some protNel =>
          rw [hProt] at ht; injection ht with hEq; unfold finalizeTransition at hEq
          injection hEq with hS _; subst hS
          exact ⟨_, self_mem_upsertBranchRun _ _, hRid1, .inl ⟨protNel, _, rfl⟩⟩
        | none =>
          rw [hProt] at ht; dsimp only at ht
          cases hOpen : NonEmptyList.ofList? openIds with
          | some nel =>
            rw [hOpen] at ht; dsimp only at ht
            cases hRca : enterFirstPrinciplesRCA br1 nel (if headSha != sweptHead then CheckStep.allCore else pendingRecheck) headSha nowMs with
            | error _ => rw [hRca] at ht; cases ht
            | ok rcaOut =>
              rcases rcaOut with ⟨brRca, cs0⟩
              rw [hRca] at ht; injection ht with hEq; unfold finalizeTransition at hEq
              injection hEq with hS _; subst hS
              have hRcaProps : brRca.runId = br1.runId ∧ ∃ rem, brRca.phase = .firstPrinciplesRCA nel rem headSha := by
                unfold enterFirstPrinciplesRCA at hRca
                split at hRca
                · cases hRca
                · split at hRca
                  · cases hRca
                  · split at hRca
                    · cases hRca
                    · injection hRca with hp; injection hp with h1 _; subst h1; exact ⟨rfl, _, rfl⟩
              exact ⟨_, self_mem_upsertBranchRun _ _, hRcaProps.1.trans hRid1, .inr (.inl ⟨nel, hRcaProps.2⟩)⟩
          | none =>
            rw [hOpen] at ht; dsimp only at ht
            split at ht
            · rename_i fs hEq
              have hFs : fs = fsrc := Option.some.inj (hEq.symm.trans hFlake)
              subst hFs
              injection ht with hDisp; unfold finalizeTransition at hDisp
              injection hDisp with hS _; subst hS
              exact ⟨_, self_mem_upsertBranchRun _ _, hRid1, .inr (.inr ⟨_, rfl⟩)⟩
            · rename_i hEq
              exact absurd (hEq.symm.trans hFlake) (by simp)
      cases step <;> cases kind <;> dsimp only at hStep <;> try cases hStep
      all_goals
        cases hph : br.phase with
        | sweeping activeStep pendingRecheck sweptHead =>
          rw [hph] at hStep; dsimp only at hStep
          replace hStep := ite_error_eq_ok hStep
          replace hStep := ite_error_eq_ok hStep
          replace hStep := ite_error_eq_ok hStep
          split at hStep
          · cases hStep
          · rename_i ledEd brEd hEd
            have hEdRid : brEd.runId = runId := by
              cases hed : editorActor? with
              | none => rw [hed] at hEd; cases hEd; exact hBrRid
              | some ed =>
                rw [hed] at hEd; dsimp only at hEd
                split at hEd
                · cases hEd
                · cases hEd; exact hBrRid
            split at hStep
            · cases hStep
            · rename_i sIng br1 openIds hIng
              have hBr1Rid : br1.runId = runId := by
                first
                | (simp only [Pass1AutoEditKind.emitsConfirmedDefect, Bool.not_false, ite_true] at hIng
                   replace hIng := ite_error_eq_ok hIng
                   injection hIng with hp; injection hp with _ h2; injection h2 with h3 _; subst h3; exact hEdRid)
                | (simp only [Pass1AutoEditKind.emitsConfirmedDefect, Bool.not_true, Bool.false_eq_true, ite_false] at hIng
                   replace hIng := ite_error_eq_ok hIng
                   unfold ingestConfirmedDefects at hIng; dsimp only at hIng
                   split at hIng
                   · cases hIng
                   · injection hIng with hp; injection hp with _ h2; injection h2 with h3 _; subst h3; exact hEdRid)
              exact hTail _ sIng br1 openIds pendingRecheck sweptHead hBr1Rid hStep
        | _ => rw [hph] at hStep; cases hStep

theorem handleReviewStepReported_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs nextSeq : Nat}
    {runId : RunId} {report : ReviewStepReport} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hNextSeq : nextSeq = s.seqNo + 1)
    (hStep : handleReviewStepReported s nowMs nextSeq runId report = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleReviewStepReported at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    unfold requireBranchRun findBranchRunByRunId? at hReq
    cases hfd : s.branchRuns.find? (fun b => b.runId == runId) with
    | none => rw [hfd] at hReq; cases hReq
    | some b0 =>
      rw [hfd] at hReq; injection hReq with heq; subst b0
      have hbr : br ∈ s.branchRuns := List.mem_of_find?_eq_some hfd
      cases hph : br.phase with
      | sweeping activeStep pendingRecheck sweptHead =>
        rw [hph] at hStep
        cases hAct : activeStep with
        | rebase | document | verify | lint => rw [hAct] at hStep; cases hStep
        | review =>
          rw [hAct] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · cases hpol : br.policy with
            | none => rw [hpol] at hStep; cases hStep
            | some pol =>
              rw [hpol] at hStep; dsimp only at hStep
              have hInvObs := coreInv_of_recordNonDefectFindings hInv report.findings
              obtain ⟨_, _, hObsSm1, _, hObsEj, _, _⟩ := recordNonDefectFindings_fields s.ledger report.findings
              let ledObs := recordNonDefectFindings s.ledger report.findings
              let brWP : BranchRunState := { br with lastObservedChangedPaths := report.allChangedPaths.toList }
              let sObs : KernelState := { s with ledger := ledObs }
              have hBrObsVal := hInvObs.branchRunsValid br hbr
              have hCoreWP : CoreInv ownership { sObs with branchRuns := upsertBranchRun sObs.branchRuns brWP } :=
                coreInv_of_meta_update hInvObs hbr (br' := brWP) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hph]; rfl)
                  hBrObsVal.2.2.1 hBrObsVal.2.2.2.2.2.1 hBrObsVal.2.2.2.2.2.2.1 hBrObsVal.2.2.2.2.2.2.2.1
                  hBrObsVal.2.2.2.2.2.2.2.2.1 hBrObsVal.2.2.2.2.2.2.2.2.2.1 hBrObsVal.2.2.2.2.2.2.2.2.2.2
                  (hInvObs.pendingAgentSafe br hbr) (hInvObs.prePushSafe br hbr)
                  (hInvObs.recheckWF br hbr)
                  (hInvObs.settledSeqLe br hbr) (hInvObs.pendingMetaValid br hbr) (hInvObs.custodyValid br hbr)
              have hRwf := hInv.recheckWF br hbr
              rw [hph, hAct] at hRwf
              have hIngSpec : ∀ (confirmed : List ConfirmedDefectFinding) sIng br1 openIds,
                  (if !confirmed.isEmpty then ingestConfirmedDefects s ledObs brWP report.headSha confirmed
                   else Except.ok ({ s with ledger := ledObs }, brWP, [])) = .ok (sIng, br1, openIds) →
                  CoreInv ownership { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 } ∧
                  sm1StepMono s.ledger.sm1 sIng.ledger.sm1 ∧
                  sm1PreservesExpired s.ledger.sm1 sIng.ledger.sm1 ∧
                  sIng.seqNo = s.seqNo ∧
                  br1.branch.branch = br.branch.branch ∧
                  br1.runId = br.runId ∧
                  br1.phase = br.phase ∧
                  br1.changes = br.changes ∧
                  br1.ejectedChanges = br.ejectedChanges ∧
                  (openIds = [] →
                    br1.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
                      br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) ∧
                    br ∈ sIng.branchRuns ∧
                    (sIng.branchRuns.map (·.branch.branch)).Nodup) := by
                intro confirmed sIng br1 openIds hIng
                by_cases hc : (!confirmed.isEmpty) = true
                · simp only [hc, ↓reduceIte] at hIng
                  obtain ⟨hCI, hMI, hSI, _, hBI, hRI, hPI, _, hChI, hEjI, _, _, _, _, _, _⟩ :=
                    ingestConfirmedDefects_preserves (br := brWP) hObsEj.symm ⟨br, hbr, rfl, rfl⟩
                      ⟨.review, pendingRecheck, sweptHead, by dsimp only [brWP]; rw [hph, hAct]⟩ hCoreWP hIng
                  refine ⟨hCI, hObsSm1 ▸ hMI, hObsSm1 ▸ ingestConfirmedDefects_preservesExpired hInvObs.sm1SourcesNodup hIng, hSI, congrArg (·.branch) hBI, hRI, hPI, hChI, hEjI, fun hNil => ?_⟩
                  subst hNil
                  have hDefNd : (brWP.defects.map (·.defectId)).Nodup := by
                    have hAll := hInv.defectIdsNodup
                    rw [List.map_append] at hAll
                    have hBrAll := (List.nodup_append.mp hAll).2.1
                    rw [List.map_flatMap] at hBrAll
                    exact nodup_of_mem_flatMap (f := fun b => b.defects.map (·.defectId)) hBrAll hbr
                  exact ingest_openIds_nil_general (br := brWP) hbr hInv.branchNamesNodup rfl rfl hDefNd hIng
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hIng
                  injection hIng with hp; injection hp with h1 h2; injection h2 with h3 h4
                  subst h1; subst h3; subst h4
                  exact ⟨hCoreWP, by rw [hObsSm1]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup, by rw [hObsSm1]; exact sm1PreservesExpired_refl _, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun _ => ⟨rfl, hbr, hInv.branchNamesNodup⟩⟩
              split at hStep
              · cases hStep
              · rename_i sIng br1 openIds hIng
                have hBrWPEq : { br with lastObservedChangedPaths := report.allChangedPaths.toList, policy := some pol, phase := .sweeping .review pendingRecheck sweptHead } = brWP := by
                  dsimp only [brWP]; cases br; dsimp only at hpol hph hAct ⊢; rw [hpol, hph, hAct]
                rw [hBrWPEq] at hIng
                obtain ⟨hCoreIng, hMonoIng, hSrcsIng, hSeqIng, hBr1BB, hBr1Rid, hBr1Ph, hBr1Ch, hBr1Ej, hNilSpec⟩ :=
                  hIngSpec _ sIng br1 openIds hIng
                let sIng1 : KernelState := { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 }
                have hBr1In : br1 ∈ sIng1.branchRuns := self_mem_upsertBranchRun sIng.branchRuns br1
                have hBr1Val := hCoreIng.branchRunsValid br1 hBr1In
                cases hOpen : NonEmptyList.ofList? openIds with
                | some nel =>
                  rw [hOpen] at hStep; dsimp only at hStep
                  cases hRca : enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
                  | error _ => rw [hRca] at hStep; cases hStep
                  | ok rcaOut =>
                    rcases rcaOut with ⟨brRca, cmds0⟩
                    rw [hRca] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                    injection hEq with hS hC; subst hS; subst hC
                    obtain ⟨hCoreR, hAgR, hPubR, hPushR⟩ :=
                      enterFirstPrinciplesRCA_preserves hCoreIng hBr1In (by rw [hBr1Ph, hph]; rfl) hRwf.1 hRca
                    have hRcaBB : brRca.branch.branch = br1.branch.branch := by
                      unfold enterFirstPrinciplesRCA at hRca
                      split at hRca
                      · cases hRca
                      · split at hRca
                        · cases hRca
                        · split at hRca
                          · cases hRca
                          · injection hRca with hp; injection hp with h1 _; subst h1; rfl
                    have hUpR : upsertBranchRun sIng1.branchRuns brRca = upsertBranchRun sIng.branchRuns brRca :=
                      upsertBranchRun_idem sIng.branchRuns br1 brRca hRcaBB.symm
                    dsimp only [sIng1] at hCoreR hAgR hPubR hPushR
                    rw [hUpR] at hCoreR hAgR hPubR hPushR
                    have hFin := stepPost_finalize (s := sIng) (nowMs := nowMs) hCoreR (sm1StepMono_refl _ hCoreIng.sm1SourcesNodup) hAgR hPubR hPushR
                    exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSeqIng), sm1Mono := hMonoIng }
                | none =>
                  rw [hOpen] at hStep; dsimp only at hStep
                  have hOpenNil : openIds = [] := by cases openIds with | nil => rfl | cons _ _ => cases hOpen
                  obtain ⟨hDefEq1, hBrInIng, hIngNd⟩ := hNilSpec hOpenNil
                  split at hStep
                  · rename_i fsrc _
                    injection hStep with hEq; unfold finalizeTransition at hEq
                    injection hEq with hS hC; subst hS; subst hC
                    let brPark : BranchRunState :=
                      { br1 with
                        phase := .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake .review fsrc))
                          (.resumeSweepStep .review report.headSha pendingRecheck)
                        stepStartedAtMs := nowMs }
                    have hCoreP : CoreInv ownership { sIng1 with branchRuns := upsertBranchRun sIng1.branchRuns brPark } :=
                      coreInv_of_meta_update hCoreIng hBr1In (br' := brPark) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hBr1Ph, hph]; rfl)
                        hBr1Val.2.2.1 hBr1Val.2.2.2.2.2.1 (fun _ _ h => by cases h)
                        (fun hne => ⟨rfl, (hBr1Val.2.2.2.2.2.2.2.1 hne).2⟩)
                        hBr1Val.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                        ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                        ⟨hRwf.1, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                        (hCoreIng.settledSeqLe br1 hBr1In) (fun _ _ h => by cases h) (hCoreIng.custodyValid br1 hBr1In)
                    dsimp only [sIng1] at hCoreP
                    rw [upsertBranchRun_idem sIng.branchRuns br1 brPark rfl] at hCoreP
                    have hFin := stepPost_finalize (s := sIng) (nowMs := nowMs) hCoreP (sm1StepMono_refl _ hCoreIng.sm1SourcesNodup)
                      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                    exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSeqIng), sm1Mono := hMonoIng }
                  · split at hStep
                    · cases hStep
                    · have hAdvEq : advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 .review pendingRecheck report.headSha nowMs =
                          advanceAfterCleanStep sIng1.branchRuns sIng1.ledger nextSeq br1 .review pendingRecheck report.headSha nowMs :=
                        advanceAfterCleanStep_upsert_self_eq hCoreIng.sm1SourcesNodup hBrInIng hIngNd hBr1BB hBr1Rid (by rw [hBr1Ph]) hDefEq1 (fun _ => by rw [hBr1Ch, hBr1Ej])
                      rw [hAdvEq] at hStep
                      cases hAdv : advanceAfterCleanStep sIng1.branchRuns sIng1.ledger nextSeq br1 .review pendingRecheck report.headSha nowMs with
                      | error _ => rw [hAdv] at hStep; cases hStep
                      | ok res =>
                        rcases res with ⟨led', br', cmds0⟩
                        rw [hAdv] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                        injection hEq with hS hC; subst hS; subst hC
                        obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
                          advanceAfterCleanStep_preserves_self hCoreIng hBr1In (by rw [hBr1Ph, hph]; rfl)
                            (by rw [hSeqIng, hNextSeq]; exact Nat.lt_succ_self _) hRwf.1 (fun h => by cases h) (fun h => by cases h) hAdv
                        have hUpF : upsertBranchRun sIng1.branchRuns br' = upsertBranchRun sIng.branchRuns br' :=
                          upsertBranchRun_idem sIng.branchRuns br1 br' hbb'.symm
                        dsimp only [sIng1] at hCore hAg hPub hPush
                        rw [hUpF] at hCore hAg hPub hPush
                        have hFin := stepPost_finalize_seq (s := sIng) (nowMs := nowMs)
                          (by rw [hSeqIng, hNextSeq]; exact Nat.le_refl _) hCore hMono hAg hPub hPush
                        exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSeqIng), sm1Mono := sm1StepMono_trans hMonoIng hMono hSrcsIng }
      | firstPrinciplesRCA _ _ _ | awaitingEffect _ _ | awaitingCI _ _ | parkedForOwner _ _
      | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
        rw [hph] at hStep; cases hStep

theorem handleVerifyStepReported_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs nextSeq : Nat}
    {runId : RunId} {report : VerifyStepReport} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hNextSeq : nextSeq = s.seqNo + 1)
    (hStep : handleVerifyStepReported s nowMs nextSeq runId report = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleVerifyStepReported at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    unfold requireBranchRun findBranchRunByRunId? at hReq
    cases hfd : s.branchRuns.find? (fun b => b.runId == runId) with
    | none => rw [hfd] at hReq; cases hReq
    | some b0 =>
      rw [hfd] at hReq; injection hReq with heq; subst b0
      have hbr : br ∈ s.branchRuns := List.mem_of_find?_eq_some hfd
      cases hph : br.phase with
      | sweeping activeStep pendingRecheck sweptHead =>
        rw [hph] at hStep
        cases hAct : activeStep with
        | rebase | review | document | lint => rw [hAct] at hStep; cases hStep
        | verify =>
          rw [hAct] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · cases hpol : br.policy with
            | none => rw [hpol] at hStep; cases hStep
            | some pol =>
              rw [hpol] at hStep; dsimp only at hStep
              have hInvObs := coreInv_of_recordNonDefectFindings hInv report.findings
              obtain ⟨_, _, hObsSm1, _, hObsEj, _, _⟩ := recordNonDefectFindings_fields s.ledger report.findings
              let ledObs := recordNonDefectFindings s.ledger report.findings
              let sObs : KernelState := { s with ledger := ledObs }
              have hBrObsVal := hInvObs.branchRunsValid br hbr
              have hRwf := hInv.recheckWF br hbr
              rw [hph, hAct] at hRwf
              have hHasLint : pendingRecheck.contains .lint = true :=
                hRwf.1 (hRwf.2.2 pendingRecheck sweptHead rfl)
              have hUpObsId : upsertBranchRun s.branchRuns br = s.branchRuns := by
                rw [upsertBranchRun_replace_map hbr rfl]
                conv => rhs; rw [← List.map_id s.branchRuns]
                apply List.map_congr_left; intro x hx
                by_cases h : (x.branch.branch == br.branch.branch) = true
                · have heq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp h); subst heq; simp
                · simp [h]
              have hCoreObsUp : CoreInv ownership { s with ledger := ledObs, branchRuns := upsertBranchRun s.branchRuns br } := by
                rw [hUpObsId]; exact hInvObs
              have hParkSimple : ∀ (pr : ParkingReason) (tgt : ParkedResumeTarget),
                  (tgt = .resumeSweepStep .verify report.headSha pendingRecheck ∨
                   tgt = .clearVerifyNoSurface report.headSha pendingRecheck) →
                  StepPost ownership s
                    { ledger := ledObs, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                      branchRuns := upsertBranchRun s.branchRuns { br with phase := .parkedForOwner (NonEmptyList.singleton pr) tgt, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } } [] := by
                intro pr tgt hTgt
                let brP : BranchRunState := { br with phase := .parkedForOwner (NonEmptyList.singleton pr) tgt, stepStartedAtMs := nowMs }
                have hCoreP : CoreInv ownership { sObs with branchRuns := upsertBranchRun sObs.branchRuns brP } :=
                  coreInv_of_meta_update hInvObs hbr (br' := brP) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hph]; rfl)
                    hBrObsVal.2.2.1 hBrObsVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
                    (fun hne => ⟨by rcases hTgt with rfl | rfl <;> rfl, (hBrObsVal.2.2.2.2.2.2.2.1 hne).2⟩)
                    hBrObsVal.2.2.2.2.2.2.2.2.1 (fun h => by dsimp only [brP] at h; rcases hTgt with hEq | hEq <;> rw [hEq] at h <;> cases h)
                    ⟨(fun rs h rem hEq => by
                      dsimp only [brP] at hEq
                      rcases hTgt with h | h <;> rw [h] at hEq
                      · cases hEq
                      · injection hEq with _ h2; injection h2 with _ h3; subst h3; exact hHasLint),
                     by dsimp only [brP]; rcases hTgt with h | h <;> rw [h] <;> trivial⟩
                    (fun _ _ h => by cases h)
                    ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                    ⟨by rcases hTgt with h | h <;> simp only [brP, h, phasePendingRecheck] <;> exact hRwf.1,
                     (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    (hInvObs.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInvObs.custodyValid br hbr)
                exact stepPost_finalize (s := s) (led' := ledObs) (br' := brP) hCoreP
                  (by rw [hObsSm1]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup)
                  (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
              have hIngSpec : ∀ (confirmed : List ConfirmedDefectFinding) sIng br1 openIds,
                  (if !confirmed.isEmpty then ingestConfirmedDefects s ledObs br report.headSha confirmed
                   else Except.ok ({ s with ledger := ledObs }, br, [])) = .ok (sIng, br1, openIds) →
                  CoreInv ownership { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 } ∧
                  sm1StepMono s.ledger.sm1 sIng.ledger.sm1 ∧
                  sm1PreservesExpired s.ledger.sm1 sIng.ledger.sm1 ∧
                  sIng.seqNo = s.seqNo ∧
                  br1.branch.branch = br.branch.branch ∧
                  br1.runId = br.runId ∧
                  br1.phase = br.phase ∧
                  br1.changes = br.changes ∧
                  br1.ejectedChanges = br.ejectedChanges ∧
                  (openIds = [] →
                    br1.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) =
                      br.defects.map (fun d => (d.source, d.attributedChanges, d.systemicClosure)) ∧
                    br ∈ sIng.branchRuns ∧
                    (sIng.branchRuns.map (·.branch.branch)).Nodup) := by
                intro confirmed sIng br1 openIds hIng
                by_cases hc : (!confirmed.isEmpty) = true
                · simp only [hc, ↓reduceIte] at hIng
                  obtain ⟨hCI, hMI, hSI, _, hBI, hRI, hPI, _, hChI, hEjI, _, _, _, _, _, _⟩ :=
                    ingestConfirmedDefects_preserves hObsEj.symm ⟨br, hbr, rfl, rfl⟩
                      ⟨.verify, pendingRecheck, sweptHead, by rw [hph, hAct]⟩ hCoreObsUp hIng
                  refine ⟨hCI, hObsSm1 ▸ hMI, hObsSm1 ▸ ingestConfirmedDefects_preservesExpired hInvObs.sm1SourcesNodup hIng, hSI, congrArg (·.branch) hBI, hRI, hPI, hChI, hEjI, fun hNil => ?_⟩
                  subst hNil
                  have hDefNd : (br.defects.map (·.defectId)).Nodup := by
                    have hAll := hInv.defectIdsNodup
                    rw [List.map_append] at hAll
                    have hBrAll := (List.nodup_append.mp hAll).2.1
                    rw [List.map_flatMap] at hBrAll
                    exact nodup_of_mem_flatMap (f := fun b => b.defects.map (·.defectId)) hBrAll hbr
                  exact ingest_openIds_nil_general (br := br) hbr hInv.branchNamesNodup rfl rfl hDefNd hIng
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hIng
                  injection hIng with hp; injection hp with h1 h2; injection h2 with h3 h4
                  subst h1; subst h3; subst h4
                  exact ⟨hCoreObsUp, by rw [hObsSm1]; exact sm1StepMono_refl _ hInv.sm1SourcesNodup, by rw [hObsSm1]; exact sm1PreservesExpired_refl _, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun _ => ⟨rfl, hbr, hInv.branchNamesNodup⟩⟩
              have hParkIng : ∀ (sIng : KernelState) (br1 : BranchRunState) (pr : ParkingReason) (tgt : ParkedResumeTarget),
                  CoreInv ownership { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 } →
                  sm1StepMono s.ledger.sm1 sIng.ledger.sm1 →
                  sIng.seqNo = s.seqNo →
                  br1.phase = br.phase →
                  (tgt = .resumeSweepStep .verify report.headSha pendingRecheck ∨
                   tgt = .clearVerifyNoSurface report.headSha pendingRecheck) →
                  StepPost ownership s
                    { ledger := sIng.ledger, seqNo := sIng.seqNo + 1, lastTimestampMs := nowMs,
                      branchRuns := upsertBranchRun sIng.branchRuns { br1 with phase := .parkedForOwner (NonEmptyList.singleton pr) tgt, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } } [] := by
                intro sIng br1 pr tgt hCI hMI hSI hPI hTgt
                let sI1 : KernelState := { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 }
                have hBr1In : br1 ∈ sI1.branchRuns := self_mem_upsertBranchRun sIng.branchRuns br1
                have hBr1Val := hCI.branchRunsValid br1 hBr1In
                let brP : BranchRunState := { br1 with phase := .parkedForOwner (NonEmptyList.singleton pr) tgt, stepStartedAtMs := nowMs }
                have hCoreP : CoreInv ownership { sI1 with branchRuns := upsertBranchRun sI1.branchRuns brP } :=
                  coreInv_of_meta_update hCI hBr1In (br' := brP) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPI, hph]; rfl)
                    hBr1Val.2.2.1 hBr1Val.2.2.2.2.2.1 (fun _ _ h => by cases h)
                    (fun hne => ⟨by rcases hTgt with h | h <;> simp only [brP, h, allowStagedClosuresInPhase], (hBr1Val.2.2.2.2.2.2.2.1 hne).2⟩)
                    hBr1Val.2.2.2.2.2.2.2.2.1 (fun h => by dsimp only [brP] at h; rcases hTgt with hEq | hEq <;> rw [hEq] at h <;> cases h)
                    ⟨(fun rs h rem hEq => by
                      dsimp only [brP] at hEq
                      rcases hTgt with h | h <;> rw [h] at hEq
                      · cases hEq
                      · injection hEq with _ h2; injection h2 with _ h3; subst h3; exact hHasLint),
                     by dsimp only [brP]; rcases hTgt with h | h <;> rw [h] <;> trivial⟩
                    (fun _ _ h => by cases h)
                    ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                    ⟨by rcases hTgt with h | h <;> simp only [brP, h, phasePendingRecheck] <;> exact hRwf.1,
                     (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    (hCI.settledSeqLe br1 hBr1In) (fun _ _ h => by cases h) (hCI.custodyValid br1 hBr1In)
                dsimp only [sI1] at hCoreP
                rw [upsertBranchRun_idem sIng.branchRuns br1 brP rfl] at hCoreP
                have hFin := stepPost_finalize (s := sIng) (nowMs := nowMs) (br' := brP) hCoreP (sm1StepMono_refl _ hCI.sm1SourcesNodup)
                  (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSI), sm1Mono := hMI }
              have hRcaIng : ∀ (sIng : KernelState) (br1 : BranchRunState) (nel : NonEmptyList DefectId) (brRca : BranchRunState) (cmds0 : List EffectCommand),
                  CoreInv ownership { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 } →
                  sm1StepMono s.ledger.sm1 sIng.ledger.sm1 →
                  sIng.seqNo = s.seqNo →
                  br1.phase = br.phase →
                  enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs = .ok (brRca, cmds0) →
                  StepPost ownership s
                    { ledger := sIng.ledger, seqNo := sIng.seqNo + 1, lastTimestampMs := nowMs,
                      branchRuns := upsertBranchRun sIng.branchRuns { brRca with lastActivityAtMs := nowMs } } cmds0 := by
                intro sIng br1 nel brRca cmds0 hCI hMI hSI hPI hRca
                let sI1 : KernelState := { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 }
                have hBr1In : br1 ∈ sI1.branchRuns := self_mem_upsertBranchRun sIng.branchRuns br1
                obtain ⟨hCoreR, hAgR, hPubR, hPushR⟩ :=
                  enterFirstPrinciplesRCA_preserves hCI hBr1In (by rw [hPI, hph]; rfl) hRwf.1 hRca
                have hRcaBB : brRca.branch.branch = br1.branch.branch := by
                  unfold enterFirstPrinciplesRCA at hRca
                  split at hRca
                  · cases hRca
                  · split at hRca
                    · cases hRca
                    · split at hRca
                      · cases hRca
                      · injection hRca with hp; injection hp with h1 _; subst h1; rfl
                have hUpR : upsertBranchRun sI1.branchRuns brRca = upsertBranchRun sIng.branchRuns brRca :=
                  upsertBranchRun_idem sIng.branchRuns br1 brRca hRcaBB.symm
                dsimp only [sI1] at hCoreR hAgR hPubR hPushR
                rw [hUpR] at hCoreR hAgR hPubR hPushR
                have hFin := stepPost_finalize (s := sIng) (nowMs := nowMs) hCoreR (sm1StepMono_refl _ hCI.sm1SourcesNodup) hAgR hPubR hPushR
                exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSI), sm1Mono := hMI }
              cases hv : report.verdict with
              | noGo _ =>
                rw [hv] at hStep; dsimp only at hStep; unfold handleVerifyNoGo at hStep; dsimp only at hStep
                split at hStep
                · injection hStep with hEq; unfold finalizeTransition at hEq
                  injection hEq with hS hC; subst hS; subst hC
                  exact hParkSimple _ _ (.inl rfl)
                · split at hStep
                  · cases hStep
                  · rename_i sIng br1 openIds hing
                    obtain ⟨hCI, hMI, hSI, _, _, _, hPI, _, _, _, _, _, _, _, _, _⟩ :=
                      ingestConfirmedDefects_preserves hObsEj.symm ⟨br, hbr, rfl, rfl⟩
                        ⟨.verify, pendingRecheck, sweptHead, by rw [hph, hAct]⟩ hCoreObsUp hing
                    cases hOpen : NonEmptyList.ofList? openIds with
                    | some nel =>
                      rw [hOpen] at hStep; dsimp only at hStep
                      cases hRca : enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
                      | error _ => rw [hRca] at hStep; cases hStep
                      | ok rcaOut =>
                        rcases rcaOut with ⟨brRca, cmds0⟩
                        rw [hRca] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                        injection hEq with hS hC; subst hS; subst hC
                        exact hRcaIng sIng br1 nel brRca cmds0 hCI (hObsSm1 ▸ hMI) hSI hPI hRca
                    | none =>
                      rw [hOpen] at hStep; dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      exact hParkIng sIng br1 _ _ hCI (hObsSm1 ▸ hMI) hSI hPI (.inl rfl)
              | inconclusive reason =>
                rw [hv] at hStep; dsimp only at hStep; unfold handleVerifyInconclusive at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · rename_i sIng br1 openIds hIng
                  obtain ⟨hCI, hMI, _, hSI, _, _, hPI, _, _, _⟩ := hIngSpec _ sIng br1 openIds hIng
                  cases hOpen : NonEmptyList.ofList? openIds with
                  | some nel =>
                    rw [hOpen] at hStep; dsimp only at hStep
                    cases hRca : enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
                    | error _ => rw [hRca] at hStep; cases hStep
                    | ok rcaOut =>
                      rcases rcaOut with ⟨brRca, cmds0⟩
                      rw [hRca] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      exact hRcaIng sIng br1 nel brRca cmds0 hCI hMI hSI hPI hRca
                  | none =>
                    rw [hOpen] at hStep; dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                    injection hEq with hS hC; subst hS; subst hC
                    exact hParkIng sIng br1 _ _ hCI hMI hSI hPI (.inl rfl)
              | noSurface claims =>
                rw [hv] at hStep; dsimp only at hStep; unfold handleVerifyNoSurface at hStep; dsimp only at hStep
                replace hStep := ite_error_eq_ok hStep
                replace hStep := ite_error_eq_ok hStep
                split at hStep
                · cases hStep
                · rename_i sIng br1 openIds hIng
                  obtain ⟨hCI, hMI, hSrcsI, hSI, hBr1BB, hBr1Rid, hPI, hBr1Ch, hBr1Ej, hNilSpec⟩ :=
                    hIngSpec _ sIng br1 openIds hIng
                  cases hOpen : NonEmptyList.ofList? openIds with
                  | some nel =>
                    rw [hOpen] at hStep; dsimp only at hStep
                    cases hRca : enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
                    | error _ => rw [hRca] at hStep; cases hStep
                    | ok rcaOut =>
                      rcases rcaOut with ⟨brRca, cmds0⟩
                      rw [hRca] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      exact hRcaIng sIng br1 nel brRca cmds0 hCI hMI hSI hPI hRca
                  | none =>
                    rw [hOpen] at hStep; dsimp only at hStep
                    have hOpenNil : openIds = [] := by cases openIds with | nil => rfl | cons _ _ => cases hOpen
                    obtain ⟨hDefEq1, hBrInIng, hIngNd⟩ := hNilSpec hOpenNil
                    split at hStep
                    · injection hStep with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      exact hParkIng sIng br1 _ _ hCI hMI hSI hPI (.inl rfl)
                    · split at hStep
                      · injection hStep with hEq; unfold finalizeTransition at hEq
                        injection hEq with hS hC; subst hS; subst hC
                        exact hParkIng sIng br1 _ _ hCI hMI hSI hPI (.inl rfl)
                      · split at hStep
                        · injection hStep with hEq; unfold finalizeTransition at hEq
                          injection hEq with hS hC; subst hS; subst hC
                          exact hParkIng sIng br1 _ _ hCI hMI hSI hPI (.inl rfl)
                        · cases hns : pol.noSurface with
                          | park =>
                            rw [hns] at hStep; dsimp only at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                            injection hEq with hS hC; subst hS; subst hC
                            exact hParkIng sIng br1 _ _ hCI hMI hSI hPI (.inr rfl)
                          | proceed =>
                            rw [hns] at hStep; dsimp only at hStep
                            let sI1 : KernelState := { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 }
                            have hAdvEq : advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 .verify pendingRecheck report.headSha nowMs =
                                advanceAfterCleanStep sI1.branchRuns sI1.ledger nextSeq br1 .verify pendingRecheck report.headSha nowMs :=
                              advanceAfterCleanStep_upsert_self_eq hCI.sm1SourcesNodup hBrInIng hIngNd hBr1BB hBr1Rid (by rw [hPI]) hDefEq1 (fun _ => by rw [hBr1Ch, hBr1Ej])
                            rw [hAdvEq] at hStep
                            cases hAdv : advanceAfterCleanStep sI1.branchRuns sI1.ledger nextSeq br1 .verify pendingRecheck report.headSha nowMs with
                            | error _ => rw [hAdv] at hStep; cases hStep
                            | ok res =>
                              rcases res with ⟨led', br', cmds0⟩
                              rw [hAdv] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                              injection hEq with hS hC; subst hS; subst hC
                              obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
                                advanceAfterCleanStep_preserves_self hCI (self_mem_upsertBranchRun _ _) (by rw [hPI, hph]; rfl)
                                  (by rw [hSI, hNextSeq]; exact Nat.lt_succ_self _) hRwf.1 (fun h => by cases h) (fun h => by cases h) hAdv
                              have hUpF : upsertBranchRun sI1.branchRuns br' = upsertBranchRun sIng.branchRuns br' :=
                                upsertBranchRun_idem sIng.branchRuns br1 br' hbb'.symm
                              dsimp only [sI1] at hCore hAg hPub hPush
                              rw [hUpF] at hCore hAg hPub hPush
                              have hFin := stepPost_finalize_seq (s := sIng) (nowMs := nowMs)
                                (by rw [hSI, hNextSeq]; exact Nat.le_refl _) hCore hMono hAg hPub hPush
                              exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSI), sm1Mono := sm1StepMono_trans hMI hMono hSrcsI }
              | go claims _ =>
                rw [hv] at hStep; dsimp only at hStep; unfold handleVerifyGo at hStep; dsimp only at hStep
                replace hStep := ite_error_eq_ok hStep
                replace hStep := ite_error_eq_ok hStep
                replace hStep := ite_error_eq_ok hStep
                split at hStep
                · cases hStep
                · rename_i sIng br1 openIds hIng
                  obtain ⟨hCI, hMI, hSrcsI, hSI, hBr1BB, hBr1Rid, hPI, hBr1Ch, hBr1Ej, hNilSpec⟩ :=
                    hIngSpec _ sIng br1 openIds hIng
                  cases hOpen : NonEmptyList.ofList? openIds with
                  | some nel =>
                    rw [hOpen] at hStep; dsimp only at hStep
                    cases hRca : enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
                    | error _ => rw [hRca] at hStep; cases hStep
                    | ok rcaOut =>
                      rcases rcaOut with ⟨brRca, cmds0⟩
                      rw [hRca] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      exact hRcaIng sIng br1 nel brRca cmds0 hCI hMI hSI hPI hRca
                  | none =>
                    rw [hOpen] at hStep; dsimp only at hStep
                    have hOpenNil : openIds = [] := by cases openIds with | nil => rfl | cons _ _ => cases hOpen
                    obtain ⟨hDefEq1, hBrInIng, hIngNd⟩ := hNilSpec hOpenNil
                    split at hStep
                    · injection hStep with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      exact hParkIng sIng br1 _ _ hCI hMI hSI hPI (.inl rfl)
                    · split at hStep
                      · injection hStep with hEq; unfold finalizeTransition at hEq
                        injection hEq with hS hC; subst hS; subst hC
                        exact hParkIng sIng br1 _ _ hCI hMI hSI hPI (.inl rfl)
                      · let lintCov := pol.lintCoveredByVerify && pol.commands.verify.isSome && pol.commands.lint.isNone && pol.commands.format.isNone
                        let sI1 : KernelState := { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 }
                        have hAdvEq : advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 .verify pendingRecheck report.headSha nowMs lintCov =
                            advanceAfterCleanStep sI1.branchRuns sI1.ledger nextSeq br1 .verify pendingRecheck report.headSha nowMs lintCov :=
                          advanceAfterCleanStep_upsert_self_eq hCI.sm1SourcesNodup hBrInIng hIngNd hBr1BB hBr1Rid (by rw [hPI]) hDefEq1 (fun _ => by rw [hBr1Ch, hBr1Ej])
                        rw [hAdvEq] at hStep
                        cases hAdv : advanceAfterCleanStep sI1.branchRuns sI1.ledger nextSeq br1 .verify pendingRecheck report.headSha nowMs lintCov with
                        | error _ => rw [hAdv] at hStep; cases hStep
                        | ok res =>
                          rcases res with ⟨led', br', cmds0⟩
                          rw [hAdv] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                          injection hEq with hS hC; subst hS; subst hC
                          obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
                            advanceAfterCleanStep_preserves_self hCI (self_mem_upsertBranchRun _ _) (by rw [hPI, hph]; rfl)
                              (by rw [hSI, hNextSeq]; exact Nat.lt_succ_self _) hRwf.1 (fun h => by cases h) (fun _ => rfl) hAdv
                          have hUpF : upsertBranchRun sI1.branchRuns br' = upsertBranchRun sIng.branchRuns br' :=
                            upsertBranchRun_idem sIng.branchRuns br1 br' hbb'.symm
                          dsimp only [sI1] at hCore hAg hPub hPush
                          rw [hUpF] at hCore hAg hPub hPush
                          have hFin := stepPost_finalize_seq (s := sIng) (nowMs := nowMs)
                            (by rw [hSI, hNextSeq]; exact Nat.le_refl _) hCore hMono hAg hPub hPush
                          exact { hFin with seqEq := hFin.seqEq.trans (congrArg (· + 1) hSI), sm1Mono := sm1StepMono_trans hMI hMono hSrcsI }
      | firstPrinciplesRCA _ _ _ | awaitingEffect _ _ | awaitingCI _ _ | parkedForOwner _ _
      | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
        rw [hph] at hStep; cases hStep

theorem evaluateSingleProposal_immShape_stateOrRisk
    {runs : List BranchRunState} {ledger : RepoLedger} {br : BranchRunState} {sweptHead : CommitSha}
    {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record}
    {prop : PersistedClosureProposal} {res : ProposalEvalOutcome}
    (hNd : (sm1s.map (·.source)).Nodup)
    (hImm : isImmediateOwnerOnlyShape prop = true)
    (hNoPark : res.parkReasons = [])
    (heval : evaluateSingleProposal runs ledger br sweptHead defs sm1s expSm1s prop = .ok res) :
    ∀ r1 ∈ res.sm1s, ∀ r0 ∈ sm1s, r1.source = r0.source →
      r1.state = r0.state ∨
      ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh) := by
  have hSysAct : (∃ rat, prop.systemicAction = .requestOwnerAcceptedRisk rat) ∨ prop.systemicAction = .keepStanding := by
    unfold isImmediateOwnerOnlyShape at hImm
    cases hia : prop.instanceAction with
    | fixedBeforeLanding => rw [hia] at hImm; simp at hImm
    | requestScopedShippedException _ =>
      cases hsa : prop.systemicAction with
      | requestOwnerAcceptedRisk rat => exact .inl ⟨rat, rfl⟩
      | keepStanding => exact .inr rfl
      | proposeEliminatedUpstream _ _ | proposeDeferredWithinBounds _ => rw [hia, hsa] at hImm; simp at hImm
  unfold evaluateSingleProposal at heval
  cases hfd : defs.find? (fun x => x.defectId == prop.defectId) with
  | none => rw [hfd] at heval; cases heval
  | some d =>
    rw [hfd] at heval; dsimp only at heval
    split at heval
    · cases heval
    · cases hfm : findSM1? sm1s d.source with
      | none => rw [hfm] at heval; cases heval
      | some sm =>
        rw [hfm] at heval; dsimp only at heval
        have hsmIn : sm ∈ sm1s := List.mem_of_find?_eq_some hfm
        split at heval
        · cases heval
        · cases hSys : evalSystemicProposal runs ledger br sweptHead d sm _ _ sm1s expSm1s prop _ _ with
          | error _ => rw [hSys] at heval; cases heval
          | ok sysRes =>
            rw [hSys] at heval; injection heval with heq; subst heq; dsimp only at hNoPark ⊢
            have hSysPrNil : sysRes.parkReasons = [] := (List.append_eq_nil_iff.mp hNoPark).2
            unfold evalSystemicProposal at hSys
            split at hSys
            · injection hSys with e; subst e
              intro r1 hr1 r0 hr0 hsr
              exact .inl (by have := mem_eq_of_map_nodup hNd hr1 hr0 hsr; rw [this])
            · rcases hSysAct with ⟨rat, hsa⟩ | hsa
              · rw [hsa] at hSys; dsimp only at hSys
                split at hSys
                · split at hSys
                  · cases hSys
                  · split at hSys
                    · cases hSys
                    · cases hApp : sm1ApplyOwnerAcceptedRisk sm prop.certifierRecord rat with
                      | error _ => rw [hApp] at hSys; cases hSys
                      | ok out =>
                        rcases out with ⟨sm', sc⟩; rw [hApp] at hSys; injection hSys with e; subst e
                        unfold sm1ApplyOwnerAcceptedRisk at hApp
                        split at hApp
                        · cases hApp
                        · intro r1 hr1 r0 hr0 hsr
                          cases hst : sm.state with
                          | eliminatedUpstream _ _ _ => rw [hst] at hApp; cases hApp
                          | ownerAcceptedRisk a0 rat0 =>
                            rw [hst] at hApp; injection hApp with hp; injection hp with h1 _; subst h1
                            rcases mem_upsertSM1_iff _ hr1 with rfl | ⟨hOld, _⟩
                            · exact .inl (by have := mem_eq_of_map_nodup hNd hsmIn hr0 hsr; rw [this])
                            · exact .inl (by have := mem_eq_of_map_nodup hNd hOld hr0 hsr; rw [this])
                          | defectDetected | eliminationFalsified _ _ | deferredActive _ _ _
                          | deferredExpired _ _ | reopenedByOwner _ _ _ =>
                            rw [hst] at hApp; injection hApp with hp; injection hp with h1 _; subst h1
                            rcases mem_upsertSM1_iff _ hr1 with rfl | ⟨hOld, _⟩
                            · have hEq := mem_eq_of_map_nodup hNd hsmIn hr0 hsr; subst hEq
                              exact .inr ⟨⟨prop.certifierRecord, rat, rfl⟩, fun f c sh hc => by rw [hst] at hc; cases hc⟩
                            · exact .inl (by have := mem_eq_of_map_nodup hNd hOld hr0 hsr; rw [this])
                · injection hSys with e; subst e
                  intro r1 hr1 r0 hr0 hsr
                  exact .inl (by have := mem_eq_of_map_nodup hNd hr1 hr0 hsr; rw [this])
              · rw [hsa] at hSys; injection hSys with e; subst e; unfold evalKeepStandingSystemic at hSysPrNil ⊢
                have hSame : ∀ r1 ∈ sm1s, ∀ r0 ∈ sm1s, r1.source = r0.source →
                    r1.state = r0.state ∨
                    ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh) :=
                  fun r1 hr1 r0 hr0 hsr => .inl (by have := mem_eq_of_map_nodup hNd hr1 hr0 hsr; rw [this])
                cases hst : sm.state with
                | ownerAcceptedRisk _ _ =>
                  dsimp only at hSysPrNil ⊢
                  split <;> exact hSame
                | eliminatedUpstream _ cert _ =>
                  rw [hst] at hSysPrNil; dsimp only at hSysPrNil ⊢
                  cases hvc : validatePersistedAuthorityRecord ledger.ownership cert false
                      (activeAuthorsForSourceAcrossRuns runs ledger br defs d.source) true with
                  | error _ =>
                    rw [hvc] at hSysPrNil; dsimp only at hSysPrNil; split at hSysPrNil <;> cases hSysPrNil
                  | ok u =>
                    cases u; rw [hvc] at hSysPrNil; dsimp only at hSysPrNil ⊢
                    by_cases hc1 : (!d.repairIntroduced && !sm.isChronicChurnActive && sm1CoversOccurrence sm d.attributedChanges) = true
                    · simp only [hc1, ↓reduceIte]; exact hSame
                    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hSysPrNil
                      split at hSysPrNil
                      · dsimp only at hSysPrNil; split at hSysPrNil <;> cases hSysPrNil
                      · cases hSysPrNil
                | deferredActive _ cert o =>
                  rw [hst] at hSysPrNil; dsimp only at hSysPrNil ⊢
                  by_cases hc1 : (!d.repairIntroduced && occurrenceCoveredBy o d.attributedChanges && !sm.hasRecurred && !sm.isChronicChurnActive) = true
                  · simp only [hc1, ↓reduceIte] at hSysPrNil ⊢
                    cases validatePersistedAuthorityRecord ledger.ownership cert false
                        (activeAuthorsForSourceAcrossRuns runs ledger br defs d.source ++ activeAuthorsForOccurrence ledger br d.attributedChanges).eraseDups false <;> exact hSame
                  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hSysPrNil; cases hSysPrNil
                | defectDetected | eliminationFalsified _ _ | deferredExpired _ _ | reopenedByOwner _ _ _ =>
                  exact hSame

theorem applyImmediateOwnerProposals_preserves_noRisk
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState} {sweptHead : CommitSha}
    {imms : List PersistedClosureProposal} {ledCur led' : RepoLedger} {brCur br' : BranchRunState}
    (hInvS : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hLedCur : ledCur = { s.ledger with sm1 := ledCur.sm1 })
    (hBrCur : brCur = { br with defects := brCur.defects, passedWithOverride := hasActiveShippedException brCur.defects || br.ciOverrideRationale.isSome })
    (hInvP : CoreInv ownership (stateOfProposalAcc s br brCur.defects ledCur.sm1 sweptHead))
    (hDefShape : brCur.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)))
    (hSm1Srcs : ∀ r0 ∈ s.ledger.sm1, ∃ r ∈ ledCur.sm1, r.source = r0.source)
    (hSm1SameSeen : ∀ r ∈ ledCur.sm1, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount)
    (hStateOrRisk : ∀ r1 ∈ ledCur.sm1, ∀ r0 ∈ s.ledger.sm1, r1.source = r0.source →
      r1.state = r0.state ∨
      ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh))
    (hNoNewRisk : ∀ d1 ∈ brCur.defects, ∀ s0 a0 r0, d1.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) →
      (∃ sm ∈ ledCur.sm1, sm.source = d1.source ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
      ∃ d0 ∈ br.defects, d0.defectId = d1.defectId ∧ d0.source = d1.source ∧ d0.attributedChanges = d1.attributedChanges ∧
        d0.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0))
    (hImmShape : ∀ p ∈ imms, isImmediateOwnerOnlyShape p = true)
    (happ : applyImmediateOwnerProposals s.branchRuns ledCur brCur sweptHead imms = .ok (led', br')) :
    led' = { s.ledger with sm1 := led'.sm1 } ∧
    br' = { br with defects := br'.defects, passedWithOverride := hasActiveShippedException br'.defects || br.ciOverrideRationale.isSome } ∧
    CoreInv ownership (stateOfProposalAcc s br br'.defects led'.sm1 sweptHead) ∧
    sm1PastDeferMono ledCur.sm1 led'.sm1 ∧
    br'.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) ∧
    (∀ r0 ∈ s.ledger.sm1, ∃ r ∈ led'.sm1, r.source = r0.source) ∧
    (∀ r ∈ led'.sm1, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount) ∧
    (∀ r1 ∈ led'.sm1, ∀ r0 ∈ s.ledger.sm1, r1.source = r0.source →
      r1.state = r0.state ∨
      ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh)) ∧
    (∀ d1 ∈ br'.defects, ∀ s0 a0 r0, d1.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) →
      (∃ sm ∈ led'.sm1, sm.source = d1.source ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
      ∃ d0 ∈ br.defects, d0.defectId = d1.defectId ∧ d0.source = d1.source ∧ d0.attributedChanges = d1.attributedChanges ∧
        d0.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0)) := by
  induction imms generalizing ledCur brCur with
  | nil =>
    unfold applyImmediateOwnerProposals at happ
    injection happ with hp; injection hp with h1 h2; subst h1; subst h2
    exact ⟨hLedCur, hBrCur, hInvP, sm1PastDeferMono_refl _ hInvP.sm1SourcesNodup,
      hDefShape, hSm1Srcs, hSm1SameSeen, hStateOrRisk, hNoNewRisk⟩
  | cons imm rest ih =>
    unfold applyImmediateOwnerProposals at happ
    cases hev : evaluateSingleProposal (upsertBranchRun s.branchRuns brCur) ledCur brCur sweptHead brCur.defects ledCur.sm1 ledCur.sm1 imm with
    | error _ => rw [hev] at happ; cases happ
    | ok res =>
      rw [hev] at happ; dsimp only at happ
      split at happ
      · cases happ
      · rename_i hClean
        have hPrNil : res.parkReasons = [] := by
          cases hL : res.parkReasons with
          | nil => rfl
          | cons _ _ => rw [hL] at hClean; simp at hClean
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
            (by rw [hBrCur]) (by rw [hBrCur]) (by rw [hBrCur]; exact hnt)
            (by rw [hBrCur]) (by rw [hBrCur]) (by rw [hBrCur]) rfl
        rw [hEvEq] at hev
        have hBrPIn : brP ∈ sP.branchRuns := self_mem_upsertBranchRun s.branchRuns brP
        have hExpSrcP : ∀ src (r : SM1Record) a,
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
        obtain ⟨hInv1, hMono1, _, hShape1, hSeen1, _, hNoRisk1, _, _, _⟩ :=
          evaluateSingleProposal_preserves (s := sP) (sExp := sP) (br := brP) hInvP hBrPIn rfl
            (coreInv_stateOfProposalAcc_init hInvP hBrPIn rfl) rfl rfl rfl
            (defectsAuthorsForSource_sub_elim hInvP)
            hExpSrcP
            hInvP.sm1SourcesNodup (fun r hr => ⟨r, hr, rfl⟩) (fun r hr => ⟨r, hr, rfl, rfl, rfl⟩)
            (fun r hr => ⟨r, hr, rfl, rfl, rfl⟩)
            (fun r hr _ wm hwm => (hInvP.sm1Valid r hr).2.2.2 wm hwm)
            (fun d1 hd1 _ _ _ hsc => .inr ⟨d1, hd1, rfl, rfl, rfl, hsc⟩)
            hev
        obtain ⟨_, hSrcStep, hRiskStay⟩ := evaluateSingleProposal_sm1_nodup_and_risk hInvP.sm1SourcesNodup hev
        have hStepSOR := evaluateSingleProposal_immShape_stateOrRisk hInvP.sm1SourcesNodup
          (hImmShape imm List.mem_cons_self) hPrNil hev
        have hStateEq : stateOfProposalAcc sP brP res.defects res.sm1s sweptHead =
            stateOfProposalAcc s br res.defects res.sm1s sweptHead := by
          unfold stateOfProposalAcc sP; congr 1
          exact upsertBranchRun_idem s.branchRuns brP
            { br with
              phase := .sweeping .review [] sweptHead
              defects := res.defects
              stagedClosures := []
              passedWithOverride := hasActiveShippedException res.defects || br.ciOverrideRationale.isSome } rfl
        rw [hStateEq] at hInv1
        have hSrcs1 : ∀ r0 ∈ s.ledger.sm1, ∃ r ∈ res.sm1s, r.source = r0.source := by
          intro r0 hr0
          obtain ⟨rc, hrc, hsrc⟩ := hSm1Srcs r0 hr0
          obtain ⟨r1, hr1, hsr1⟩ := hSrcStep rc hrc
          exact ⟨r1, hr1, hsr1.trans hsrc⟩
        have hSeen1S : ∀ r ∈ res.sm1s, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount := by
          intro r hr
          obtain ⟨r1, hr1, hsr1, hso1, hric1⟩ := hSeen1 r hr
          obtain ⟨r0, hr0, hsr0, hso0, hric0⟩ := hSm1SameSeen r1 hr1
          exact ⟨r0, hr0, hsr1.trans hsr0, hso1.trans hso0, hric1.trans hric0⟩
        have hSOR1 : ∀ r1 ∈ res.sm1s, ∀ r0 ∈ s.ledger.sm1, r1.source = r0.source →
            r1.state = r0.state ∨
            ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh) := by
          intro r1 hr1 r0 hr0 hsr
          obtain ⟨rc, hrc, hsrc⟩ := hSm1Srcs r0 hr0
          rcases hStepSOR r1 hr1 rc hrc (hsr.trans hsrc.symm) with hEqC | ⟨hRisk1, hRcNe⟩
          · rcases hStateOrRisk rc hrc r0 hr0 hsrc with hEq0 | hRisk0
            · exact .inl (hEqC.trans hEq0)
            · exact .inr ⟨by rw [hEqC]; exact hRisk0.1, hRisk0.2⟩
          · rcases hStateOrRisk rc hrc r0 hr0 hsrc with hEq0 | ⟨_, hr0Ne⟩
            · exact .inr ⟨hRisk1, fun f c sh hc => hRcNe f c sh (hEq0.trans hc)⟩
            · exact .inr ⟨hRisk1, hr0Ne⟩
        have hNoRisk1S : ∀ d1 ∈ res.defects, ∀ s0 a0 r0, d1.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) →
            (∃ sm ∈ res.sm1s, sm.source = d1.source ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
            ∃ d0 ∈ br.defects, d0.defectId = d1.defectId ∧ d0.source = d1.source ∧ d0.attributedChanges = d1.attributedChanges ∧
              d0.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) := by
          intro d1 hd1 s0 a0 r0 hsc1
          rcases hNoRisk1 d1 hd1 s0 a0 r0 hsc1 with hInSm | ⟨dc, hdc, hdid, hsrc, hattr, hscC⟩
          · exact .inl hInSm
          · rcases hNoNewRisk dc hdc s0 a0 r0 hscC with ⟨sm0, hsm0, hsm0Src, a1, r1, hsm0St⟩ | ⟨d0, hd0, h01, h02, h03, h04⟩
            · exact .inl ⟨sm0, hRiskStay sm0 hsm0 ⟨a1, r1, hsm0St⟩, hsm0Src.trans hsrc, a1, r1, hsm0St⟩
            · exact .inr ⟨d0, hd0, h01.trans hdid, h02.trans hsrc, h03.trans hattr, h04⟩
        have hLed1 : { ledCur with sm1 := res.sm1s } = { s.ledger with sm1 := res.sm1s } := by rw [hLedCur]
        have hBr1 : { brCur with defects := res.defects, passedWithOverride := hasActiveShippedException res.defects || brCur.ciOverrideRationale.isSome } =
            { br with defects := res.defects, passedWithOverride := hasActiveShippedException res.defects || br.ciOverrideRationale.isSome } := by
          rw [hBrCur]
        obtain ⟨hL', hB', hI', hM', hSh', hSr', hSn', hSOR', hNR'⟩ :=
          ih hLed1 hBr1 hInv1 (hShape1.trans hDefShape) hSrcs1 hSeen1S hSOR1 hNoRisk1S
            (fun p hp => hImmShape p (List.mem_cons_of_mem _ hp)) happ
        exact ⟨hL', hB', hI', sm1PastDeferMono_trans hMono1 hM', hSh', hSr', hSn', hSOR', hNR'⟩

theorem enterSweepStep_after_immOwner_preserves
    {ownership : RepoOwnership} {s : KernelState} {br curBr br' : BranchRunState}
    {curLed led' : RepoLedger} {nextSeq nowMs : Nat} {nextRecheck : List CheckStep}
    {sweptHead : CommitSha} {nextStaged : List PersistedClosureProposal} {cmds : List EffectCommand}
    (hInvS : CoreInv ownership s) (hbr : br ∈ s.branchRuns) (hnt : br.phase.isTerminal = false)
    (hNextSeq : s.seqNo < nextSeq)
    (hLedCur : curLed = { s.ledger with sm1 := curLed.sm1 })
    (hBrCur : curBr = { br with defects := curBr.defects, passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome })
    (hInvP : CoreInv ownership (stateOfProposalAcc s br curBr.defects curLed.sm1 sweptHead))
    (hDefShape : curBr.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
      br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)))
    (hSm1Srcs : ∀ r0 ∈ s.ledger.sm1, ∃ r ∈ curLed.sm1, r.source = r0.source)
    (hSm1SameSeen : ∀ r ∈ curLed.sm1, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount)
    (hStateOrRisk : ∀ r1 ∈ curLed.sm1, ∀ r0 ∈ s.ledger.sm1, r1.source = r0.source →
      r1.state = r0.state ∨
      ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh))
    (hNoNewRisk : ∀ d1 ∈ curBr.defects, ∀ s0 a0 r0, d1.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) →
      (∃ sm ∈ curLed.sm1, sm.source = d1.source ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
      ∃ d0 ∈ br.defects, d0.defectId = d1.defectId ∧ d0.source = d1.source ∧ d0.attributedChanges = d1.attributedChanges ∧
        d0.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0))
    (hNdStg : (nextStaged.map (·.defectId)).Nodup)
    (hStgValid : ∀ p ∈ nextStaged,
      ∃ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
        validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
          (stagedProposalAuthors s br d p) (stagedProposalForElim p)
          "stagedClosures.certifierRecord" = .ok ())
    (hRwf : nextRecheck.contains .verify = true → nextRecheck.contains .lint = true)
    (hEnt : enterSweepStep s.branchRuns curLed nextSeq { curBr with stagedClosures := nextStaged } nextRecheck sweptHead nowMs = .ok (led', br', cmds)) :
    CoreInv ownership { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } ∧
    sm1PastDeferMono curLed.sm1 led'.sm1 ∧
    cmdsAgentSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPublishSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds ∧
    cmdsPushSafe { s with seqNo := nextSeq, ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } cmds := by
  let brWithStaged : BranchRunState := { curBr with stagedClosures := nextStaged }
  have hElimEq : ∀ src a,
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot (stateOfProposalAcc s br curBr.defects curLed.sm1 sweptHead))
        { s.ledger with sm1 := curLed.sm1 } src →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := fun src a ha =>
    elimAuthors_stateOfProposalAcc_eq_orig hInvS hbr hnt hInvP.sm1SourcesNodup hDefShape hSm1SameSeen src a ha
  have hFindShape : ∀ (xs ys : List ChangeDefect) (did : DefectId) (d0 : ChangeDefect),
      xs.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
        ys.map (fun d => (d.defectId, d.source, d.attributedChanges)) →
      ys.find? (fun x => x.defectId == did) = some d0 →
      ∃ d1, xs.find? (fun x => x.defectId == did) = some d1 ∧ d1.source = d0.source ∧ d1.attributedChanges = d0.attributedChanges := by
    intro xs
    induction xs with
    | nil => intro ys _ _ h hfd; cases ys with | nil => cases hfd | cons _ _ => cases h
    | cons x xt ih =>
      intro ys did d0 h hfd
      cases ys with
      | nil => cases h
      | cons y yt =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        simp only [List.find?_cons] at hfd ⊢
        rw [h.1.1]
        cases hc : (y.defectId == did) with
        | true => rw [hc] at hfd; injection hfd with heq; subst heq; exact ⟨x, rfl, h.1.2.1, h.1.2.2⟩
        | false => rw [hc] at hfd; exact ih yt did d0 h.2 hfd
  have hStgInP : ∀ p ∈ nextStaged,
      ∃ d, curBr.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
        validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
          (stagedProposalAuthors (stateOfProposalAcc s br curBr.defects curLed.sm1 sweptHead)
            { br with
              phase := .sweeping .review [] sweptHead
              defects := curBr.defects
              stagedClosures := nextStaged
              passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome } d p)
          (stagedProposalForElim p)
          "stagedClosures.certifierRecord" = .ok () := by
    intro p hp
    obtain ⟨d0, hfd0, ha0⟩ := hStgValid p hp
    obtain ⟨d1, hfd1, hsr1, hat1⟩ := hFindShape curBr.defects br.defects p.defectId d0 hDefShape hfd0
    refine ⟨d1, hfd1, ?_⟩
    apply vsa_sub _ ha0
    exact stagedProposalAuthors_sub (s1 := s)
      (s2 := stateOfProposalAcc s br curBr.defects curLed.sm1 sweptHead)
      (br1 := br)
      (br2 := { br with
        phase := .sweeping .review [] sweptHead
        defects := curBr.defects
        stagedClosures := nextStaged
        passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome })
      (d1 := d0) (d2 := d1) (p := p)
      (fun x hx => by rw [hsr1] at hx; exact hElimEq d0.source x hx)
      (fun x hx => by rw [hat1] at hx; exact hx)
  have hBrWithEq : ∀ ph' (ra sa : Nat) (st la : Nat),
      ({ brWithStaged with
         phase := ph'
         reconcileAttempts := ra
         stepResumeAttempts := sa
         stepStartedAtMs := st
         lastActivityAtMs := la } : BranchRunState) =
      { ({ br with
           phase := ph'
           defects := curBr.defects
           stagedClosures := nextStaged
           passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome } : BranchRunState) with
        reconcileAttempts := ra
        stepResumeAttempts := sa
        stepStartedAtMs := st
        lastActivityAtMs := la } := by
    intro ph' ra sa st la; dsimp only [brWithStaged]; rw [hBrCur]
  unfold enterSweepStep at hEnt; dsimp only at hEnt
  cases hNext : nextSweepStep? (normalizeCheckSteps nextRecheck) with
  | some nextSt =>
    rw [hNext] at hEnt
    cases hSt : nextSt with
    | rebase =>
      rw [hSt] at hEnt; dsimp only at hEnt
      cases hpol : brWithStaged.policy with
      | none => rw [hpol] at hEnt; cases hEnt
      | some pol =>
        rw [hpol] at hEnt; injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        let pend := mkPendingEffectAtSeq curLed.repo brWithStaged.runId nextSeq .sweepRebase
          (.runTrustedCommand brWithStaged.runId .rebase (match pol.rebaseStrategy with | .rebase => "git rebase" | .merge => "git merge"))
        let brPh : BranchRunState :=
          { br with
            phase := .awaitingEffect pend (.afterRebase sweptHead (normalizeCheckSteps nextRecheck))
            defects := curBr.defects
            stagedClosures := nextStaged
            passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome }
        have hCorePh : CoreInv ownership { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } := by
          have hLedEq : { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } =
              { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := curLed.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
            rw [hLedCur]
          rw [hLedEq]
          exact coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
            (coreInv_of_seq_ts hInvP (Nat.le_of_lt hNextSeq)) hbr rfl
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              exact ⟨by dsimp only [pend, mkPendingEffectAtSeq]; rw [hLedCur]; rfl,
                     by dsimp only [pend, mkPendingEffectAtSeq, brWithStaged]; rw [hBrCur]; rfl,
                     fun _ _ _ _ _ _ _ h => by cases h⟩)
            (fun _ => ⟨rfl, hNdStg, hStgInP⟩) (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun p tgt hph => by
              injection hph with hp' _; subst hp'
              exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf nextRecheck hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInvS.settledSeqLe br hbr) hNextSeq, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
              simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, brWithStaged,
                show curLed.repo = s.ledger.repo by rw [hLedCur], show curBr.runId = br.runId by rw [hBrCur]])
        let sPh : KernelState := { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh }
        have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
        have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
        let brOut : BranchRunState :=
          { brWithStaged with
            phase := .awaitingEffect pend (.afterRebase sweptHead (normalizeCheckSteps nextRecheck))
            reconcileAttempts := 0
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hBrOutEq : brOut = { brPh with reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } :=
          hBrWithEq _ _ _ _ _
        have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
          coreInv_of_meta_update hCorePh hBrPhIn (br' := brOut)
            (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq])
            (fun _ => rfl) (by rw [hBrOutEq]; exact hPhVal.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.2) (by rw [hBrOutEq]; exact hCorePh.pendingAgentSafe brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.prePushSafe brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.recheckWF brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.settledSeqLe brPh hBrPhIn)
            (fun p tgt hph => by
              rw [hBrOutEq] at hph
              have pm := hCorePh.pendingMetaValid brPh hBrPhIn p tgt hph
              unfold pendingMetaFor at pm ⊢
              rw [hBrOutEq]; exact pm)
            (by rw [hBrOutEq]; exact hCorePh.custodyValid brPh hBrPhIn)
        dsimp only [sPh] at hCoreFin
        rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrOutEq])] at hCoreFin
        have hPolBack :
            { curBr with
              policy := some pol
              stagedClosures := nextStaged
              phase := .awaitingEffect pend (.afterRebase sweptHead (normalizeCheckSteps nextRecheck))
              reconcileAttempts := 0
              stepResumeAttempts := 0
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs } = brOut := by
          dsimp only [brOut, brWithStaged] at hpol ⊢
          cases hC : curBr; rw [hC] at hpol; dsimp only at hpol ⊢; rw [hpol]
        have hClose : ∀ (rs : RebaseStrategy), pol.rebaseStrategy = rs →
            CoreInv ownership { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns { curBr with policy := some pol, stagedClosures := nextStaged, phase := .awaitingEffect (mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .sweepRebase (.runTrustedCommand curBr.runId .rebase (match rs with | .rebase => "git rebase" | .merge => "git merge"))) (.afterRebase sweptHead (normalizeCheckSteps nextRecheck)), reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } } ∧
            sm1PastDeferMono curLed.sm1 curLed.sm1 ∧
            cmdsAgentSafe { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns { curBr with policy := some pol, stagedClosures := nextStaged, phase := .awaitingEffect (mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .sweepRebase (.runTrustedCommand curBr.runId .rebase (match rs with | .rebase => "git rebase" | .merge => "git merge"))) (.afterRebase sweptHead (normalizeCheckSteps nextRecheck)), reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } } [(mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .sweepRebase (.runTrustedCommand curBr.runId .rebase (match rs with | .rebase => "git rebase" | .merge => "git merge"))).command] ∧
            cmdsPublishSafe { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns { curBr with policy := some pol, stagedClosures := nextStaged, phase := .awaitingEffect (mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .sweepRebase (.runTrustedCommand curBr.runId .rebase (match rs with | .rebase => "git rebase" | .merge => "git merge"))) (.afterRebase sweptHead (normalizeCheckSteps nextRecheck)), reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } } [(mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .sweepRebase (.runTrustedCommand curBr.runId .rebase (match rs with | .rebase => "git rebase" | .merge => "git merge"))).command] ∧
            cmdsPushSafe { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns { curBr with policy := some pol, stagedClosures := nextStaged, phase := .awaitingEffect (mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .sweepRebase (.runTrustedCommand curBr.runId .rebase (match rs with | .rebase => "git rebase" | .merge => "git merge"))) (.afterRebase sweptHead (normalizeCheckSteps nextRecheck)), reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } } [(mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .sweepRebase (.runTrustedCommand curBr.runId .rebase (match rs with | .rebase => "git rebase" | .merge => "git merge"))).command] := by
          intro rs hrs
          dsimp only [brOut, pend, brWithStaged] at hPolBack hCoreFin
          cases rs <;> rw [hrs] at hPolBack hCoreFin <;> dsimp only at hPolBack hCoreFin ⊢ <;> rw [hPolBack] <;>
            exact ⟨hCoreFin, sm1PastDeferMono_refl _ hInvP.sm1SourcesNodup,
              cmds_singleton_nonAgent_nonPublish_safe _ _ (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)⟩
        cases hRS : pol.rebaseStrategy <;> exact hClose _ hRS
    | review | document | verify | lint =>
      rw [hSt] at hEnt; dsimp only at hEnt
      cases hCmd : checkStepCommands brWithStaged nextSt sweptHead with
      | error _ => rw [hSt] at hCmd; rw [hCmd] at hEnt; cases hEnt
      | ok cmds0 =>
        rw [hSt] at hCmd hNext; rw [hCmd] at hEnt
        injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        obtain ⟨hAg0, hPub0, hPush0⟩ := checkStepCommands_safe brWithStaged _ sweptHead cmds0 hCmd
        let brPh : BranchRunState :=
          { br with
            phase := .sweeping nextSt (normalizeCheckSteps nextRecheck) sweptHead
            defects := curBr.defects
            stagedClosures := nextStaged
            passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome }
        have hCorePh : CoreInv ownership { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } := by
          have hLedEq : { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } =
              { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := curLed.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
            rw [hLedCur]
          rw [hLedEq]
          exact coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
            (coreInv_of_seq_ts hInvP (Nat.le_of_lt hNextSeq)) hbr rfl
            (fun _ _ h => by cases h)
            (fun _ => ⟨rfl, hNdStg, hStgInP⟩) (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf nextRecheck hRwf,
             (fun rem h hEq => by rw [hSt] at hEq; cases hEq <;> exact nextSweepStep?_lint_no_verify nextRecheck hNext),
             (fun rem h hEq => by rw [hSt] at hEq; cases hEq <;> exact nextSweepStep?_verify_has_verify nextRecheck hNext)⟩
            (fun _ _ h => by cases h)
        let sPh : KernelState := { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh }
        have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
        have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
        let brOut : BranchRunState :=
          { brWithStaged with
            phase := .sweeping nextSt (normalizeCheckSteps nextRecheck) sweptHead
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hBrOutEq : brOut = { brPh with stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
          dsimp only [brOut, brPh, brWithStaged]; rw [hBrCur]
        have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
          coreInv_of_meta_update hCorePh hBrPhIn (br' := brOut)
            (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq])
            (fun _ => rfl) (by rw [hBrOutEq]; exact hPhVal.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.2) (by rw [hBrOutEq]; exact hCorePh.pendingAgentSafe brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.prePushSafe brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.recheckWF brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.settledSeqLe brPh hBrPhIn)
            (fun _ _ h => by rw [hBrOutEq] at h; cases h)
            (by rw [hBrOutEq]; exact hCorePh.custodyValid brPh hBrPhIn)
        dsimp only [sPh] at hCoreFin
        rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrOutEq])] at hCoreFin
        rw [← hSt]
        refine ⟨hCoreFin, sm1PastDeferMono_refl _ hInvP.sm1SourcesNodup, ?_, ?_, ?_⟩
        · intro spec hm
          obtain ⟨hr, hnf⟩ := hAg0 spec hm
          exact ⟨brOut, self_mem_upsertBranchRun _ _, hr, fun st fx htk => absurd htk (hnf st fx)⟩
        · intro rid hm; rw [hPub0 rid] at hm; cases hm
        · intro rid w hm; exact absurd hm (hPush0 rid w)
  | none =>
    rw [hNext] at hEnt; dsimp only at hEnt
    let sP := stateOfProposalAcc s br curBr.defects curLed.sm1 sweptHead
    have hComSpec : ∀ out, commitStagedClosures s.branchRuns curLed brWithStaged sweptHead = .ok out →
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
          sm1PastDeferMono curLed.sm1 ledC.sm1 ∧
          (stagedPrs = [] → collectUnresolvedParkingReasons ledC.sm1 brC.defects = [] ∨ nextStaged = []) := by
      intro out hCom
      unfold commitStagedClosures at hCom
      cases hEmp : brWithStaged.stagedClosures.isEmpty with
      | true =>
        simp only [hEmp, ↓reduceIte] at hCom; injection hCom with heq; subst heq
        have hNil : nextStaged = [] := List.isEmpty_iff.mp hEmp
        refine ⟨hLedCur, ?_, hInvP, sm1PastDeferMono_refl _ hInvP.sm1SourcesNodup, fun _ => .inr hNil⟩
        dsimp only [brWithStaged]; rw [hBrCur, hNil]
      | false =>
        simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hCom
        have hOrdNd : ((orderProposalsForEval nextStaged).map (·.defectId)).Nodup := orderProposalsForEval_nodup hNdStg
        have hCong : foldStagedProposals s.branchRuns curLed brWithStaged sweptHead true []
              (initStagedFoldAcc curLed brWithStaged) (orderProposalsForEval brWithStaged.stagedClosures) =
            foldStagedProposals s.branchRuns s.ledger br sweptHead true []
              (initStagedFoldAcc curLed brWithStaged) (orderProposalsForEval nextStaged) := by
          exact foldStagedProposals_led_br_congr
            (by rw [hLedCur]) (by rw [hLedCur]) (by rw [hLedCur]) (by rw [hLedCur])
            hInvP.sm1SourcesNodup hInvS.sm1SourcesNodup hInvP.sm1SourcesNodup hInvP.sm1SourcesNodup hSm1Srcs
            (fun r hr => let ⟨r0, hr0, h1, h2, _⟩ := hSm1SameSeen r hr; ⟨r0, hr0, h1, h2⟩)
            hStateOrRisk (fun _ hr _ => hr)
            (by dsimp only [brWithStaged]; rw [hBrCur])
            (by dsimp only [brWithStaged]; rw [hBrCur])
            (by dsimp only [brWithStaged]; rw [hBrCur])
            (by dsimp only [brWithStaged]; rw [hBrCur])
        rw [hCong] at hCom
        cases hFold : foldStagedProposals s.branchRuns s.ledger br sweptHead true []
            (initStagedFoldAcc curLed brWithStaged) (orderProposalsForEval nextStaged) with
        | error _ => rw [hFold] at hCom; cases hCom
        | ok acc =>
          rw [hFold] at hCom; dsimp only at hCom
          have hExpSrcP : ∀ src (r : SM1Record) a,
              r.source = src →
              (∃ r0 ∈ s.ledger.sm1, r0.source = src ∧ r.seenOccurrences = r0.seenOccurrences) →
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sP) sP.ledger src (some r) →
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
            intro src r a _ ⟨r0, hr0, hsr0, hso0⟩ ha
            apply hElimEq src a
            unfold eliminationAuthorsForSourceInSnapshot at ha ⊢
            rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with hAct | hSeen
            · exact .inl hAct
            · right
              obtain ⟨rc, hrc, hsrc⟩ := hSm1Srcs r0 hr0
              obtain ⟨r0', hr0', hsr0', hso', _⟩ := hSm1SameSeen rc hrc
              have hEq0 := mem_eq_of_map_nodup hInvS.sm1SourcesNodup hr0' hr0 (hsr0'.symm.trans hsrc); subst hEq0
              have hfc : curLed.sm1.find? (fun x => x.source == src) = some rc := by
                rw [← hsr0, ← hsrc]; exact find?_eq_some_of_mem_nodup hInvP.sm1SourcesNodup hrc
              change a ∈ match curLed.sm1.find? (fun x => x.source == src) with | some r => _ | none => []
              rw [hfc]; dsimp only; rw [hso', ← hso0]; exact hSeen
          obtain ⟨hInvA, hMonoA, hExpA, _, _, _, hUnvA, _, _, _, _⟩ :=
            foldStagedProposals_preserves (s := s) (sExp := sP) (br := br)
              hInvS hbr hnt hInvP hDefShape rfl rfl
              (fun src pred a ha => hElimEq src a (defectsAuthorsForSource_sub_elim hInvP src pred a ha))
              hExpSrcP
              hInvP.sm1SourcesNodup hSm1Srcs hSm1SameSeen hSm1SameSeen
              (fun r hr _ wm hwm => (hInvP.sm1Valid r hr).2.2.2 wm hwm)
              hNoNewRisk (fun _ _ _ _ _ h => by cases h) hOrdNd (fun _ h => by cases h) (fun _ h => by cases h) hFold
          have hExpCore : CoreInv ownership (stateOfProposalAcc s br curBr.defects acc.expSm1s sweptHead) :=
            coreInv_of_sm1ExpStepS hInvP hExpA
          have hExpMono : sm1PastDeferMono curLed.sm1 acc.expSm1s :=
            sm1PastDeferMono_of_expStepS hInvP.sm1SourcesNodup hExpA
          by_cases hPr : (!acc.parkReasons.isEmpty) = true
          · simp only [hPr, ↓reduceIte] at hCom; injection hCom with heq; subst heq
            refine ⟨by rw [hLedCur], by dsimp only [brWithStaged]; rw [hBrCur], hExpCore, hExpMono, fun hNil => ?_⟩
            exfalso
            cases hL : acc.parkReasons with
            | nil => rw [hL] at hPr; cases hPr
            | cons x _ =>
              have hx : x ∈ ((acc.repairDefectIds.map ParkingReason.missingTwoPartClosure) ++ acc.parkReasons).eraseDups :=
                (mem_eraseDups_iff _ _).mpr (List.mem_append_right _ (by rw [hL]; exact List.mem_cons_self))
              rw [hNil] at hx; cases hx
          · simp only [hPr, Bool.false_eq_true, ↓reduceIte] at hCom
            cases hRep : NonEmptyList.ofList? (acc.repairDefectIds.map ParkingReason.missingTwoPartClosure).eraseDups with
            | some _ => rw [hRep] at hCom; injection hCom with heq; subst heq; trivial
            | none =>
              rw [hRep] at hCom
              cases hUnv : acc.firstUnverified? with
              | some claim =>
                rcases claim with ⟨src, forms, ls, cert, ca⟩
                rw [hUnv] at hCom; injection hCom with heq; subst heq
                exact hUnvA src forms ls cert ca hUnv
              | none =>
                rw [hUnv] at hCom; dsimp only at hCom
                by_cases hPost : (!(collectUnresolvedParkingReasons acc.sm1s acc.defs).isEmpty) = true
                · simp only [hPost, ↓reduceIte] at hCom; injection hCom with heq; subst heq
                  refine ⟨by rw [hLedCur], by dsimp only [brWithStaged]; rw [hBrCur], hExpCore, hExpMono, fun hNil => ?_⟩
                  rw [hNil] at hPost; cases hPost
                · simp only [hPost, Bool.false_eq_true, ↓reduceIte] at hCom; injection hCom with heq; subst heq
                  have hColNil : collectUnresolvedParkingReasons acc.sm1s acc.defs = [] := by
                    cases hL : collectUnresolvedParkingReasons acc.sm1s acc.defs with
                    | nil => rfl
                    | cons _ _ => rw [hL] at hPost; exact absurd rfl hPost
                  refine ⟨by rw [hLedCur], by dsimp only [brWithStaged]; rw [hBrCur], hInvA,
                    hMonoA, fun _ => .inl hColNil⟩
    cases hCom : commitStagedClosures s.branchRuns curLed brWithStaged sweptHead with
    | error _ => rw [hCom] at hEnt; cases hEnt
    | ok out =>
      rw [hCom] at hEnt
      have hCS := hComSpec out hCom
      cases out with
      | needsRepair rs =>
        injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        let brPh : BranchRunState :=
          { br with
            phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead CheckStep.allCore)
            defects := curBr.defects
            stagedClosures := nextStaged
            passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome }
        have hCorePh : CoreInv ownership { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } := by
          have hLedEq : { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } =
              { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := curLed.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
            rw [hLedCur]
          rw [hLedEq]
          exact coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
            (coreInv_of_seq_ts hInvP (Nat.le_of_lt hNextSeq)) hbr rfl
            (fun _ _ h => by cases h) (fun _ => ⟨rfl, hNdStg, hStgInP⟩) (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun _ _ h => by cases h)
        let sPh : KernelState := { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh }
        have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
        have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
        let brOut : BranchRunState :=
          { brWithStaged with
            phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead CheckStep.allCore)
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hBrOutEq : brOut = { brPh with stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
          dsimp only [brOut, brPh, brWithStaged]; rw [hBrCur]
        have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
          coreInv_of_meta_update hCorePh hBrPhIn (br' := brOut)
            (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq])
            (fun _ => rfl) (by rw [hBrOutEq]; exact hPhVal.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.2) (by rw [hBrOutEq]; exact hCorePh.pendingAgentSafe brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.prePushSafe brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.recheckWF brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.settledSeqLe brPh hBrPhIn)
            (fun _ _ h => by rw [hBrOutEq] at h; cases h)
            (by rw [hBrOutEq]; exact hCorePh.custodyValid brPh hBrPhIn)
        dsimp only [sPh] at hCoreFin
        rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrOutEq])] at hCoreFin
        exact ⟨hCoreFin, sm1PastDeferMono_refl _ hInvP.sm1SourcesNodup, cmds_nil_safe _⟩
      | needsVerifyUpstream src forms landedSha certRec churnAck =>
        injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
        subst h1; subst h3; subst h4
        obtain ⟨hSrcRepo, hSrcSm1, hCertOk⟩ := hCS
        have hSrcCurSm1 : curLed.sm1.any (fun r => r.source == src) = true := by
          obtain ⟨r0, hr0, hrb⟩ := List.any_eq_true.mp hSrcSm1
          obtain ⟨rc, hrc, hsrc⟩ := hSm1Srcs r0 hr0
          exact List.any_eq_true.mpr ⟨rc, hrc, beq_iff_eq.mpr (hsrc.trans (beq_iff_eq.mp hrb))⟩
        let pend := mkPendingEffectAtSeq curLed.repo brWithStaged.runId nextSeq .verifyUpstreamCommit
          (.verifyUpstreamCommit brWithStaged.runId curLed.repo src landedSha sweptHead)
        let brPh : BranchRunState :=
          { br with
            phase := .awaitingEffect pend (.afterVerifyUpstreamCommit src forms landedSha certRec churnAck sweptHead [])
            defects := curBr.defects
            stagedClosures := nextStaged
            passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome }
        have hCorePh : CoreInv ownership { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } := by
          have hLedEq : { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } =
              { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := curLed.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
            rw [hLedCur]
          rw [hLedEq]
          exact coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
            (coreInv_of_seq_ts hInvP (Nat.le_of_lt hNextSeq)) hbr rfl
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              refine ⟨by dsimp only [pend, mkPendingEffectAtSeq]; rw [hLedCur]; rfl,
                      by dsimp only [pend, mkPendingEffectAtSeq, brWithStaged]; rw [hBrCur]; rfl,
                      fun src' _ _ cert' ca' _ _ ht => ?_⟩
              injection ht with e1 _ _ e4 e5 _ _; subst e1; subst e4; subst e5
              exact vsa_of_sub hCertOk (hElimEq src))
            (fun _ => ⟨rfl, hNdStg, hStgInP⟩) (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun p tgt hph => by
              injection hph with hp' _; subst hp'
              exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun p tgt hph => by
              injection hph with hp' ht'; subst hp'; subst ht'
              refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInvS.settledSeqLe br hbr) hNextSeq, ?_, rfl, ?_⟩
              · simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, stateOfProposalAcc, brWithStaged,
                  show curLed.repo = s.ledger.repo by rw [hLedCur], show curBr.runId = br.runId by rw [hBrCur], hSrcRepo]
              · intro src' _ _ _ _ _ _ ht; injection ht with e1 _ _ _ _ _ _; subst e1
                exact ⟨hSrcRepo, hSrcCurSm1⟩)
        let sPh : KernelState := { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh }
        have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
        have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
        let brOut : BranchRunState :=
          { brWithStaged with
            phase := .awaitingEffect pend (.afterVerifyUpstreamCommit src forms landedSha certRec churnAck sweptHead [])
            reconcileAttempts := 0
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        have hBrOutEq : brOut = { brPh with reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } :=
          hBrWithEq _ _ _ _ _
        have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
          coreInv_of_meta_update hCorePh hBrPhIn (br' := brOut)
            (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq])
            (fun _ => rfl) (by rw [hBrOutEq]; exact hPhVal.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.1)
            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.2) (by rw [hBrOutEq]; exact hCorePh.pendingAgentSafe brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.prePushSafe brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.recheckWF brPh hBrPhIn)
            (by rw [hBrOutEq]; exact hCorePh.settledSeqLe brPh hBrPhIn)
            (fun p tgt hph => by
              rw [hBrOutEq] at hph
              have pm := hCorePh.pendingMetaValid brPh hBrPhIn p tgt hph
              unfold pendingMetaFor at pm ⊢
              rw [hBrOutEq]; exact pm)
            (by rw [hBrOutEq]; exact hCorePh.custodyValid brPh hBrPhIn)
        dsimp only [sPh] at hCoreFin
        rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrOutEq])] at hCoreFin
        refine ⟨hCoreFin, sm1PastDeferMono_refl _ hInvP.sm1SourcesNodup, ?_⟩
        exact cmds_singleton_nonAgent_nonPublish_safe _ _ (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
      | committed ledC brC stagedPrs =>
        obtain ⟨hLedC, hBrC, hInvC, hMonoC, _⟩ := hCS
        dsimp only at hEnt
        cases hUnr : NonEmptyList.ofList? (stagedPrs ++ collectUnresolvedParkingReasons ledC.sm1 brC.defects).eraseDups with
        | some rs =>
          rw [hUnr] at hEnt; injection hEnt with hp; injection hp with h1 h2; injection h2 with h3 h4
          subst h1; subst h3; subst h4
          let brPh : BranchRunState :=
            { br with
              phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead [])
              defects := brC.defects
              stagedClosures := []
              passedWithOverride := hasActiveShippedException brC.defects || br.ciOverrideRationale.isSome }
          have hCorePh : CoreInv ownership { s with seqNo := nextSeq, ledger := ledC, branchRuns := upsertBranchRun s.branchRuns brPh } := by
            have hLedEq : { s with seqNo := nextSeq, ledger := ledC, branchRuns := upsertBranchRun s.branchRuns brPh } =
                { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := ledC.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
              rw [hLedC]
            rw [hLedEq]
            exact coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
              (coreInv_of_seq_ts hInvC (Nat.le_of_lt hNextSeq)) hbr rfl
              (fun _ _ h => by cases h) (fun h => absurd rfl h) (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (fun _ _ h => by cases h)
          let sPh : KernelState := { s with seqNo := nextSeq, ledger := ledC, branchRuns := upsertBranchRun s.branchRuns brPh }
          have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
          have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
          let brOut : BranchRunState :=
            { brC with
              phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead [])
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs }
          have hBrOutEq : brOut = { brPh with stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
            dsimp only [brOut, brPh]; rw [hBrC]
          have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
            coreInv_of_meta_update hCorePh hBrPhIn (br' := brOut)
              (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq])
              (fun _ => rfl) (by rw [hBrOutEq]; exact hPhVal.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.1)
              (fun _ _ h => by cases h) (by rw [hBrOutEq]; intro h; exact absurd rfl h)
              (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.1) (fun h => by cases h)
              ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (by rw [hBrOutEq]; exact hCorePh.settledSeqLe brPh hBrPhIn)
              (fun _ _ h => by cases h)
              (by rw [hBrOutEq]; exact hCorePh.custodyValid brPh hBrPhIn)
          dsimp only [sPh] at hCoreFin
          rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrOutEq])] at hCoreFin
          exact ⟨hCoreFin, hMonoC, cmds_nil_safe _⟩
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
            (.preparePublishFacts brC.runId ledC.repo brC.branch sweptHead)
          let brPh : BranchRunState :=
            { br with
              phase := .awaitingEffect pend (.afterPublishFacts sweptHead)
              defects := brC.defects
              stagedClosures := []
              passedWithOverride := hasActiveShippedException brC.defects || br.ciOverrideRationale.isSome }
          have hCorePh : CoreInv ownership { s with seqNo := nextSeq, ledger := ledC, branchRuns := upsertBranchRun s.branchRuns brPh } := by
            have hLedEq : { s with seqNo := nextSeq, ledger := ledC, branchRuns := upsertBranchRun s.branchRuns brPh } =
                { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := ledC.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
              rw [hLedC]
            rw [hLedEq]
            exact coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
              (coreInv_of_seq_ts hInvC (Nat.le_of_lt hNextSeq)) hbr rfl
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
                refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInvS.settledSeqLe br hbr) hNextSeq, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
                simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, stateOfProposalAcc,
                  show ledC.repo = s.ledger.repo by rw [hLedC], show brC.runId = br.runId by rw [hBrC]])
          let sPh : KernelState := { s with seqNo := nextSeq, ledger := ledC, branchRuns := upsertBranchRun s.branchRuns brPh }
          have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
          have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
          let brOut : BranchRunState :=
            { brC with
              phase := .awaitingEffect pend (.afterPublishFacts sweptHead)
              reconcileAttempts := 0
              stepResumeAttempts := 0
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs }
          have hBrOutEq : brOut = { brPh with reconcileAttempts := 0, stepResumeAttempts := 0, stepStartedAtMs := nowMs, lastActivityAtMs := nowMs } := by
            dsimp only [brOut, brPh]; rw [hBrC]
          have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
            coreInv_of_meta_update hCorePh hBrPhIn (br' := brOut)
              (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq])
              (fun _ => rfl) (by rw [hBrOutEq]; exact hPhVal.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.1)
              (fun p tgt hph => by
                injection hph with hp' ht'; subst hp'; subst ht'
                exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
              (by rw [hBrOutEq]; intro h; exact absurd rfl h)
              (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.1)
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
              (by rw [hBrOutEq]; exact hCorePh.settledSeqLe brPh hBrPhIn)
              (fun p tgt hph => by
                injection hph with hp' ht'; subst hp'; subst ht'
                refine ⟨Nat.le_refl _, by rw [hBrOutEq]; exact not_mem_settled_of_gt (hInvS.settledSeqLe br hbr) hNextSeq, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
                simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, brOut, sPh])
              (by rw [hBrOutEq]; exact hCorePh.custodyValid brPh hBrPhIn)
          dsimp only [sPh] at hCoreFin
          rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrOutEq])] at hCoreFin
          refine ⟨hCoreFin, hMonoC, ?_, ?_, ?_⟩
          · intro spec hm; simp [mkPendingEffectAtSeq] at hm
          · intro rid hm
            simp only [mkPendingEffectAtSeq, List.any_cons, List.any_nil, Bool.or_false, isPublishCmdFor] at hm
            refine ⟨brOut, self_mem_upsertBranchRun _ _, beq_iff_eq.mp hm, fun d hd => ?_⟩
            obtain ⟨hcl, r, hr, hst, hch⟩ := hAllClosed d hd
            unfold findSM1? at hr
            exact ⟨hcl, r, List.mem_of_find?_eq_some hr, beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == d.source) hr), hst, hch⟩
          · intro rid w hm; simp [mkPendingEffectAtSeq] at hm

theorem handleSubmitClosureProposals_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs nextSeq : Nat}
    {runId : RunId} {proposals : NonEmptyList PersistedClosureProposal} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hNextSeq : nextSeq = s.seqNo + 1)
    (hStep : handleSubmitClosureProposals s nowMs nextSeq runId proposals = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleSubmitClosureProposals at hStep
  cases hReq : requireBranchRun s runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    rw [hReq] at hStep; dsimp only at hStep
    unfold requireBranchRun findBranchRunByRunId? at hReq
    cases hfd : s.branchRuns.find? (fun b => b.runId == runId) with
    | none => rw [hfd] at hReq; cases hReq
    | some b0 =>
      rw [hfd] at hReq; injection hReq with heq; subst b0
      have hbr : br ∈ s.branchRuns := List.mem_of_find?_eq_some hfd
      have hBrVal := hInv.branchRunsValid br hbr
      have hRwfBr := hInv.recheckWF br hbr
      have hNextLt : s.seqNo < nextSeq := by rw [hNextSeq]; exact Nat.lt_succ_self _
      have hNextLe : nextSeq ≤ s.seqNo + 1 := by rw [hNextSeq]; exact Nat.le_refl _
      split at hStep
      · cases hStep
      · rename_i priorReasons pendingRecheck sweptHead hPh
        have ⟨hnt, hRwf⟩ : br.phase.isTerminal = false ∧
            (pendingRecheck.contains .verify = true → pendingRecheck.contains .lint = true) := by
          cases hph : br.phase with
          | firstPrinciplesRCA _ rem0 h0 =>
            rw [hph] at hPh hRwfBr; injection hPh with hp; injection hp with _ h2; injection h2 with h3 _; subst h3
            exact ⟨rfl, hRwfBr.1⟩
          | parkedForOwner rs0 tgt0 =>
            cases tgt0 with
            | resumeTwoPartClosure h0 rem0 =>
              rw [hph] at hPh hRwfBr; injection hPh with hp; injection hp with _ h2; injection h2 with h3 _; subst h3
              exact ⟨rfl, hRwfBr.1⟩
            | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeResweepPrepare _ _ _ _ | resumeSweepStep _ _ _
            | resumePublish _ | resumeCI _ _ | resumeCleanup _ => rw [hph] at hPh; cases hPh
          | sweeping _ _ _ | awaitingEffect _ _ | awaitingCI _ _ | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ =>
            rw [hph] at hPh; cases hPh
        by_cases hDup : ((proposals.toList.map (·.defectId)).eraseDups.length != (proposals.toList.map (·.defectId)).length) = true
        · simp only [hDup, ↓reduceIte] at hStep; cases hStep
        · simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hStep
          have hLenEq : (proposals.toList.map (·.defectId)).eraseDups.length = (proposals.toList.map (·.defectId)).length :=
            Classical.byContradiction fun hne => hDup (bne_iff_ne.mpr hne)
          have hPropNd : (proposals.toList.map (·.defectId)).Nodup :=
            (eraseDups_length_eq_iff_nodup _).mp hLenEq
          let propIds := proposals.toList.map (·.defectId)
          let priorStaged := br.stagedClosures.filter fun p => !propIds.contains p.defectId
          let combined := orderProposalsForEval (priorStaged ++ proposals.toList)
          have hPriorNd : (priorStaged.map (·.defectId)).Nodup := by
            cases hEmp : br.stagedClosures with
            | nil => dsimp only [priorStaged]; rw [hEmp]; exact List.nodup_nil
            | cons _ _ =>
              have hNe : br.stagedClosures ≠ [] := by rw [hEmp]; intro h; cases h
              exact nodup_map_filter (hBrVal.2.2.2.2.2.2.2.1 hNe).2.1
          have hCombNd : (combined.map (·.defectId)).Nodup := by
            apply orderProposalsForEval_nodup
            rw [List.map_append]
            refine List.nodup_append.mpr ⟨hPriorNd, hPropNd, fun x hx y hy hEq => ?_⟩
            subst hEq
            obtain ⟨p, hpF, rfl⟩ := List.mem_map.mp hx
            have hNot := (List.mem_filter.mp hpF).2
            have hHas : propIds.contains p.defectId = true := List.contains_iff_mem.mpr hy
            rw [hHas] at hNot; cases hNot
          split at hStep
          · cases hStep
          · rename_i hFixC
            cases hFold : foldStagedProposals s.branchRuns s.ledger br sweptHead false propIds (initStagedFoldAcc s.ledger br) combined with
            | error _ => rw [hFold] at hStep; cases hStep
            | ok acc =>
              rw [hFold] at hStep; dsimp only at hStep
              obtain ⟨_, _, hExpA, _, _, hUnvA, hNdStgA, hStgA, hImmF⟩ :=
                foldStagedProposals_init_preserves hInv hbr hnt hCombNd hFold
              split at hStep
              · split at hStep
                · cases hStep
                · injection hStep with hEq; unfold finalizeTransition at hEq
                  injection hEq with hS hC; subst hS; subst hC
                  have hParkAny : ∀ (rs : NonEmptyList ParkingReason),
                      StepPost ownership s
                        { ledger := s.ledger, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                          branchRuns := upsertBranchRun s.branchRuns
                            { br with
                              phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                              stepStartedAtMs := nowMs
                              lastActivityAtMs := nowMs } } [] := by
                    intro rs
                    let brP : BranchRunState :=
                      { br with
                        phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                        stepStartedAtMs := nowMs }
                    have hCoreP : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brP } :=
                      coreInv_of_meta_update hInv hbr (br' := brP) rfl rfl rfl rfl rfl rfl (fun _ => hnt)
                        hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
                        (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
                        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                        ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                        ⟨normalizeCheckSteps_wf pendingRecheck hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                        (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
                    exact stepPost_finalize hCoreP (sm1StepMono_refl _ hInv.sm1SourcesNodup)
                      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                  exact hParkAny _
              · cases hAllR : NonEmptyList.ofList? (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups with
                | some specRs =>
                  rw [hAllR] at hStep; unfold parkSubmitProposals at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · injection hStep with hEq; unfold finalizeTransition at hEq
                    injection hEq with hS hC; subst hS; subst hC
                    have hExpCore := coreInv_of_sm1ExpStepS hInv hExpA
                    have hExpMono := sm1StepMono_of_expStepS hInv.sm1SourcesNodup hExpA
                    have hExpBrVal := hExpCore.branchRunsValid br hbr
                    let sExp : KernelState := { s with ledger := { s.ledger with sm1 := acc.expSm1s } }
                    have hParkExpAny : ∀ (rs : NonEmptyList ParkingReason),
                        StepPost ownership s
                          { ledger := { s.ledger with sm1 := acc.expSm1s }, seqNo := s.seqNo + 1, lastTimestampMs := nowMs,
                            branchRuns := upsertBranchRun s.branchRuns
                              { br with
                                phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                                stepStartedAtMs := nowMs
                                lastActivityAtMs := nowMs } } [] := by
                      intro rs
                      let brP : BranchRunState :=
                        { br with
                          phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                          stepStartedAtMs := nowMs }
                      have hCoreP : CoreInv ownership { sExp with branchRuns := upsertBranchRun sExp.branchRuns brP } :=
                        coreInv_of_meta_update hExpCore hbr (br' := brP) rfl rfl rfl rfl rfl rfl (fun _ => hnt)
                          hExpBrVal.2.2.1 hExpBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h)
                          (fun hne => ⟨rfl, (hExpBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
                          hExpBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                          ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                          ⟨normalizeCheckSteps_wf pendingRecheck hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                          (hExpCore.settledSeqLe br hbr) (fun _ _ h => by cases h) (hExpCore.custodyValid br hbr)
                      exact stepPost_finalize (s := s) hCoreP hExpMono
                        (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                    exact hParkExpAny _
                | none =>
                  rw [hAllR] at hStep; dsimp only at hStep
                  have hAllNil : (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups = [] := by
                    cases hL : (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups with
                    | nil => rfl
                    | cons _ _ => rw [hL] at hAllR; cases hAllR
                  have hPrNil : acc.parkReasons = [] := by
                    cases hL : acc.parkReasons with
                    | nil => rfl
                    | cons x _ =>
                      have hx : x ∈ (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups :=
                        (mem_eraseDups_iff _ _).mpr (List.mem_append_left _ (by rw [hL]; exact List.mem_cons_self))
                      rw [hAllNil] at hx; cases hx
                  let nextStaged := orderProposalsForEval acc.stagedProps
                  have hNdNext : (nextStaged.map (·.defectId)).Nodup := orderProposalsForEval_nodup hNdStgA
                  have hStgNext : ∀ p ∈ nextStaged,
                      ∃ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
                        validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
                          (stagedProposalAuthors s br d p) (stagedProposalForElim p)
                          "stagedClosures.certifierRecord" = .ok () := by
                    intro p hp
                    have hpIn : p ∈ acc.stagedProps := (orderProposalsForEval_mem_iff acc.stagedProps p).mp hp
                    obtain ⟨d, hfdD, ha⟩ := hStgA p hpIn
                    exact ⟨d, hfdD, ha hPrNil⟩
                  have hAppImm : ∀ curLed curBr,
                      applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps = .ok (curLed, curBr) →
                      curLed = { s.ledger with sm1 := curLed.sm1 } ∧
                      curBr = { br with defects := curBr.defects, passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome } ∧
                      CoreInv ownership (stateOfProposalAcc s br curBr.defects curLed.sm1 sweptHead) ∧
                      sm1PastDeferMono s.ledger.sm1 curLed.sm1 ∧
                      curBr.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
                        br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) ∧
                      (∀ r0 ∈ s.ledger.sm1, ∃ r ∈ curLed.sm1, r.source = r0.source) ∧
                      (∀ r ∈ curLed.sm1, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount) ∧
                      (∀ r1 ∈ curLed.sm1, ∀ r0 ∈ s.ledger.sm1, r1.source = r0.source →
                        r1.state = r0.state ∨
                        ((∃ a rat, r1.state = .ownerAcceptedRisk a rat) ∧ ∀ f c sh, r0.state ≠ .eliminatedUpstream f c sh)) ∧
                      (∀ d1 ∈ curBr.defects, ∀ s0 a0 r0, d1.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) →
                        (∃ sm ∈ curLed.sm1, sm.source = d1.source ∧ ∃ a1 r1, sm.state = .ownerAcceptedRisk a1 r1) ∨
                        ∃ d0 ∈ br.defects, d0.defectId = d1.defectId ∧ d0.source = d1.source ∧ d0.attributedChanges = d1.attributedChanges ∧
                          d0.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0)) := by
                    intro curLed curBr happ
                    have hPow := hBrVal.2.2.2.2.2.2.2.2.1; unfold hasBranchRunOverride at hPow
                    have hBrSelf : br = { br with defects := br.defects, passedWithOverride := hasActiveShippedException br.defects || br.ciOverrideRationale.isSome } := by
                      cases br; dsimp only at hPow ⊢; rw [hPow]
                    exact applyImmediateOwnerProposals_preserves_noRisk hInv hbr hnt rfl hBrSelf
                      (coreInv_stateOfProposalAcc_init hInv hbr hnt) rfl
                      (fun r hr => ⟨r, hr, rfl⟩) (fun r hr => ⟨r, hr, rfl, rfl, rfl⟩)
                      (fun r1 hr1 r0 hr0 hsr => .inl (by have := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr1 hr0 hsr; rw [this]))
                      (fun d1 hd1 _ _ _ hsc => .inr ⟨d1, hd1, rfl, rfl, rfl, hsc⟩) hImmF happ
                  have hFindShape : ∀ (xs ys : List ChangeDefect) (did : DefectId) (d0 : ChangeDefect),
                      xs.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
                        ys.map (fun d => (d.defectId, d.source, d.attributedChanges)) →
                      ys.find? (fun x => x.defectId == did) = some d0 →
                      ∃ d1, xs.find? (fun x => x.defectId == did) = some d1 ∧ d1.source = d0.source ∧ d1.attributedChanges = d0.attributedChanges := by
                    intro xs
                    induction xs with
                    | nil => intro ys _ _ h hfd; cases ys with | nil => cases hfd | cons _ _ => cases h
                    | cons x xt ih =>
                      intro ys did d0 h hfd
                      cases ys with
                      | nil => cases h
                      | cons y yt =>
                        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
                        simp only [List.find?_cons] at hfd ⊢
                        rw [h.1.1]
                        cases hc : (y.defectId == did) with
                        | true => rw [hc] at hfd; injection hfd with heq; subst heq; exact ⟨x, rfl, h.1.2.1, h.1.2.2⟩
                        | false => rw [hc] at hfd; exact ih yt did d0 h.2 hfd
                  have hStgForCur : ∀ (curLed : RepoLedger) (curBr : BranchRunState) (ph' : SM2Phase),
                      CoreInv ownership (stateOfProposalAcc s br curBr.defects curLed.sm1 sweptHead) →
                      curBr.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) =
                        br.defects.map (fun d => (d.defectId, d.source, d.attributedChanges)) →
                      (∀ r ∈ curLed.sm1, ∃ r0 ∈ s.ledger.sm1, r.source = r0.source ∧ r.seenOccurrences = r0.seenOccurrences ∧ r.repairIntroducedCount = r0.repairIntroducedCount) →
                      ∀ p ∈ nextStaged,
                        ∃ d, curBr.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
                          validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
                            (stagedProposalAuthors (stateOfProposalAcc { s with seqNo := nextSeq } br curBr.defects curLed.sm1 sweptHead)
                              { br with
                                phase := ph'
                                defects := curBr.defects
                                stagedClosures := nextStaged
                                passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome } d p)
                            (stagedProposalForElim p)
                            "stagedClosures.certifierRecord" = .ok () := by
                    intro curLed curBr ph' hInvC hShapeC hSeenC p hp
                    have hElimEq := elimAuthors_stateOfProposalAcc_eq_orig (sweptHead := sweptHead) hInv hbr hnt hInvC.sm1SourcesNodup hShapeC hSeenC
                    obtain ⟨d0, hfd0, ha0⟩ := hStgNext p hp
                    obtain ⟨d1, hfd1, hsr1, hat1⟩ := hFindShape curBr.defects br.defects p.defectId d0 hShapeC hfd0
                    refine ⟨d1, hfd1, ?_⟩
                    apply vsa_sub _ ha0
                    exact stagedProposalAuthors_sub (s1 := s)
                      (s2 := stateOfProposalAcc { s with seqNo := nextSeq } br curBr.defects curLed.sm1 sweptHead)
                      (br1 := br)
                      (br2 := { br with
                        phase := ph'
                        defects := curBr.defects
                        stagedClosures := nextStaged
                        passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome })
                      (d1 := d0) (d2 := d1) (p := p)
                      (fun x hx => by rw [hsr1] at hx; exact hElimEq d0.source x hx)
                      (fun x hx => by rw [hat1] at hx; exact hx)
                  cases hUnv : acc.firstUnverified? with
                  | some claim =>
                    rcases claim with ⟨src, forms, landedSha, certRec, churnAck⟩
                    rw [hUnv] at hStep; dsimp only at hStep
                    cases happ : applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                    | error _ => rw [happ] at hStep; cases hStep
                    | ok pair =>
                      rcases pair with ⟨curLed, curBr⟩
                      rw [happ] at hStep; dsimp only at hStep
                      split at hStep
                      · cases hStep
                      · injection hStep with hEq; unfold finalizeTransition at hEq
                        injection hEq with hS hC; subst hS; subst hC
                        obtain ⟨hLedC, hBrC, hInvC, hMonoC, hShapeC, hSrcsC, hSeenC, _, _⟩ := hAppImm curLed curBr happ
                        obtain ⟨hSrcRepo, hSrcSm1, hCertOk⟩ := hUnvA src forms landedSha certRec churnAck hUnv
                        have hSrcCurSm1 : curLed.sm1.any (fun r => r.source == src) = true := by
                          obtain ⟨r0, hr0, hrb⟩ := List.any_eq_true.mp hSrcSm1
                          obtain ⟨rc, hrc, hsrc⟩ := hSrcsC r0 hr0
                          exact List.any_eq_true.mpr ⟨rc, hrc, beq_iff_eq.mpr (hsrc.trans (beq_iff_eq.mp hrb))⟩
                        have hElimEq := elimAuthors_stateOfProposalAcc_eq_orig (sweptHead := sweptHead) hInv hbr hnt hInvC.sm1SourcesNodup hShapeC hSeenC
                        let verifyRem := if !acc.repairDefectIds.isEmpty && !pendingRecheck.isEmpty then pendingRecheck else CheckStep.allCore
                        have hVRwf : verifyRem.contains .verify = true → verifyRem.contains .lint = true := by
                          dsimp only [verifyRem]; split
                          · exact hRwf
                          · exact checkStep_allCore_wf
                        let pend := mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .verifyUpstreamCommit
                          (.verifyUpstreamCommit curBr.runId curLed.repo src landedSha sweptHead)
                        let brPh : BranchRunState :=
                          { br with
                            phase := .awaitingEffect pend (.afterVerifyUpstreamCommit src forms landedSha certRec churnAck sweptHead verifyRem)
                            defects := curBr.defects
                            stagedClosures := nextStaged
                            passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome }
                        have hCorePh : CoreInv ownership { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } := by
                          have hLedEq : { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } =
                              { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := curLed.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
                            rw [hLedC]
                          rw [hLedEq]
                          exact coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
                            (coreInv_of_seq_ts hInvC (Nat.le_of_lt hNextLt)) hbr rfl
                            (fun p tgt hph => by
                              injection hph with hp' ht'; subst hp'; subst ht'
                              refine ⟨by dsimp only [pend, mkPendingEffectAtSeq]; rw [hLedC]; rfl,
                                      by dsimp only [pend, mkPendingEffectAtSeq]; rw [hBrC]; rfl,
                                      fun src' _ _ cert' ca' _ _ ht => ?_⟩
                              injection ht with e1 _ _ e4 e5 _ _; subst e1; subst e4; subst e5
                              exact vsa_of_sub hCertOk (hElimEq src))
                            (fun _ => ⟨rfl, hNdNext, hStgForCur curLed curBr brPh.phase hInvC hShapeC hSeenC⟩)
                            (fun h => by cases h)
                            ⟨(fun _ _ _ h => by cases h), trivial⟩
                            (fun p tgt hph => by
                              injection hph with hp' _; subst hp'
                              exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                                (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                                (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
                            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                            ⟨hVRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                            (fun p tgt hph => by
                              injection hph with hp' ht'; subst hp'; subst ht'
                              refine ⟨Nat.le_refl _, not_mem_settled_of_gt (hInv.settledSeqLe br hbr) hNextLt, ?_, rfl, ?_⟩
                              · simp [pend, mkPendingEffectAtSeq, validatePendingEffectCommand, stateOfProposalAcc,
                                  show curLed.repo = s.ledger.repo by rw [hLedC], show curBr.runId = br.runId by rw [hBrC], hSrcRepo]
                              · intro src' _ _ _ _ _ _ ht; injection ht with e1 _ _ _ _ _ _; subst e1
                                exact ⟨hSrcRepo, hSrcCurSm1⟩)
                        let sPh : KernelState := { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh }
                        have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
                        have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
                        let brOut : BranchRunState :=
                          { curBr with
                            stagedClosures := nextStaged
                            phase := .awaitingEffect pend (.afterVerifyUpstreamCommit src forms landedSha certRec churnAck sweptHead verifyRem)
                            reconcileAttempts := 0
                            stepStartedAtMs := nowMs
                            roundStartedAtMs := if br.phase.isParked then nowMs else curBr.roundStartedAtMs }
                        have hBrOutEq : brOut =
                            { brPh with
                              reconcileAttempts := 0
                              stepStartedAtMs := nowMs
                              roundStartedAtMs := if br.phase.isParked then nowMs else curBr.roundStartedAtMs } := by
                          dsimp only [brOut, brPh]; rw [hBrC]
                        have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
                          coreInv_of_meta_update hCorePh hBrPhIn (br' := brOut)
                            (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq])
                            (fun _ => rfl) (by rw [hBrOutEq]; exact hPhVal.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.1)
                            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.1)
                            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.1)
                            (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.2.2) (by rw [hBrOutEq]; exact hCorePh.pendingAgentSafe brPh hBrPhIn)
                            (by rw [hBrOutEq]; exact hCorePh.prePushSafe brPh hBrPhIn)
                            (by rw [hBrOutEq]; exact hCorePh.recheckWF brPh hBrPhIn)
                            (by rw [hBrOutEq]; exact hCorePh.settledSeqLe brPh hBrPhIn)
                            (fun p tgt hph => by
                              rw [hBrOutEq] at hph
                              have pm := hCorePh.pendingMetaValid brPh hBrPhIn p tgt hph
                              unfold pendingMetaFor at pm ⊢
                              rw [hBrOutEq]; exact pm)
                            (by rw [hBrOutEq]; exact hCorePh.custodyValid brPh hBrPhIn)
                        dsimp only [sPh] at hCoreFin
                        rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrOutEq])] at hCoreFin
                        have hSafe := cmds_singleton_nonAgent_nonPublish_safe
                          { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brOut } pend.command
                          (fun _ h => by dsimp only [pend, mkPendingEffectAtSeq] at h; cases h) (fun _ => rfl)
                          (fun _ _ h => by dsimp only [pend, mkPendingEffectAtSeq] at h; cases h)
                        exact stepPost_finalize_seq hNextLe hCoreFin (sm1StepMono_of_pastDeferMono hMonoC) hSafe.1 hSafe.2.1 hSafe.2.2
                  | none =>
                    rw [hUnv] at hStep; dsimp only at hStep
                    by_cases hRep : (!acc.repairDefectIds.isEmpty) = true
                    · simp only [hRep, ↓reduceIte] at hStep
                      unfold dispatchSubmitRepair at hStep
                      cases hpol : br.policy with
                      | none => rw [hpol] at hStep; cases hStep
                      | some pol =>
                        rw [hpol] at hStep; dsimp only at hStep
                        let repairStep := inferRepairStep pendingRecheck
                        let chargeAutoFix := acc.anyNewNonOwner || nextStaged.any (fun p => !(p.certifierRecord.wasOwnerAuthority && p.certifierRecord.origin == .explicitInteractive))
                        let roundPair := match repairStep with | .verify => (br.verifyRepairRounds, pol.verifyMaxFixRounds) | _ => (br.reviewRepairRounds, pol.reviewMaxFixRounds)
                        let parkReason? : Option ParkingReason :=
                          if pol.disableProjectSettings then
                            some (.externalFixRequired repairStep
                              "in-gate fixer turn disabled under disable_project_settings; apply fix externally and resume")
                          else if chargeAutoFix && autoFixUsedForStep br.autoFixUsed repairStep >= autoFixBudgetForStep pol.autoFixBudgets repairStep then
                            some (.autoFixBudgetExhausted repairStep)
                          else if roundPair.1 + 1 > roundPair.2 then
                            some (.boundedEffortExhausted repairStep)
                          else
                            none
                        cases hPR : parkReason? with
                        | some pr =>
                          change (match parkReason? with | some pr => _ | none => _) = _ at hStep
                          rw [hPR] at hStep; dsimp only at hStep
                          cases happ : applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                          | error _ => rw [happ] at hStep; cases hStep
                          | ok pair =>
                            rcases pair with ⟨curLed, curBr⟩
                            rw [happ] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                            injection hEq with hS hC; subst hS; subst hC
                            obtain ⟨hLedC, hBrC, hInvC, hMonoC, hShapeC, _, hSeenC, _, _⟩ := hAppImm curLed curBr happ
                            let brPh : BranchRunState :=
                              { br with
                                phase := .parkedForOwner (NonEmptyList.singleton pr)
                                  (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                                defects := curBr.defects
                                stagedClosures := nextStaged
                                passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome }
                            have hCorePh : CoreInv ownership { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } := by
                              have hLedEq : { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } =
                                  { s with seqNo := nextSeq, ledger := { s.ledger with sm1 := curLed.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
                                rw [hLedC]
                              rw [hLedEq]
                              exact coreInv_of_stateOfProposalAcc_with_phase (s := { s with seqNo := nextSeq })
                                (coreInv_of_seq_ts hInvC (Nat.le_of_lt hNextLt)) hbr rfl
                                (fun _ _ h => by cases h)
                                (fun _ => ⟨rfl, hNdNext, hStgForCur curLed curBr brPh.phase hInvC hShapeC hSeenC⟩)
                                (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                                ⟨normalizeCheckSteps_wf pendingRecheck hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                                (fun _ _ h => by cases h)
                            let sPh : KernelState := { s with seqNo := nextSeq, ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh }
                            have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
                            have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
                            let brOut : BranchRunState :=
                              { curBr with
                                stagedClosures := nextStaged
                                phase := .parkedForOwner (NonEmptyList.singleton pr)
                                  (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                                stepStartedAtMs := nowMs }
                            have hBrOutEq : brOut = { brPh with stepStartedAtMs := nowMs } := by
                              dsimp only [brOut, brPh]; rw [hBrC]
                            have hCoreFin : CoreInv ownership { sPh with branchRuns := upsertBranchRun sPh.branchRuns brOut } :=
                              coreInv_of_meta_update hCorePh hBrPhIn (br' := brOut)
                                (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq]) (by rw [hBrOutEq])
                                (fun _ => rfl) (by rw [hBrOutEq]; exact hPhVal.2.2.1) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.1)
                                (fun _ _ h => by cases h) (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.1)
                                (by rw [hBrOutEq]; exact hPhVal.2.2.2.2.2.2.2.2.1) (fun h => by cases h)
                                ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                                ⟨normalizeCheckSteps_wf pendingRecheck hRwf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                                (by rw [hBrOutEq]; exact hCorePh.settledSeqLe brPh hBrPhIn)
                                (fun _ _ h => by cases h)
                                (by rw [hBrOutEq]; exact hCorePh.custodyValid brPh hBrPhIn)
                            dsimp only [sPh] at hCoreFin
                            rw [upsertBranchRun_idem s.branchRuns brPh brOut (by rw [hBrOutEq])] at hCoreFin
                            exact stepPost_finalize_seq hNextLe hCoreFin (sm1StepMono_of_pastDeferMono hMonoC) (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                        | none =>
                          change (match parkReason? with | some pr => _ | none => _) = _ at hStep
                          rw [hPR] at hStep; dsimp only at hStep
                          cases hFix : acc.firstFixer? with
                              | none => rw [hFix] at hStep; cases hStep
                              | some fixer =>
                                rw [hFix] at hStep; dsimp only at hStep
                                cases happ : applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                                | error _ => rw [happ] at hStep; cases hStep
                                | ok pair =>
                                  rcases pair with ⟨curLed, curBr⟩
                                  rw [happ] at hStep; dsimp only at hStep
                                  let postFixers := (fixer :: nextStaged.filterMap (·.fixerActor)).eraseDups
                                  let sPost : KernelState := { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns curBr }
                                  cases hVal : validateActorsCompatibleWithExistingCertifiers sPost (curBr.changes.map (·.changeId)) postFixers (some (curBr, nextStaged)) with
                                  | error _ => rw [hVal] at hStep; cases hStep
                                  | ok uVal =>
                                    cases uVal; rw [hVal] at hStep; dsimp only at hStep
                                    let b1 : BranchRunState := if repairStep == .verify then
                                      { curBr with verifyRepairRounds := curBr.verifyRepairRounds + 1 }
                                      else { curBr with reviewRepairRounds := curBr.reviewRepairRounds + 1 }
                                    let b2 : BranchRunState := if chargeAutoFix then { b1 with autoFixUsed := bumpAutoFixUsed b1.autoFixUsed repairStep } else b1
                                    let brBumped : BranchRunState := { b2 with stagedClosures := nextStaged }
                                    split at hStep
                                    · cases hStep
                                    · rename_i ledFix brWait cmds0 hEm0
                                      injection hStep with hEq; unfold finalizeTransition at hEq
                                      injection hEq with hS hC; subst hS; subst hC
                                      have hEm : emitRepairCommitEffect curLed nextSeq brBumped repairStep fixer sweptHead CheckStep.allCore nowMs = .ok (ledFix, brWait, cmds0) := by
                                        have hC : ∀ (rs : CheckStep), inferRepairStep pendingRecheck = rs →
                                            emitRepairCommitEffect curLed nextSeq brBumped repairStep fixer sweptHead CheckStep.allCore nowMs = .ok (ledFix, brWait, cmds0) := by
                                          intro rs hrs
                                          dsimp only [brBumped, b2, b1, repairStep]
                                          simp only [hrs] at hEm0 ⊢
                                          cases rs <;> dsimp only at hEm0 ⊢ <;> exact hEm0
                                        exact hC (inferRepairStep pendingRecheck) rfl
                                      obtain ⟨hLedC, hBrC, hInvC, hMonoC, hShapeC, _, hSeenC, _, _⟩ := hAppImm curLed curBr happ
                                      have hB1F : b1.branch = curBr.branch ∧ b1.runId = curBr.runId ∧ b1.policy = curBr.policy ∧
                                          b1.changes = curBr.changes ∧ b1.ejectedChanges = curBr.ejectedChanges ∧
                                          b1.sweptChanges = curBr.sweptChanges ∧ b1.defects = curBr.defects ∧
                                          b1.phase = curBr.phase ∧ b1.settledEffects = curBr.settledEffects ∧
                                          b1.passedWithOverride = curBr.passedWithOverride ∧
                                          b1.ciOverrideRationale = curBr.ciOverrideRationale ∧ b1.custody = curBr.custody := by
                                        by_cases hv : (repairStep == .verify) = true <;> simp [b1, hv]
                                      have hB2F : b2.branch = curBr.branch ∧ b2.runId = curBr.runId ∧ b2.policy = curBr.policy ∧
                                          b2.changes = curBr.changes ∧ b2.ejectedChanges = curBr.ejectedChanges ∧
                                          b2.sweptChanges = curBr.sweptChanges ∧ b2.defects = curBr.defects ∧
                                          b2.phase = curBr.phase ∧ b2.settledEffects = curBr.settledEffects ∧
                                          b2.passedWithOverride = curBr.passedWithOverride ∧
                                          b2.ciOverrideRationale = curBr.ciOverrideRationale ∧ b2.custody = curBr.custody := by
                                        dsimp only [b2]; by_cases hc : chargeAutoFix = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] <;> exact hB1F
                                      have hBumpF : brBumped.branch = curBr.branch ∧ brBumped.runId = curBr.runId ∧ brBumped.policy = curBr.policy ∧
                                          brBumped.changes = curBr.changes ∧ brBumped.ejectedChanges = curBr.ejectedChanges ∧
                                          brBumped.sweptChanges = curBr.sweptChanges ∧ brBumped.defects = curBr.defects ∧
                                          brBumped.stagedClosures = nextStaged ∧ brBumped.phase = curBr.phase ∧
                                          brBumped.settledEffects = curBr.settledEffects ∧ brBumped.passedWithOverride = curBr.passedWithOverride ∧
                                          brBumped.ciOverrideRationale = curBr.ciOverrideRationale ∧ brBumped.custody = curBr.custody := by
                                        dsimp only [brBumped]
                                        exact ⟨hB2F.1, hB2F.2.1, hB2F.2.2.1, hB2F.2.2.2.1, hB2F.2.2.2.2.1, hB2F.2.2.2.2.2.1,
                                          hB2F.2.2.2.2.2.2.1, rfl, hB2F.2.2.2.2.2.2.2.1, hB2F.2.2.2.2.2.2.2.2.1,
                                          hB2F.2.2.2.2.2.2.2.2.2.1, hB2F.2.2.2.2.2.2.2.2.2.2.1, hB2F.2.2.2.2.2.2.2.2.2.2.2⟩
                                      let brPh : BranchRunState :=
                                        { br with
                                          phase := .sweeping .review [] sweptHead
                                          defects := curBr.defects
                                          stagedClosures := nextStaged
                                          passedWithOverride := hasActiveShippedException curBr.defects || br.ciOverrideRationale.isSome }
                                      have hCorePh : CoreInv ownership { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } := by
                                        have hLedEq : { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh } =
                                            { s with ledger := { s.ledger with sm1 := curLed.sm1 }, branchRuns := upsertBranchRun s.branchRuns brPh } := by
                                          rw [hLedC]
                                        rw [hLedEq]
                                        have hElimEq := elimAuthors_stateOfProposalAcc_eq_orig (sweptHead := sweptHead) hInv hbr hnt hInvC.sm1SourcesNodup hShapeC hSeenC
                                        exact coreInv_of_stateOfProposalAcc_with_phase hInvC hbr rfl
                                          (fun _ _ h => by cases h)
                                          (fun _ => ⟨rfl, hNdNext, fun p hp => by
                                            obtain ⟨d0, hfd0, ha0⟩ := hStgNext p hp
                                            obtain ⟨d1, hfd1, hsr1, hat1⟩ := hFindShape curBr.defects br.defects p.defectId d0 hShapeC hfd0
                                            refine ⟨d1, hfd1, ?_⟩
                                            apply vsa_sub _ ha0
                                            exact stagedProposalAuthors_sub (s1 := s)
                                              (s2 := stateOfProposalAcc s br curBr.defects curLed.sm1 sweptHead)
                                              (br1 := br) (br2 := brPh) (d1 := d0) (d2 := d1) (p := p)
                                              (fun x hx => by rw [hsr1] at hx; exact hElimEq d0.source x hx)
                                              (fun x hx => by rw [hat1] at hx; exact hx)⟩)
                                          (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                                          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                                          ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                                          (fun _ _ h => by cases h)
                                      let sPh : KernelState := { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns brPh }
                                      have hBrPhIn : brPh ∈ sPh.branchRuns := self_mem_upsertBranchRun _ _
                                      have hPhVal := hCorePh.branchRunsValid brPh hBrPhIn
                                      have hBrBumpedPh : brBumped.phase = br.phase := by rw [hBumpF.2.2.2.2.2.2.2.2.1, hBrC]
                                      let sBump : KernelState := { sPh with branchRuns := upsertBranchRun sPh.branchRuns brBumped }
                                      have hCoreBump : CoreInv ownership sBump :=
                                        coreInv_of_meta_update hCorePh hBrPhIn (br' := brBumped)
                                          (by rw [hBumpF.1, hBrC]) (by rw [hBumpF.2.1, hBrC]) (by rw [hBumpF.2.2.2.1, hBrC])
                                          (by rw [hBumpF.2.2.2.2.1, hBrC]) (by rw [hBumpF.2.2.2.2.2.1, hBrC]) (by rw [hBumpF.2.2.2.2.2.2.1])
                                          (fun _ => rfl)
                                          (by rw [hBumpF.2.2.1, hBumpF.1, hBrC]; exact hPhVal.2.2.1)
                                          (by rw [hBumpF.2.2.2.2.2.2.2.2.2.1, hBumpF.2.1, hBrC]; exact hPhVal.2.2.2.2.2.1)
                                          (fun _ _ h => by
                                            rw [hBrBumpedPh] at h; rw [h] at hPh; cases hPh)
                                          (by
                                            intro hne
                                            have hAl : allowStagedClosuresInPhase brBumped.phase = true := by
                                              rw [hBrBumpedPh]
                                              cases hph : br.phase with
                                              | firstPrinciplesRCA _ _ _ => rfl
                                              | parkedForOwner _ tgt =>
                                                cases tgt with
                                                | resumeTwoPartClosure _ _ => rfl
                                                | _ => rw [hph] at hPh; cases hPh
                                              | _ => rw [hph] at hPh; cases hPh
                                            unfold stagedProposalAuthors
                                            rw [hBumpF.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.1, hBumpF.2.2.2.1, hBumpF.2.2.2.2.1, hBrC]
                                            exact ⟨hAl, (hPhVal.2.2.2.2.2.2.2.1 (by rwa [hBumpF.2.2.2.2.2.2.2.1] at hne)).2⟩)
                                          (by unfold hasBranchRunOverride; rw [hBumpF.2.2.2.2.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.1, hBumpF.2.2.2.2.2.2.2.2.2.2.2.1, hBrC])
                                          (fun h => by
                                            rw [hBrBumpedPh] at h
                                            cases hph : br.phase with
                                            | firstPrinciplesRCA _ _ _ => rw [hph] at h; cases h
                                            | parkedForOwner _ tgt =>
                                              cases tgt with
                                              | resumeTwoPartClosure _ _ => rw [hph] at h; cases h
                                              | _ => rw [hph] at hPh; cases hPh
                                            | _ => rw [hph] at hPh; cases hPh)
                                          (by
                                            unfold branchRunPhaseConsistency; rw [hBrBumpedPh]
                                            cases hph : br.phase with
                                            | firstPrinciplesRCA _ _ _ => exact ⟨(fun _ _ _ h => by cases h), trivial⟩
                                            | parkedForOwner _ tgt =>
                                              cases tgt with
                                              | resumeTwoPartClosure _ _ => exact ⟨(fun _ _ _ h => by cases h), trivial⟩
                                              | _ => rw [hph] at hPh; cases hPh
                                            | _ => rw [hph] at hPh; cases hPh)
                                          (by
                                            unfold isSafePhase; rw [hBrBumpedPh]
                                            cases hph : br.phase with
                                            | firstPrinciplesRCA _ _ _ => exact fun _ _ h => by cases h
                                            | parkedForOwner _ tgt =>
                                              cases tgt with
                                              | resumeTwoPartClosure _ _ => exact fun _ _ h => by cases h
                                              | _ => rw [hph] at hPh; cases hPh
                                            | _ => rw [hph] at hPh; cases hPh)
                                          (by
                                            unfold prePushPhaseInv; rw [hBrBumpedPh]
                                            cases hph : br.phase with
                                            | firstPrinciplesRCA _ _ _ => exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                                            | parkedForOwner _ tgt =>
                                              cases tgt with
                                              | resumeTwoPartClosure _ _ => exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                                              | _ => rw [hph] at hPh; cases hPh
                                            | _ => rw [hph] at hPh; cases hPh)
                                          (by rw [hBrBumpedPh]; exact hRwfBr)
                                          (by rw [hBumpF.2.2.2.2.2.2.2.2.2.1, hBrC]; exact hCorePh.settledSeqLe brPh hBrPhIn)
                                          (fun _ _ h => by rw [hBrBumpedPh] at h; rw [h] at hPh; cases hPh)
                                          (by rw [hBumpF.2.2.2.2.2.2.2.2.2.2.2.2, hBrC]; exact hCorePh.custodyValid brPh hBrPhIn)
                                      have hUpBump : sBump.branchRuns = upsertBranchRun s.branchRuns brBumped :=
                                        upsertBranchRun_idem s.branchRuns brPh brBumped (by rw [hBumpF.1, hBrC])
                                      have hPostNd : (sPost.branchRuns.map (·.branch.branch)).Nodup := by
                                        dsimp only [sPost]
                                        have hMap : (upsertBranchRun s.branchRuns curBr).map (·.branch.branch) = s.branchRuns.map (·.branch.branch) := by
                                          rw [upsertBranchRun_replace_map hbr (by rw [hBrC]), List.map_map]
                                          apply List.map_congr_left; intro x _; dsimp only [Function.comp_def]
                                          by_cases h : (x.branch.branch == br.branch.branch) = true
                                          · simp only [h, ↓reduceIte]; exact (congrArg (·.branch.branch) hBrC).trans (beq_iff_eq.mp h).symm
                                          · simp [h]
                                        rw [hMap]; exact hInv.branchNamesNodup
                                      have hValOne : validateActorsCompatibleWithExistingCertifiers sPost (curBr.changes.map (·.changeId)) [fixer] (some (curBr, nextStaged)) = .ok () :=
                                        validateActorsCompat_subset_actors (fun a ha => by
                                          simp only [List.mem_singleton] at ha; subst ha
                                          exact (mem_eraseDups_iff _ _).mpr List.mem_cons_self) hVal
                                      have hCompatB : validateActorsCompatibleWithExistingCertifiers sBump (brBumped.changes.map (·.changeId)) [fixer] none = .ok () := by
                                        have hSEq : sBump = { sPost with branchRuns := upsertBranchRun sPost.branchRuns brBumped } := by
                                          dsimp only [sBump, sPh, sPost]
                                          rw [upsertBranchRun_idem s.branchRuns curBr brBumped (congrArg (·.branch) hBumpF.1).symm,
                                              upsertBranchRun_idem s.branchRuns brPh brBumped (by rw [hBumpF.1, hBrC])]
                                        rw [hSEq, hBumpF.2.2.2.1]
                                        exact validateActorsCompat_replace_br_staged (self_mem_upsertBranchRun s.branchRuns curBr) hPostNd
                                          (congrArg (·.branch) hBumpF.1) hBumpF.2.2.2.2.2.2.1
                                          (congrArg SM2Phase.isTerminal hBumpF.2.2.2.2.2.2.2.2.1)
                                          hBumpF.2.2.2.2.2.2.2.2.1 (hBumpF.2.2.2.2.2.2.2.1.symm ▸ hValOne)
                                      obtain ⟨hCoreEm, hSm1Em, hAgEm, hPubEm, hPushEm⟩ :=
                                        emitRepairCommitEffect_preserves hCoreBump (self_mem_upsertBranchRun _ _)
                                          (hBrBumpedPh ▸ hnt) hNextLt checkStep_allCore_wf hCompatB hEm
                                      have hWaitBB : brWait.branch.branch = brBumped.branch.branch := by
                                        unfold emitRepairCommitEffect at hEm
                                        rw [hBumpF.2.2.1, hBrC, hpol] at hEm; dsimp only at hEm
                                        split at hEm
                                        · cases hEm
                                        · split at hEm
                                          · cases hEm
                                          · injection hEm with hp; injection hp with _ h2; injection h2 with h3 _; subst h3; rfl
                                      have hUpFin : upsertBranchRun sBump.branchRuns brWait = upsertBranchRun s.branchRuns brWait := by
                                        rw [hUpBump]; exact upsertBranchRun_idem s.branchRuns brBumped brWait hWaitBB.symm
                                      dsimp only [sBump, sPh] at hCoreEm hAgEm hPubEm hPushEm
                                      rw [hUpFin] at hCoreEm hAgEm hPubEm hPushEm
                                      exact stepPost_finalize_seq hNextLe hCoreEm (hSm1Em ▸ sm1StepMono_of_pastDeferMono hMonoC) hAgEm hPubEm hPushEm
                    · simp only [hRep, Bool.false_eq_true, ↓reduceIte] at hStep
                      cases happ : applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                      | error _ => rw [happ] at hStep; cases hStep
                      | ok pair =>
                        rcases pair with ⟨curLed, curBr⟩
                        rw [happ] at hStep; dsimp only at hStep
                        let needsFull := pendingRecheck.isEmpty && nextStaged.any (stagedProposalNeedsFullRecheck curLed.repo curBr.defects)
                        let nextRecheck := if needsFull then CheckStep.allCore else pendingRecheck
                        cases hEnt : enterSweepStep s.branchRuns curLed nextSeq { curBr with stagedClosures := nextStaged } nextRecheck sweptHead nowMs with
                        | error _ => rw [hEnt] at hStep; cases hStep
                        | ok entOut =>
                          rcases entOut with ⟨led', br', cmds0⟩
                          rw [hEnt] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                          injection hEq with hS hC; subst hS; subst hC
                          obtain ⟨hLedC, hBrC, hInvC, hMonoC, hShapeC, hSrcsC, hSeenC, hSORC, hNoRiskC⟩ := hAppImm curLed curBr happ
                          have hNRwf : nextRecheck.contains .verify = true → nextRecheck.contains .lint = true := by
                            dsimp only [nextRecheck]; split
                            · exact checkStep_allCore_wf
                            · exact hRwf
                          obtain ⟨hCore, hMonoE, hAg, hPub, hPush⟩ :=
                            enterSweepStep_after_immOwner_preserves hInv hbr hnt hNextLt hLedC hBrC hInvC hShapeC hSrcsC hSeenC hSORC hNoRiskC hNdNext hStgNext hNRwf hEnt
                          by_cases hPk : br.phase.isParked = true
                          · simp only [hPk, ↓reduceIte]
                            exact stepPost_finalize_seq_resetRound hNextLe hCore (sm1StepMono_of_pastDeferMono (sm1PastDeferMono_trans hMonoC hMonoE)) hAg hPub hPush
                          · simp only [hPk, Bool.false_eq_true, ↓reduceIte]
                            exact stepPost_finalize_seq hNextLe hCore (sm1StepMono_of_pastDeferMono (sm1PastDeferMono_trans hMonoC hMonoE)) hAg hPub hPush

end

end VandVCore.Proofs
