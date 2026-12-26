module

public import VandVCore.Proofs.CoreInv

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

theorem vsa_extend_compat
    {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {reqOwner forElim : Bool} {authors1 authors2 : List ActorId} {ctx : String}
    (hok : validateSnapshotAuthority ownership rec reqOwner authors1 forElim ctx = .ok ())
    (hbound : ∀ a ∈ authors2, a ∈ authors1 ∨ authorityConflictsWithAuthor rec forElim a = false) :
    validateSnapshotAuthority ownership rec reqOwner authors2 forElim ctx = .ok () := by
  rw [validateSnapshotAuthority_ok_iff] at hok ⊢
  obtain ⟨hrep, hok⟩ := hok
  refine ⟨hrep, ?_⟩
  rcases hok with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨h1, h2, h3, h4, fun hfe hin => ?_⟩
    rcases hbound rec.actor hin with hIn1 | hno
    · exact h5 hfe hIn1
    · unfold authorityConflictsWithAuthor at hno
      simp [h1, hfe] at hno
  · right; left
    refine ⟨h1, h2, h3, h4, h5, fun hin => ?_⟩
    rcases hbound rec.actor hin with hIn1 | hno
    · exact h6 hIn1
    · unfold authorityConflictsWithAuthor at hno
      simp [h1] at hno
  · right; right
    refine ⟨h1, h2, h3, fun hin => ?_⟩
    rcases hbound rec.actor hin with hIn1 | hno
    · exact h4 hIn1
    · unfold authorityConflictsWithAuthor at hno
      simp [h1] at hno

theorem list_any_congr_eq {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp only [List.any_cons, h a, ih]

theorem mem_mergeNonEmptyActors_iff (a b : NonEmptyList ActorId) (x : ActorId) :
    x ∈ (mergeNonEmptyActors a b).toList ↔ x ∈ a.toList ∨ x ∈ b.toList := by
  unfold mergeNonEmptyActors
  have hne : (a.toList ++ b.toList).eraseDups ≠ [] := by
    intro h
    have hm : a.head ∈ (a.toList ++ b.toList).eraseDups :=
      (mem_eraseDups_iff _ _).mpr (List.mem_append_left _ (by simp [NonEmptyList.toList]))
    rw [h] at hm
    cases hm
  cases hof : NonEmptyList.ofList? (a.toList ++ b.toList).eraseDups with
  | none => exact absurd (nel_ofList?_eq_none_iff.mp hof) hne
  | some nel =>
    have htl := nel_ofList?_eq_some_iff.mp hof
    simp only [hof, ← htl, mem_eraseDups_iff, List.mem_append]

theorem recordChangeAuthorsInLedger_fields (ledger : RepoLedger) (cid : ChangeId)
    (actors : NonEmptyList ActorId) :
    let (l', _) := recordChangeAuthorsInLedger ledger cid actors
    l'.repo = ledger.repo ∧
    l'.ownership = ledger.ownership ∧
    l'.sm1 = ledger.sm1 ∧
    l'.ejectedDefects = ledger.ejectedDefects ∧
    l'.passedChangeSets = ledger.passedChangeSets ∧
    l'.gateEscapes = ledger.gateEscapes := by
  unfold recordChangeAuthorsInLedger
  cases ledger.changeAuthors.find? (fun p => p.1 == cid) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recordChangeAuthorsInLedger_spec
    {ledger : RepoLedger} {cid : ChangeId} {actors : NonEmptyList ActorId}
    (hnd : (ledger.changeAuthors.map (·.1)).Nodup) :
    let res := recordChangeAuthorsInLedger ledger cid actors
    let l' := res.1
    let merged := res.2
    (l'.changeAuthors.map (·.1)).Nodup ∧
    l'.changeAuthors.find? (fun p => p.1 == cid) = some (cid, merged) ∧
    (∀ a ∈ actors.toList, a ∈ merged.toList) ∧
    (∀ c0 r0, ledger.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r0) →
      ∃ r1, l'.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r1) ∧
        ∀ a ∈ r0.toList, a ∈ r1.toList) ∧
    (∀ c0 r1 a, (c0, r1) ∈ l'.changeAuthors → a ∈ r1.toList →
      (∃ r0, (c0, r0) ∈ ledger.changeAuthors ∧ a ∈ r0.toList) ∨
      (c0 = cid ∧ a ∈ actors.toList)) := by
  unfold recordChangeAuthorsInLedger
  cases hf : ledger.changeAuthors.find? (fun p => p.1 == cid) with
  | none =>
    dsimp only
    have hnotin : cid ∉ ledger.changeAuthors.map (·.1) := by
      intro hm
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
      have hbad := List.find?_eq_none.mp hf p hp
      simp [hpeq] at hbad
    have hnd' : ((ledger.changeAuthors ++ [(cid, actors)]).map (·.1)).Nodup := by
      rw [List.map_append, List.map_singleton]
      refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hy; subst hxy; exact hnotin hx
    have hself : (ledger.changeAuthors ++ [(cid, actors)]).find? (fun p => p.1 == cid) = some (cid, actors) := by
      have hmem : (cid, actors) ∈ ledger.changeAuthors ++ [(cid, actors)] :=
        List.mem_append_right _ List.mem_cons_self
      exact find?_eq_some_of_mem_nodup (f := Prod.fst) hnd' hmem
    refine ⟨hnd', hself, fun _ ha => ha, ?_, ?_⟩
    · intro c0 r0 hf0
      have hmem0 := List.mem_of_find?_eq_some hf0
      have hmem' : (c0, r0) ∈ ledger.changeAuthors ++ [(cid, actors)] := List.mem_append_left _ hmem0
      exact ⟨r0, find?_eq_some_of_mem_nodup (f := Prod.fst) hnd' hmem', fun _ ha => ha⟩
    · intro c0 r1 a hm1 ha1
      rcases List.mem_append.mp hm1 with hOld | hNew
      · exact .inl ⟨r1, hOld, ha1⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hNew
        exact .inr ⟨hNew.1, hNew.2 ▸ ha1⟩
  | some p =>
    rcases p with ⟨cid0, existing⟩
    dsimp only
    have hpMem : (cid0, existing) ∈ ledger.changeAuthors := List.mem_of_find?_eq_some hf
    have hcid0 : cid0 = cid := beq_iff_eq.mp (List.find?_some (p := fun q : ChangeId × NonEmptyList ActorId => q.1 == cid) hf)
    subst hcid0
    let merged := mergeNonEmptyActors existing actors
    let updated := ledger.changeAuthors.map fun q => if q.1 == cid0 then (cid0, merged) else q
    have hkeys : updated.map (·.1) = ledger.changeAuthors.map (·.1) := by
      rw [List.map_map]
      have hgo : ∀ xs : List (ChangeId × NonEmptyList ActorId),
          xs.map (fun q => (if q.1 == cid0 then (cid0, merged) else q).1) = xs.map (·.1) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.map_cons, ih]
          congr 1
          by_cases h : (x.1 == cid0) = true
          · simp only [h, ↓reduceIte]; exact (beq_iff_eq.mp h).symm
          · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact hgo ledger.changeAuthors
    have hnd' : (updated.map (·.1)).Nodup := by rw [hkeys]; exact hnd
    have hselfMem : (cid0, merged) ∈ updated :=
      List.mem_map.mpr ⟨(cid0, existing), hpMem, by simp⟩
    have hself : updated.find? (fun q => q.1 == cid0) = some (cid0, merged) :=
      find?_eq_some_of_mem_nodup (f := Prod.fst) hnd' hselfMem
    refine ⟨hnd', hself, fun a ha => (mem_mergeNonEmptyActors_iff existing actors a).mpr (.inr ha), ?_, ?_⟩
    · intro c0 r0 hf0
      have hm0 := List.mem_of_find?_eq_some hf0
      by_cases hc : c0 = cid0
      · subst hc
        have heq := mem_eq_of_map_nodup (f := Prod.fst) hnd hm0 hpMem rfl
        injection heq with _ hr0
        subst hr0
        exact ⟨merged, hself, fun a ha => (mem_mergeNonEmptyActors_iff r0 actors a).mpr (.inl ha)⟩
      · have hm' : (c0, r0) ∈ updated :=
          List.mem_map.mpr ⟨(c0, r0), hm0, by simp [hc]⟩
        exact ⟨r0, find?_eq_some_of_mem_nodup (f := Prod.fst) hnd' hm', fun _ ha => ha⟩
    · intro c0 r1 a hm1 ha1
      obtain ⟨⟨qc, qr⟩, hqMem, hqEq⟩ := List.mem_map.mp hm1
      by_cases hqc : (qc == cid0) = true
      · simp only [hqc, ↓reduceIte, Prod.mk.injEq] at hqEq
        obtain ⟨rfl, rfl⟩ := hqEq
        rcases (mem_mergeNonEmptyActors_iff existing actors a).mp ha1 with hEx | hAct
        · exact .inl ⟨existing, hpMem, hEx⟩
        · exact .inr ⟨rfl, hAct⟩
      · simp only [hqc, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hqEq
        obtain ⟨rfl, rfl⟩ := hqEq
        exact .inl ⟨qr, hqMem, ha1⟩

theorem lookupLedgerAuthors_extend_bound
    {l1 l2 : RepoLedger} {targetCids : List ChangeId} {candActors : List ActorId}
    {occ : OccurrenceKey} {extra1 extra2 : List ChangeRecord} {a : ActorId}
    (hL : ∀ c0 r1 a0, (c0, r1) ∈ l2.changeAuthors → a0 ∈ r1.toList →
      (∃ r0, (c0, r0) ∈ l1.changeAuthors ∧ a0 ∈ r0.toList) ∨
      (c0 ∈ targetCids ∧ a0 ∈ candActors))
    (hE : ∀ c2 ∈ extra2, ∀ a0 ∈ c2.authorsAndFixers.toList,
      (∃ c1 ∈ extra1, c1.changeId = c2.changeId ∧ a0 ∈ c1.authorsAndFixers.toList) ∨
      (∃ r0, (c2.changeId, r0) ∈ l1.changeAuthors ∧ a0 ∈ r0.toList) ∨
      (c2.changeId ∈ targetCids ∧ a0 ∈ candActors))
    (ha : a ∈ lookupLedgerAuthors l2 occ extra2) :
    a ∈ lookupLedgerAuthors l1 occ extra1 ∨
    (occ.changes.toList.any (fun cid => targetCids.contains cid) = true ∧ a ∈ candActors) := by
  rw [mem_lookupLedgerAuthors_iff] at ha
  rcases ha with ⟨p, hpMem, hpOcc, haIn⟩ | ⟨c2, hc2Mem, hc2Occ, haIn⟩
  · rcases hL p.1 p.2 a hpMem haIn with ⟨r0, hr0Mem, ha0⟩ | ⟨hInT, hInC⟩
    · left
      rw [mem_lookupLedgerAuthors_iff]
      exact .inl ⟨(p.1, r0), hr0Mem, hpOcc, ha0⟩
    · right
      refine ⟨List.any_eq_true.mpr ⟨p.1, ?_, (list_contains_eq_true_iff _ _).mpr hInT⟩, hInC⟩
      exact (nel_contains_iff_mem _ _).mp hpOcc
  · rcases hE c2 hc2Mem a haIn with ⟨c1, hc1Mem, hcEq, ha0⟩ | ⟨r0, hr0Mem, ha0⟩ | ⟨hInT, hInC⟩
    · left
      rw [mem_lookupLedgerAuthors_iff]
      exact .inr ⟨c1, hc1Mem, by rw [hcEq]; exact hc2Occ, ha0⟩
    · left
      rw [mem_lookupLedgerAuthors_iff]
      exact .inl ⟨(c2.changeId, r0), hr0Mem, hc2Occ, ha0⟩
    · right
      refine ⟨List.any_eq_true.mpr ⟨c2.changeId, ?_, (list_contains_eq_true_iff _ _).mpr hInT⟩, hInC⟩
      exact (nel_contains_iff_mem _ _).mp hc2Occ

theorem validateActorsCompat_extract
    {s : KernelState} {targetCids : List ChangeId} {candActors : List ActorId}
    {extra? : Option (BranchRunState × List PersistedClosureProposal)}
    (hcompat : validateActorsCompatibleWithExistingCertifiers s targetCids candActors extra? = .ok ()) :
    let occHits : OccurrenceKey → Bool := fun occ => occ.changes.toList.any (fun cid => targetCids.contains cid)
    let allDefects := s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)
    let activeAndEjectedDefs :=
      s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)
    let srcSeenOccHits : DefectSource → Bool := fun src =>
      s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits
    (∀ d ∈ allDefects, checkDefectCertifiersCompatibility occHits candActors d = .ok ()) ∧
    (∀ br ∈ s.branchRuns, checkBranchRunCertifiersCompatibility occHits activeAndEjectedDefs srcSeenOccHits candActors br = .ok ()) ∧
    (∀ brEx extras, extra? = some (brEx, extras) →
      checkProposalListCertifiersCompatibility occHits activeAndEjectedDefs srcSeenOccHits candActors brEx extras = .ok ()) ∧
    (∀ r ∈ s.ledger.sm1, checkSM1CertifiersCompatibility occHits allDefects activeAndEjectedDefs candActors r = .ok ()) := by
  unfold validateActorsCompatibleWithExistingCertifiers at hcompat
  dsimp only at hcompat
  split at hcompat
  · cases hcompat
  · rename_i hDef
    split at hcompat
    · cases hcompat
    · rename_i hBr
      split at hcompat
      · cases hcompat
      · rename_i hEx
        refine ⟨forall_of_allExcept_ok hDef, forall_of_allExcept_ok hBr, ?_, forall_of_allExcept_ok hcompat⟩
        intro brEx extras heq
        rw [heq] at hEx
        exact hEx

theorem checkSM1CertifiersCompat_extract
    {occHits : OccurrenceKey → Bool} {allDefects activeAndEjectedDefs : List ChangeDefect}
    {candActors : List ActorId} {r : SM1Record}
    (hcr : checkSM1CertifiersCompatibility occHits allDefects activeAndEjectedDefs candActors r = .ok ()) :
    let sourceHit : Bool :=
      r.seenOccurrences.toList.any occHits ||
      activeAndEjectedDefs.any (fun d => d.source == r.source && occHits d.attributedChanges)
    (∀ bounds cert originOcc, r.state = .deferredActive bounds cert originOcc →
      (sourceHit || occHits originOcc) = true → checkCertifierAgainstActors candActors cert false = .ok ()) ∧
    (∀ forms cert sha, r.state = .eliminatedUpstream forms cert sha →
      sourceHit = true →
      checkCertifierAgainstActors candActors cert true = .ok ()) ∧
    (∀ acc rat, r.state = .ownerAcceptedRisk acc rat →
      (sourceHit = true ∨ ∃ d ∈ allDefects, (d.source == r.source) = true ∧ occHits d.attributedChanges = true ∧
        ∃ s a r0, d.systemicClosure = some (.ownerAcceptedRisk s a r0) ∧ (a.actor == acc.actor) = true) →
      checkCertifierAgainstActors candActors acc false = .ok ()) ∧
    (∀ priorAcc reop rat, r.state = .reopenedByOwner priorAcc reop rat →
      ((sourceHit = true ∨ ∃ d ∈ allDefects, (d.source == r.source) = true ∧ occHits d.attributedChanges = true ∧
          ∃ s a r0, d.systemicClosure = some (.ownerAcceptedRisk s a r0) ∧ (a.actor == priorAcc.actor) = true) →
        checkCertifierAgainstActors candActors priorAcc false = .ok ()) ∧
      ((sourceHit = true ∨ ∃ d ∈ allDefects, (d.source == r.source) = true ∧ occHits d.attributedChanges = true ∧
          ∃ s a r0, d.systemicClosure = some (.ownerAcceptedRisk s a r0) ∧
            (a.actor == priorAcc.actor || a.actor == reop.actor) = true) →
        checkCertifierAgainstActors candActors reop false = .ok ())) ∧
    (∀ wm, r.watermark = some wm →
      (sourceHit = true ∨ ∃ d ∈ allDefects, (d.source == r.source) = true ∧ occHits d.attributedChanges = true ∧
        ((∃ s a r0, d.systemicClosure = some (.ownerAcceptedRisk s a r0) ∧ (a.actor == wm.acknowledgedBy.actor) = true) ∨
         (∃ s f c l, d.systemicClosure = some (.eliminatedUpstream s f c l) ∧ (c.actor == wm.acknowledgedBy.actor) = true))) →
      checkCertifierAgainstActors candActors wm.acknowledgedBy false = .ok ()) := by
  unfold checkSM1CertifiersCompatibility at hcr
  dsimp only at hcr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro bounds cert originOcc hst hhit
    rw [hst] at hcr; dsimp only at hcr
    split at hcr
    · cases hcr
    · rename_i hsOk; rw [hhit] at hsOk; simp only [↓reduceIte] at hsOk; exact hsOk
  · intro forms cert sha hst hcond
    rw [hst] at hcr; dsimp only at hcr
    split at hcr
    · cases hcr
    · rename_i hsOk; rw [hcond] at hsOk; simp only [↓reduceIte] at hsOk; exact hsOk
  · intro acc rat hst hdisj
    rw [hst] at hcr; dsimp only at hcr
    split at hcr
    · cases hcr
    · rename_i hsOk
      split at hsOk
      · exact hsOk
      · rename_i hneg
        exfalso; apply hneg
        rw [Bool.or_eq_true]
        rcases hdisj with hsh | ⟨d, hd, hsrc, hhit, s0, a0, r0, hsc, ha⟩
        · exact .inl hsh
        · exact .inr (List.any_eq_true.mpr ⟨d, hd, by simp [hsrc, hhit, hsc, ha]⟩)
  · intro priorAcc reop rat hst
    rw [hst] at hcr; dsimp only at hcr
    split at hcr
    · cases hcr
    · rename_i hsOk
      split at hsOk
      · cases hsOk
      · rename_i hpr
        constructor
        · intro hdisj
          split at hpr
          · exact hpr
          · rename_i hneg; exfalso; apply hneg
            rw [Bool.or_eq_true]
            rcases hdisj with hsh | ⟨d, hd, hsrc, hhit, s0, a0, r0, hsc, ha⟩
            · exact .inl hsh
            · exact .inr (List.any_eq_true.mpr ⟨d, hd, by simp [hsrc, hhit, hsc, ha]⟩)
        · intro hdisj
          split at hsOk
          · exact hsOk
          · rename_i hneg; exfalso; apply hneg
            rw [Bool.or_eq_true]
            rcases hdisj with hsh | ⟨d, hd, hsrc, hhit, s0, a0, r0, hsc, ha⟩
            · exact .inl hsh
            · exact .inr (List.any_eq_true.mpr ⟨d, hd, by simp [hsrc, hhit, hsc, ha]⟩)
  · intro wm hwm hdisj
    split at hcr
    · cases hcr
    · rw [hwm] at hcr; dsimp only at hcr
      split at hcr
      · exact hcr
      · rename_i hneg; exfalso; apply hneg
        rw [Bool.or_eq_true]
        rcases hdisj with hsh | ⟨d, hd, hsrc, hhit, hcl⟩
        · exact .inl hsh
        · right
          refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
          rcases hcl with ⟨s0, a0, r0, hsc, ha⟩ | ⟨s0, f0, c0, l0, hsc, hc⟩
          · simp [hsrc, hhit, hsc, ha]
          · simp [hsrc, hhit, hsc, hc]

theorem checkProposalCompat_extract
    {occHits : OccurrenceKey → Bool} {activeAndEjectedDefs : List ChangeDefect}
    {srcSeenOccHits : DefectSource → Bool} {candActors : List ActorId}
    {b : BranchRunState} {ps : List PersistedClosureProposal} {p : PersistedClosureProposal} {d : ChangeDefect}
    (hPropOk : checkProposalListCertifiersCompatibility occHits activeAndEjectedDefs srcSeenOccHits candActors b ps = .ok ())
    (hp : p ∈ ps)
    (hfd : b.defects.find? (fun x => x.defectId == p.defectId) = some d) :
    (occHits d.attributedChanges ||
      (stagedProposalSourceWide p &&
        (activeAndEjectedDefs.any (fun d2 => d2.source == d.source && occHits d2.attributedChanges) ||
          srcSeenOccHits d.source))) = true →
    checkCertifierAgainstActors candActors p.certifierRecord (stagedProposalForElim p) = .ok () := by
  intro hcond
  have hpOne := forall_of_allExcept_ok hPropOk p hp
  dsimp only at hpOne
  rw [hfd] at hpOne
  dsimp only at hpOne
  have hcond' : (occHits d.attributedChanges ||
      (proposalIsSourceWide p &&
        (activeAndEjectedDefs.any (fun d2 => d2.source == d.source && occHits d2.attributedChanges) ||
          srcSeenOccHits d.source))) = true := hcond
  rw [hcond'] at hpOne
  simp only [↓reduceIte] at hpOne
  exact hpOne

theorem compat_defect_valid
    {l1 l2 : RepoLedger}
    {targetCids : List ChangeId} {candActors : List ActorId}
    {extra1 extra2 : List ChangeRecord} {d : ChangeDefect}
    (hRepo : l2.repo = l1.repo) (hOwn : l2.ownership = l1.ownership) (hSm1 : l2.sm1 = l1.sm1)
    (hAny : ∀ cid, l1.changeAuthors.any (fun p => p.1 == cid) = true →
      l2.changeAuthors.any (fun p => p.1 == cid) = true)
    (hL : ∀ c0 r1 a0, (c0, r1) ∈ l2.changeAuthors → a0 ∈ r1.toList →
      (∃ r0, (c0, r0) ∈ l1.changeAuthors ∧ a0 ∈ r0.toList) ∨
      (c0 ∈ targetCids ∧ a0 ∈ candActors))
    (hE : ∀ c2 ∈ extra2, ∀ a0 ∈ c2.authorsAndFixers.toList,
      (∃ c1 ∈ extra1, c1.changeId = c2.changeId ∧ a0 ∈ c1.authorsAndFixers.toList) ∨
      (∃ r0, (c2.changeId, r0) ∈ l1.changeAuthors ∧ a0 ∈ r0.toList) ∨
      (c2.changeId ∈ targetCids ∧ a0 ∈ candActors))
    (hcompat : checkDefectCertifiersCompatibility
      (fun occ => occ.changes.toList.any (fun cid => targetCids.contains cid)) candActors d = .ok ())
    (hd : defectValid l1 extra1 d) :
    defectValid l2 extra2 d := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hd
  have hBound : ∀ occ a, a ∈ lookupLedgerAuthors l2 occ extra2 →
      a ∈ lookupLedgerAuthors l1 occ extra1 ∨
      (occ.changes.toList.any (fun cid => targetCids.contains cid) = true ∧ a ∈ candActors) :=
    fun _ _ ha => lookupLedgerAuthors_extend_bound hL hE ha
  have hExt : ∀ rec reqOwner forElim ctx,
      validateSnapshotAuthority l1.ownership rec reqOwner (lookupLedgerAuthors l1 d.attributedChanges extra1) forElim ctx = .ok () →
      (d.attributedChanges.changes.toList.any (fun cid => targetCids.contains cid) = true →
        checkCertifierAgainstActors candActors rec forElim = .ok ()) →
      validateSnapshotAuthority l2.ownership rec reqOwner (lookupLedgerAuthors l2 d.attributedChanges extra2) forElim ctx = .ok () := by
    intro rec reqOwner forElim ctx hok hchk
    rw [hOwn]
    apply vsa_extend_compat hok
    intro a ha
    rcases hBound d.attributedChanges a ha with hOld | ⟨hhit, hInC⟩
    · exact .inl hOld
    · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hchk hhit) a hInC)
  refine ⟨by rw [hRepo]; exact hd1, by rw [hSm1]; exact hd2, occInLedger_mono hAny hd3, ?_, ?_⟩
  · intro r app rat attr hic
    obtain ⟨hr, hcov, hattrOcc, hauth⟩ := hd4 r app rat attr hic
    refine ⟨by rw [hRepo]; exact hr, hcov, occInLedger_mono hAny hattrOcc, ?_⟩
    rw [hOwn]
    apply vsa_extend_compat hauth
    intro a ha
    rw [mem_eraseDups_iff, List.mem_append] at ha
    have hChkExc : (d.attributedChanges.changes.toList.any (fun cid => targetCids.contains cid) ||
        attr.changes.toList.any (fun cid => targetCids.contains cid)) = true →
        checkCertifierAgainstActors candActors app false = .ok () := by
      intro hhit
      unfold checkDefectCertifiersCompatibility at hcompat
      simp only [hic, hhit, ↓reduceIte] at hcompat
      cases hchk : checkCertifierAgainstActors candActors app false with
      | error e => rw [hchk] at hcompat; cases hcompat
      | ok _ => rfl
    rcases ha with haD | haA
    · rcases hBound d.attributedChanges a haD with hOld | ⟨hhit, hInC⟩
      · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
      · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hChkExc (by rw [hhit]; rfl)) a hInC)
    · rcases hBound attr a haA with hOld | ⟨hhit, hInC⟩
      · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
      · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hChkExc (by rw [hhit]; simp)) a hInC)
  · intro sc hsc
    obtain ⟨hsrc, hndet, hauth⟩ := hd5 sc hsc
    refine ⟨hsrc, fun sm1Rec hfind => by rw [hSm1] at hfind; exact hndet sm1Rec hfind, ?_⟩
    have hSysChk : d.attributedChanges.changes.toList.any (fun cid => targetCids.contains cid) = true →
        (match sc with
         | .eliminatedUpstream _ _ cert _ => checkCertifierAgainstActors candActors cert true
         | .deferredWithinBounds _ _ cert => checkCertifierAgainstActors candActors cert false
         | .ownerAcceptedRisk _ acc _ => checkCertifierAgainstActors candActors acc false) = .ok () := by
      intro hhit
      unfold checkDefectCertifiersCompatibility at hcompat
      dsimp only at hcompat
      split at hcompat
      · cases hcompat
      · simp only [hhit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsc] at hcompat
        cases sc <;> exact hcompat
    cases sc with
    | eliminatedUpstream _ _ cert _ => exact hExt cert false true _ hauth hSysChk
    | deferredWithinBounds _ _ cert => exact hExt cert false false _ hauth hSysChk
    | ownerAcceptedRisk _ acc _ => exact hExt acc true false _ hauth hSysChk

theorem recordFixerOnChanges_spec
    {ledger : RepoLedger} {fixer : ActorId} {cs : List ChangeRecord}
    (hnd : (ledger.changeAuthors.map (·.1)).Nodup) :
    let res := recordFixerOnChanges ledger fixer cs
    let l' := res.1
    let cs' := res.2
    l'.repo = ledger.repo ∧
    l'.ownership = ledger.ownership ∧
    l'.sm1 = ledger.sm1 ∧
    l'.ejectedDefects = ledger.ejectedDefects ∧
    l'.passedChangeSets = ledger.passedChangeSets ∧
    l'.gateEscapes = ledger.gateEscapes ∧
    (l'.changeAuthors.map (·.1)).Nodup ∧
    cs'.length = cs.length ∧
    cs'.map (·.changeId) = cs.map (·.changeId) ∧
    (∀ c' ∈ cs', c'.repo ∈ cs.map (·.repo) ∧
      ∃ rec, l'.changeAuthors.find? (fun p => p.1 == c'.changeId) = some (c'.changeId, rec) ∧
        ∀ a ∈ c'.authorsAndFixers.toList, rec.contains a = true) ∧
    (∀ c' ∈ cs', c'.authorsAndFixers.contains fixer = true) ∧
    (∀ c0 r0, ledger.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r0) →
      ∃ r1, l'.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r1) ∧
        ∀ a ∈ r0.toList, a ∈ r1.toList) ∧
    (∀ c0 r1 a, (c0, r1) ∈ l'.changeAuthors → a ∈ r1.toList →
      (∃ r0, (c0, r0) ∈ ledger.changeAuthors ∧ a ∈ r0.toList) ∨
      (c0 ∈ cs.map (·.changeId) ∧ (a = fixer ∨ ∃ c ∈ cs, c.changeId = c0 ∧ a ∈ c.authorsAndFixers.toList))) ∧
    (∀ c' ∈ cs', ∀ a ∈ c'.authorsAndFixers.toList,
      (∃ r0, (c'.changeId, r0) ∈ ledger.changeAuthors ∧ a ∈ r0.toList) ∨
      (∃ c ∈ cs, c.changeId = c'.changeId ∧ a ∈ c.authorsAndFixers.toList) ∨
      (c'.changeId ∈ cs.map (·.changeId) ∧ a = fixer)) := by
  induction cs generalizing ledger with
  | nil =>
    unfold recordFixerOnChanges
    dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hnd, rfl, rfl,
      fun _ h => (by cases h), fun _ h => (by cases h),
      fun c0 r0 hf => ⟨r0, hf, fun _ ha => ha⟩,
      fun _ _ _ hm ha => .inl ⟨_, hm, ha⟩,
      fun _ h => (by cases h)⟩
  | cons c rest ih =>
    unfold recordFixerOnChanges
    dsimp only
    let mergedLocal := mergeNonEmptyActors c.authorsAndFixers (NonEmptyList.singleton fixer)
    have hf1 := recordChangeAuthorsInLedger_fields ledger c.changeId mergedLocal
    have hs1 := recordChangeAuthorsInLedger_spec (ledger := ledger) (cid := c.changeId) (actors := mergedLocal) hnd
    let r1 := recordChangeAuthorsInLedger ledger c.changeId mergedLocal
    have hih := ih hs1.1
    obtain ⟨f1, f2, f3, f4, f5, f6, hnd2, hlen2, hids2, hcs2, hfx2, hmono2, hbound2, hcb2⟩ := hih
    refine ⟨f1.trans hf1.1, f2.trans hf1.2.1, f3.trans hf1.2.2.1, f4.trans hf1.2.2.2.1,
      f5.trans hf1.2.2.2.2.1, f6.trans hf1.2.2.2.2.2, hnd2,
      by exact congrArg (· + 1) hlen2,
      by exact congrArg (c.changeId :: ·) hids2, ?_, ?_, ?_, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hInR
      · refine ⟨List.mem_cons_self, ?_⟩
        obtain ⟨rec2, hfind2, hsub2⟩ := hmono2 c.changeId r1.2 hs1.2.1
        exact ⟨rec2, hfind2, fun a ha => (nel_contains_iff_mem _ _).mpr (hsub2 a ha)⟩
      · obtain ⟨hrep, rec2, hfind2, hsub2⟩ := hcs2 c' hInR
        exact ⟨List.mem_cons_of_mem _ hrep, rec2, hfind2, hsub2⟩
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hInR
      · apply (nel_contains_iff_mem _ _).mpr
        apply hs1.2.2.1
        exact (mem_mergeNonEmptyActors_iff _ _ _).mpr (.inr List.mem_cons_self)
      · exact hfx2 c' hInR
    · intro c0 rec0 hf0
      obtain ⟨rec1, hf1', hsub1⟩ := hs1.2.2.2.1 c0 rec0 hf0
      obtain ⟨rec2, hf2', hsub2⟩ := hmono2 c0 rec1 hf1'
      exact ⟨rec2, hf2', fun a ha => hsub2 a (hsub1 a ha)⟩
    · intro c0 rec2 a hm2 ha2
      rcases hbound2 c0 rec2 a hm2 ha2 with ⟨rec1, hm1, ha1⟩ | ⟨hInR, hAct⟩
      · rcases hs1.2.2.2.2 c0 rec1 a hm1 ha1 with ⟨rec0, hm0, ha0⟩ | ⟨rfl, haML⟩
        · exact .inl ⟨rec0, hm0, ha0⟩
        · rcases (mem_mergeNonEmptyActors_iff _ _ _).mp haML with hOldC | hFix
          · exact .inr ⟨List.mem_cons_self, .inr ⟨c, List.mem_cons_self, rfl, hOldC⟩⟩
          · simp only [NonEmptyList.toList, NonEmptyList.singleton, List.mem_singleton] at hFix
            exact .inr ⟨List.mem_cons_self, .inl hFix⟩
      · rcases hAct with rfl | ⟨c2, hc2, hc2Eq, ha2'⟩
        · exact .inr ⟨List.mem_cons_of_mem _ hInR, .inl rfl⟩
        · exact .inr ⟨List.mem_cons_of_mem _ hInR, .inr ⟨c2, List.mem_cons_of_mem _ hc2, hc2Eq, ha2'⟩⟩
    · intro c' hc' a ha'
      rcases List.mem_cons.mp hc' with rfl | hInR
      · have hm1 : (c.changeId, r1.2) ∈ r1.1.changeAuthors := List.mem_of_find?_eq_some hs1.2.1
        rcases hs1.2.2.2.2 c.changeId r1.2 a hm1 ha' with ⟨rec0, hm0, ha0⟩ | ⟨_, haML⟩
        · exact .inl ⟨rec0, hm0, ha0⟩
        · rcases (mem_mergeNonEmptyActors_iff _ _ _).mp haML with hOldC | hFix
          · exact .inr (.inl ⟨c, List.mem_cons_self, rfl, hOldC⟩)
          · simp only [NonEmptyList.toList, NonEmptyList.singleton, List.mem_singleton] at hFix
            exact .inr (.inr ⟨List.mem_cons_self, hFix⟩)
      · rcases hcb2 c' hInR a ha' with ⟨rec1, hm1, ha1⟩ | ⟨c2, hc2, hc2Eq, ha2⟩ | ⟨hInCid, rfl⟩
        · rcases hs1.2.2.2.2 c'.changeId rec1 a hm1 ha1 with ⟨rec0, hm0, ha0⟩ | ⟨hcEq, haML⟩
          · exact .inl ⟨rec0, hm0, ha0⟩
          · rcases (mem_mergeNonEmptyActors_iff _ _ _).mp haML with hOldC | hFix
            · exact .inr (.inl ⟨c, List.mem_cons_self, hcEq.symm, hOldC⟩)
            · simp only [NonEmptyList.toList, NonEmptyList.singleton, List.mem_singleton] at hFix
              exact .inr (.inr ⟨by rw [hcEq]; exact List.mem_cons_self, hFix⟩)
        · exact .inr (.inl ⟨c2, List.mem_cons_of_mem _ hc2, hc2Eq, ha2⟩)
        · exact .inr (.inr ⟨List.mem_cons_of_mem _ hInCid, rfl⟩)

theorem coreInv_of_changeAuthors_extend_br
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {led' : RepoLedger} {cs' : List ChangeRecord}
    {targetCids : List ChangeId} {candActors : List ActorId}
    {extra? : Option (BranchRunState × List PersistedClosureProposal)}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (f1 : led'.repo = s.ledger.repo) (f2 : led'.ownership = s.ledger.ownership)
    (f3 : led'.sm1 = s.ledger.sm1) (f4 : led'.ejectedDefects = s.ledger.ejectedDefects)
    (f5 : led'.passedChangeSets = s.ledger.passedChangeSets) (f6 : led'.gateEscapes = s.ledger.gateEscapes)
    (hnd' : (led'.changeAuthors.map (·.1)).Nodup)
    (hNe : cs' ≠ [])
    (hids' : cs'.map (·.changeId) = br.changes.map (·.changeId))
    (hcs' : ∀ c' ∈ cs', c'.repo = s.ledger.repo ∧
      ∃ rec, led'.changeAuthors.find? (fun p => p.1 == c'.changeId) = some (c'.changeId, rec) ∧
        ∀ a ∈ c'.authorsAndFixers.toList, rec.contains a = true)
    (hmono' : ∀ c0 r0, s.ledger.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r0) →
      ∃ r1, led'.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r1) ∧
        ∀ a ∈ r0.toList, a ∈ r1.toList)
    (hLBound : ∀ c0 r1 a0, (c0, r1) ∈ led'.changeAuthors → a0 ∈ r1.toList →
      (∃ r0, (c0, r0) ∈ s.ledger.changeAuthors ∧ a0 ∈ r0.toList) ∨
      (c0 ∈ targetCids ∧ a0 ∈ candActors))
    (hCBound : ∀ c' ∈ cs', ∀ a0 ∈ c'.authorsAndFixers.toList,
      (∃ c1 ∈ br.changes ++ br.ejectedChanges, c1.changeId = c'.changeId ∧ a0 ∈ c1.authorsAndFixers.toList) ∨
      (∃ r0, (c'.changeId, r0) ∈ s.ledger.changeAuthors ∧ a0 ∈ r0.toList) ∨
      (c'.changeId ∈ targetCids ∧ a0 ∈ candActors))
    (hcompat : validateActorsCompatibleWithExistingCertifiers s targetCids candActors extra? = .ok ()) :
    CoreInv ownership { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns { br with changes := cs' } } := by
  let br' : BranchRunState := { br with changes := cs' }
  let s' : KernelState := { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' }
  have hbb : br'.branch.branch = br.branch.branch := rfl
  have hAnyMono : ∀ cid, s.ledger.changeAuthors.any (fun p => p.1 == cid) = true →
      led'.changeAuthors.any (fun p => p.1 == cid) = true := by
    intro cid h
    obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp h
    have hcEq : p.1 = cid := beq_iff_eq.mp hpc
    have hf0 : s.ledger.changeAuthors.find? (fun q => q.1 == cid) = some (cid, p.2) := by
      rw [← hcEq]; exact find?_eq_some_of_mem_nodup (f := Prod.fst) hInv.changeAuthorKeysNodup hp
    obtain ⟨r1, hf1', _⟩ := hmono' cid p.2 hf0
    exact List.any_eq_true.mpr ⟨(cid, r1), List.mem_of_find?_eq_some hf1', beq_self_eq_true _⟩
  have hEBound : ∀ b ∈ s.branchRuns, ∀ c2 ∈ ((if b.branch.branch == br.branch.branch then br' else b).changes ++
      (if b.branch.branch == br.branch.branch then br' else b).ejectedChanges),
      ∀ a0 ∈ c2.authorsAndFixers.toList,
        (∃ c1 ∈ b.changes ++ b.ejectedChanges, c1.changeId = c2.changeId ∧ a0 ∈ c1.authorsAndFixers.toList) ∨
        (∃ r0, (c2.changeId, r0) ∈ s.ledger.changeAuthors ∧ a0 ∈ r0.toList) ∨
        (c2.changeId ∈ targetCids ∧ a0 ∈ candActors) := by
    intro b hb c2 hc2 a0 ha0
    by_cases hxb : (b.branch.branch == br.branch.branch) = true
    · have hEq : b = br := mem_eq_of_map_nodup hInv.branchNamesNodup hb hbr (beq_iff_eq.mp hxb)
      subst hEq
      simp only [hxb, ↓reduceIte, br'] at hc2
      rcases List.mem_append.mp hc2 with hInNew | hInEj
      · exact hCBound c2 hInNew a0 ha0
      · exact .inl ⟨c2, List.mem_append_right _ hInEj, rfl, ha0⟩
    · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hc2
      exact .inl ⟨c2, hc2, rfl, ha0⟩
  obtain ⟨hCDef, hCBr, _, hCSM1⟩ := validateActorsCompat_extract hcompat
  let occHits : OccurrenceKey → Bool := fun occ => occ.changes.toList.any (fun cid => targetCids.contains cid)
  have hDefAuthorsBound : ∀ src pred a,
      a ∈ defectsAuthorsForSource (takeSnapshot s') led' src pred →
      a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred ∨
      ((s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)).any
        (fun d => d.source == src && occHits d.attributedChanges && pred d) = true ∧ a ∈ candActors) := by
    intro src pred a ha
    unfold defectsAuthorsForSource takeSnapshot at ha
    rw [mem_eraseDups_iff, List.mem_append] at ha
    rcases ha with hEj | hBr
    · rw [f4, List.mem_flatMap] at hEj
      obtain ⟨d, hdF, haD⟩ := hEj
      rw [List.mem_filter] at hdF
      rcases lookupLedgerAuthors_extend_bound hLBound (fun _ h => (by cases h)) haD with hOld | ⟨hhit, hInC⟩
      · left
        unfold defectsAuthorsForSource takeSnapshot
        rw [mem_eraseDups_iff, List.mem_append]
        exact .inl (List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, hOld⟩)
      · right
        refine ⟨List.any_eq_true.mpr ⟨d, List.mem_append_left _ hdF.1, ?_⟩, hInC⟩
        have h12 := (Bool.and_eq_true _ _).mp hdF.2
        have hh' : occHits d.attributedChanges = true := hhit
        simp only [h12.1, h12.2, hh', Bool.and_self]
    · rw [List.mem_flatMap] at hBr
      obtain ⟨b', hb'In, hd⟩ := hBr
      have hUp : s'.branchRuns = s.branchRuns.map (fun b => if b.branch.branch == br.branch.branch then br' else b) :=
        upsertBranchRun_replace_map hbr hbb
      rw [hUp] at hb'In
      obtain ⟨b, hbOld, rfl⟩ := List.mem_map.mp hb'In
      have hDefsEq : (if b.branch.branch == br.branch.branch then br' else b).defects = b.defects := by
        by_cases hxb : (b.branch.branch == br.branch.branch) = true
        · have := mem_eq_of_map_nodup hInv.branchNamesNodup hbOld hbr (beq_iff_eq.mp hxb)
          subst this; simp [br']
        · simp [hxb]
      rw [hDefsEq, List.mem_flatMap] at hd
      obtain ⟨d, hdF, haD⟩ := hd
      rw [List.mem_filter] at hdF
      rcases lookupLedgerAuthors_extend_bound hLBound (hEBound b hbOld) haD with hOld | ⟨hhit, hInC⟩
      · left
        unfold defectsAuthorsForSource takeSnapshot
        rw [mem_eraseDups_iff, List.mem_append]
        exact .inr (List.mem_flatMap.mpr ⟨b, hbOld, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, hOld⟩⟩)
      · right
        refine ⟨List.any_eq_true.mpr ⟨d, List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdF.1⟩), ?_⟩, hInC⟩
        have h12 := (Bool.and_eq_true _ _).mp hdF.2
        have hh' : occHits d.attributedChanges = true := hhit
        simp only [h12.1, h12.2, hh', Bool.and_self]
  have hElimBound : ∀ src sm1? a,
      (sm1? = s.ledger.sm1.find? (fun r => r.source == src)) →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' src sm1? →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1? ∨
      ((((s.ledger.ejectedDefects ++ (s.branchRuns.filter fun b => !b.phase.isTerminal).flatMap (·.defects)).any
          (fun d => d.source == src && occHits d.attributedChanges)) ||
        (s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits)) = true ∧ a ∈ candActors) := by
    intro src sm1? a hsm1Eq ha
    unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
    rw [mem_eraseDups_iff, List.mem_append] at ha
    rcases ha with hActEj | hSeen
    · rw [mem_eraseDups_iff, List.mem_append] at hActEj
      rcases hActEj with hAct | hEj
      · rw [List.mem_flatMap] at hAct
        obtain ⟨b', hb'F, hd⟩ := hAct
        rw [List.mem_filter] at hb'F
        have hUp : s'.branchRuns = s.branchRuns.map (fun b => if b.branch.branch == br.branch.branch then br' else b) :=
          upsertBranchRun_replace_map hbr hbb
        rw [hUp] at hb'F
        obtain ⟨b, hbOld, rfl⟩ := List.mem_map.mp hb'F.1
        have hPhEq : (if b.branch.branch == br.branch.branch then br' else b).phase = b.phase := by
          by_cases hxb : (b.branch.branch == br.branch.branch) = true
          · have := mem_eq_of_map_nodup hInv.branchNamesNodup hbOld hbr (beq_iff_eq.mp hxb)
            subst this; simp [br']
          · simp [hxb]
        have hDefsEq : (if b.branch.branch == br.branch.branch then br' else b).defects = b.defects := by
          by_cases hxb : (b.branch.branch == br.branch.branch) = true
          · have := mem_eq_of_map_nodup hInv.branchNamesNodup hbOld hbr (beq_iff_eq.mp hxb)
            subst this; simp [br']
          · simp [hxb]
        rw [hPhEq] at hb'F
        rw [hDefsEq, List.mem_flatMap] at hd
        obtain ⟨d, hdF, haD⟩ := hd
        rw [List.mem_filter] at hdF
        rcases lookupLedgerAuthors_extend_bound hLBound (hEBound b hbOld) haD with hOld | ⟨hhit, hInC⟩
        · left
          unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
          rw [mem_eraseDups_iff, List.mem_append]
          left; rw [mem_eraseDups_iff, List.mem_append]; left
          exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbOld, hb'F.2⟩,
            List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, hOld⟩⟩
        · right
          refine ⟨?_, hInC⟩
          rw [Bool.or_eq_true]; left
          refine List.any_eq_true.mpr ⟨d, List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbOld, hb'F.2⟩, hdF.1⟩), ?_⟩
          have hh' : occHits d.attributedChanges = true := hhit
          simp only [hdF.2, hh', Bool.and_self]
      · rw [f4, List.mem_flatMap] at hEj
        obtain ⟨d, hdF, haD⟩ := hEj
        rw [List.mem_filter] at hdF
        rcases lookupLedgerAuthors_extend_bound hLBound (fun _ h => (by cases h)) haD with hOld | ⟨hhit, hInC⟩
        · left
          unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
          rw [mem_eraseDups_iff, List.mem_append]
          left; rw [mem_eraseDups_iff, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, hOld⟩
        · right
          refine ⟨?_, hInC⟩
          rw [Bool.or_eq_true]; left
          refine List.any_eq_true.mpr ⟨d, List.mem_append_left _ hdF.1, ?_⟩
          have hh' : occHits d.attributedChanges = true := hhit
          simp only [hdF.2, hh', Bool.and_self]
    · cases hsm : sm1? with
      | none => rw [hsm] at hSeen; cases hSeen
      | some r =>
        rw [hsm] at hSeen hsm1Eq
        rw [List.mem_flatMap] at hSeen
        obtain ⟨occ, hocc, haO⟩ := hSeen
        rcases lookupLedgerAuthors_extend_bound (extra1 := []) hLBound (fun _ h => (by cases h)) haO with hOld | ⟨hhit, hInC⟩
        · left
          unfold eliminationAuthorsForSourceInSnapshot
          rw [mem_eraseDups_iff, List.mem_append]
          right
          exact List.mem_flatMap.mpr ⟨occ, hocc, hOld⟩
        · right
          have hrMem := List.mem_of_find?_eq_some hsm1Eq.symm
          have hrSrc : (r.source == src) = true := List.find?_some (p := fun x : SM1Record => x.source == src) hsm1Eq.symm
          refine ⟨?_, hInC⟩
          rw [Bool.or_eq_true]; right
          refine List.any_eq_true.mpr ⟨r, hrMem, ?_⟩
          simp only [hrSrc, Bool.true_and]
          exact List.any_eq_true.mpr ⟨occ, hocc, hhit⟩
  exact
    { repoEq := f1.trans hInv.repoEq
      ownershipEq := f2.trans hInv.ownershipEq
      branchNamesNodup := by rw [upsertBranchRun_map_branch_replace hbr hbb]; exact hInv.branchNamesNodup
      runIdsNodup := nodup_map_runId_upsertBranchRun hbr hInv.branchNamesNodup hInv.runIdsNodup hbb rfl
      nonTerminalChangesNodup := by
        apply nonTerminalChanges_nodup_upsertBranchRun hbr hInv.branchNamesNodup hInv.nonTerminalChangesNodup hbb
          (fun h => h) (fun cid h => by rw [show br'.changes.map (·.changeId) = br.changes.map (·.changeId) from hids'] at h; exact h)
        intro hnt
        have hmem : br ∈ s.branchRuns.filter fun b => !b.phase.isTerminal :=
          List.mem_filter.mpr ⟨hbr, by change (!br.phase.isTerminal) = true; rw [show br.phase = br'.phase from rfl, hnt]; rfl⟩
        have hndBr := nodup_of_mem_flatMap hInv.nonTerminalChangesNodup hmem
        change (cs'.map (·.changeId)).Nodup
        rw [hids']
        exact hndBr
      changeAuthorKeysNodup := hnd'
      sm1SourcesNodup := by rw [f3]; exact hInv.sm1SourcesNodup
      defectIdsNodup := by
        rw [f4]
        exact defectIds_nodup_upsertBranchRun_same_defects hbr hInv.branchNamesNodup hInv.defectIdsNodup hbb rfl
      sm1Valid := by
        intro r hr
        rw [f3] at hr
        obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
        obtain ⟨hcDef, hcElim, hcAcc, hcReop, hcWm⟩ := checkSM1CertifiersCompat_extract (hCSM1 r hr)
        have hfindR : some r = s.ledger.sm1.find? (fun x => x.source == r.source) :=
          (find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hr).symm
        have hSrcHitOfOr :
            (((s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)).any
                (fun d => d.source == r.source && occHits d.attributedChanges)) ||
              (s.ledger.sm1.any fun r0 => r0.source == r.source && r0.seenOccurrences.toList.any occHits)) = true →
            (r.seenOccurrences.toList.any occHits ||
              (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)).any
                (fun d => d.source == r.source && occHits d.attributedChanges)) = true := by
          intro hOr
          rw [Bool.or_eq_true] at hOr ⊢
          rcases hOr with hD | hS
          · exact .inr hD
          · left
            obtain ⟨r0, hr0, h0⟩ := List.any_eq_true.mp hS
            have h0p := (Bool.and_eq_true _ _).mp h0
            have heq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr0 hr (beq_iff_eq.mp h0p.1)
            subst heq; exact h0p.2
        refine ⟨by rw [f1]; exact r1, fun occ hocc => occInLedger_mono hAnyMono (r2 occ hocc), ?_, ?_⟩
        · cases hst : r.state with
          | defectDetected => trivial
          | deferredExpired _ trig =>
            rw [hst] at r3
            exact triggerOccInLedger_mono hAnyMono r3
          | eliminationFalsified _ focc => rw [hst] at r3; exact occInLedger_mono hAnyMono r3
          | deferredActive bounds cert originOcc =>
            rw [hst] at r3
            refine ⟨r3.1, r3.2.1, r3.2.2.1, ?_⟩
            change validateSnapshotAuthority led'.ownership cert false
              (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r)) false _ = .ok ()
            rw [f2]
            apply vsa_extend_compat r3.2.2.2
            intro a ha
            rcases hElimBound r.source (some r) a hfindR ha with hOld | ⟨hOr, hInC⟩
            · exact .inl hOld
            · right
              have hCond := hSrcHitOfOr hOr
              exact (checkCertifierAgainstActors_ok_iff _ _ _).mp
                (hcDef bounds cert originOcc hst (by rw [hCond]; rfl)) a hInC
          | eliminatedUpstream forms cert sha =>
            rw [hst] at r3
            change validateSnapshotAuthority led'.ownership cert false
              (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r)) true _ = .ok ()
            rw [f2]
            apply vsa_extend_compat r3
            intro a ha
            rcases hElimBound r.source (some r) a hfindR ha with hOld | ⟨hOr, hInC⟩
            · exact .inl hOld
            · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hcElim forms cert sha hst (hSrcHitOfOr hOr)) a hInC)
          | ownerAcceptedRisk acc rat =>
            rw [hst] at r3
            change validateSnapshotAuthority led'.ownership acc true
              (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r) ++
                defectsAuthorsForSource (takeSnapshot s') led' r.source _).eraseDups false _ = .ok ()
            rw [f2]
            apply vsa_extend_compat r3
            intro a ha
            rw [mem_eraseDups_iff, List.mem_append] at ha
            rcases ha with haS | haD
            · rcases hElimBound r.source (some r) a hfindR haS with hOld | ⟨hOr, hInC⟩
              · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
              · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hcAcc acc rat hst (.inl (hSrcHitOfOr hOr))) a hInC)
            · rcases hDefAuthorsBound r.source _ a haD with hOld | ⟨hAnyD, hInC⟩
              · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
              · right
                obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hAnyD
                have h1 := (Bool.and_eq_true _ _).mp hdp
                have h2 := (Bool.and_eq_true _ _).mp h1.1
                have hsc : ∃ s0 a0 r0, d.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) ∧ (a0.actor == acc.actor) = true := by
                  cases hc : d.systemicClosure with
                  | none => rw [hc] at h1; cases h1.2
                  | some sc =>
                    rw [hc] at h1
                    cases sc with
                    | ownerAcceptedRisk s0 a0 r0 => exact ⟨s0, a0, r0, rfl, h1.2⟩
                    | eliminatedUpstream _ _ _ _ => cases h1.2
                    | deferredWithinBounds _ _ _ => cases h1.2
                exact (checkCertifierAgainstActors_ok_iff _ _ _).mp (hcAcc acc rat hst (.inr ⟨d, hd, h2.1, h2.2, hsc⟩)) a hInC
          | reopenedByOwner priorAcc reop rat =>
            rw [hst] at r3
            obtain ⟨hPr, hRe⟩ := hcReop priorAcc reop rat hst
            constructor
            · change validateSnapshotAuthority led'.ownership priorAcc true
                (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r) ++
                  defectsAuthorsForSource (takeSnapshot s') led' r.source _).eraseDups false _ = .ok ()
              rw [f2]
              apply vsa_extend_compat r3.1
              intro a ha
              rw [mem_eraseDups_iff, List.mem_append] at ha
              rcases ha with haS | haD
              · rcases hElimBound r.source (some r) a hfindR haS with hOld | ⟨hOr, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hPr (.inl (hSrcHitOfOr hOr))) a hInC)
              · rcases hDefAuthorsBound r.source _ a haD with hOld | ⟨hAnyD, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
                · right
                  obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hAnyD
                  have h1 := (Bool.and_eq_true _ _).mp hdp
                  have h2 := (Bool.and_eq_true _ _).mp h1.1
                  have hsc : ∃ s0 a0 r0, d.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) ∧ (a0.actor == priorAcc.actor) = true := by
                    cases hc : d.systemicClosure with
                    | none => rw [hc] at h1; cases h1.2
                    | some sc =>
                      rw [hc] at h1
                      cases sc with
                      | ownerAcceptedRisk s0 a0 r0 => exact ⟨s0, a0, r0, rfl, h1.2⟩
                      | eliminatedUpstream _ _ _ _ => cases h1.2
                      | deferredWithinBounds _ _ _ => cases h1.2
                  exact (checkCertifierAgainstActors_ok_iff _ _ _).mp (hPr (.inr ⟨d, hd, h2.1, h2.2, hsc⟩)) a hInC
            · change validateSnapshotAuthority led'.ownership reop true
                (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r) ++
                  defectsAuthorsForSource (takeSnapshot s') led' r.source _).eraseDups false _ = .ok ()
              rw [f2]
              apply vsa_extend_compat r3.2
              intro a ha
              rw [mem_eraseDups_iff, List.mem_append] at ha
              rcases ha with haS | haD
              · rcases hElimBound r.source (some r) a hfindR haS with hOld | ⟨hOr, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hRe (.inl (hSrcHitOfOr hOr))) a hInC)
              · rcases hDefAuthorsBound r.source _ a haD with hOld | ⟨hAnyD, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
                · right
                  obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hAnyD
                  have h1 := (Bool.and_eq_true _ _).mp hdp
                  have h2 := (Bool.and_eq_true _ _).mp h1.1
                  have hsc : ∃ s0 a0 r0, d.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) ∧
                      (a0.actor == priorAcc.actor || a0.actor == reop.actor) = true := by
                    cases hc : d.systemicClosure with
                    | none => rw [hc] at h1; cases h1.2
                    | some sc =>
                      rw [hc] at h1
                      cases sc with
                      | ownerAcceptedRisk s0 a0 r0 => exact ⟨s0, a0, r0, rfl, h1.2⟩
                      | eliminatedUpstream _ _ _ _ => cases h1.2
                      | deferredWithinBounds _ _ _ => cases h1.2
                  exact (checkCertifierAgainstActors_ok_iff _ _ _).mp (hRe (.inr ⟨d, hd, h2.1, h2.2, hsc⟩)) a hInC
        · intro wm hwm
          obtain ⟨w1, w2, w3⟩ := r4 wm hwm
          refine ⟨w1, w2, ?_⟩
          change validateSnapshotAuthority led'.ownership wm.acknowledgedBy true
            (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r) ++
              defectsAuthorsForSource (takeSnapshot s') led' r.source _).eraseDups false _ = .ok ()
          rw [f2]
          apply vsa_extend_compat w3
          intro a ha
          rw [mem_eraseDups_iff, List.mem_append] at ha
          rcases ha with haS | haD
          · rcases hElimBound r.source (some r) a hfindR haS with hOld | ⟨hOr, hInC⟩
            · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
            · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hcWm wm hwm (.inl (hSrcHitOfOr hOr))) a hInC)
          · rcases hDefAuthorsBound r.source _ a haD with hOld | ⟨hAnyD, hInC⟩
            · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
            · right
              obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hAnyD
              have h1 := (Bool.and_eq_true _ _).mp hdp
              have h2 := (Bool.and_eq_true _ _).mp h1.1
              have hsc : (∃ s0 a0 r0, d.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) ∧ (a0.actor == wm.acknowledgedBy.actor) = true) ∨
                  (∃ s0 f0 c0 l0, d.systemicClosure = some (.eliminatedUpstream s0 f0 c0 l0) ∧ (c0.actor == wm.acknowledgedBy.actor) = true) := by
                cases hc : d.systemicClosure with
                | none => rw [hc] at h1; cases h1.2
                | some sc =>
                  rw [hc] at h1
                  cases sc with
                  | ownerAcceptedRisk s0 a0 r0 => exact .inl ⟨s0, a0, r0, rfl, h1.2⟩
                  | eliminatedUpstream s0 f0 c0 l0 => exact .inr ⟨s0, f0, c0, l0, rfl, h1.2⟩
                  | deferredWithinBounds _ _ _ => cases h1.2
              exact (checkCertifierAgainstActors_ok_iff _ _ _).mp (hcWm wm hwm (.inr ⟨d, hd, h2.1, h2.2, hsc⟩)) a hInC
      ejectedDefectsValid := by
        intro d hd
        rw [f4] at hd
        exact compat_defect_valid f1 f2 f3 hAnyMono hLBound (fun _ h => (by cases h))
          (hCDef d (List.mem_append_left _ hd)) (hInv.ejectedDefectsValid d hd)
      branchRunsValid := by
        intro b' hb'
        have hUp : s'.branchRuns = s.branchRuns.map (fun b => if b.branch.branch == br.branch.branch then br' else b) :=
          upsertBranchRun_replace_map hbr hbb
        rw [hUp] at hb'
        obtain ⟨b, hbOld, rfl⟩ := List.mem_map.mp hb'
        have hcb := hCBr b hbOld
        unfold checkBranchRunCertifiersCompatibility at hcb
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hbOld
        by_cases hxb : (b.branch.branch == br.branch.branch) = true
        · have hEq : b = br := mem_eq_of_map_nodup hInv.branchNamesNodup hbOld hbr (beq_iff_eq.mp hxb)
          subst hEq
          simp only [hxb, ↓reduceIte]
          refine ⟨hNe,
                  fun cid hc => hAnyMono cid (b2 cid hc),
                  fun pol hp => by rw [f1]; exact b3 pol hp,
                  ?_, ?_,
                  fun k hk => by rw [f1]; exact b6 k hk, ?_, ?_, b9,
                  fun hreq => by obtain ⟨sn, ha⟩ := b10 hreq; exact ⟨sn, fun d hd => ⟨(ha d hd).1, by rw [f3]; exact (ha d hd).2⟩⟩,
                  b11⟩
          · intro c hc
            rcases List.mem_append.mp hc with hInC | hInEj
            · obtain ⟨hrep, rec, hf, hmem⟩ := hcs' c hInC
              exact ⟨by rw [f1]; exact hrep, rec, hf, hmem⟩
            · obtain ⟨hcr, rec0, hf0, hmem0⟩ := b4 c (List.mem_append_right _ hInEj)
              obtain ⟨rec1, hf1', hsub1⟩ := hmono' c.changeId rec0 hf0
              exact ⟨by rw [f1]; exact hcr, rec1, hf1', fun a ha => (nel_contains_iff_mem _ _).mpr (hsub1 a ((nel_contains_iff_mem _ _).mp (hmem0 a ha)))⟩
          · intro d hd
            refine ⟨(b5 d hd).1, compat_defect_valid f1 f2 f3 hAnyMono hLBound ?_
              (hCDef d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hd⟩))) (b5 d hd).2⟩
            intro c2 hc2 a0 ha0
            exact hEBound b hbOld c2 (by simpa [hxb] using hc2) a0 ha0
          · intro p tgt hph
            obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
            refine ⟨by rw [f1]; exact p1, p2, fun src forms ls cert ca hs rem ht => ?_⟩
            have hOld := p3 src forms ls cert ca hs rem ht
            have hfindEq : led'.sm1.find? (fun r => r.source == src) = s.ledger.sm1.find? (fun r => r.source == src) := by rw [f3]
            change validateSnapshotAuthority led'.ownership cert ca.isSome
              (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' src (led'.sm1.find? (fun r => r.source == src))) true _ = .ok ()
            rw [f2, hfindEq]
            apply vsa_extend_compat hOld
            intro a ha
            rcases hElimBound src _ a rfl ha with hInOld | ⟨hOr, hInC⟩
            · exact .inl hInOld
            · right
              split at hcb
              · cases hcb
              · have hph' : b.phase = .awaitingEffect p (.afterVerifyUpstreamCommit src forms ls cert ca hs rem) := by
                  rw [← ht]; exact hph
                rw [hph'] at hcb
                dsimp only at hcb
                have hCond : (b.defects.any (fun d => d.source == src && occHits d.attributedChanges) ||
                    (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)).any
                      (fun d => d.source == src && occHits d.attributedChanges) ||
                    s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits) = true := by
                  rw [Bool.or_eq_true] at hOr
                  rcases hOr with hD | hS
                  · rw [Bool.or_eq_true]; left; rw [Bool.or_eq_true]; exact .inr hD
                  · rw [Bool.or_eq_true]; exact .inr hS
                dsimp only [occHits] at hCond
                rw [hCond] at hcb
                simp only [↓reduceIte] at hcb
                exact (checkCertifierAgainstActors_ok_iff _ _ _).mp hcb a hInC
          · intro hne
            obtain ⟨s1, s2, s3⟩ := b8 hne
            refine ⟨s1, s2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := s3 p hp
            refine ⟨d, hfd, ?_⟩
            have hPropOk : checkProposalListCertifiersCompatibility occHits
                (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
                (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits)
                candActors b b.stagedClosures = .ok () := by
              split at hcb
              · cases hcb
              · rename_i hP; exact hP
            have hpChk := checkProposalCompat_extract hPropOk hp hfd
            have hEb : ∀ c2 ∈ br'.changes ++ br'.ejectedChanges, ∀ a0 ∈ c2.authorsAndFixers.toList,
                (∃ c1 ∈ b.changes ++ b.ejectedChanges, c1.changeId = c2.changeId ∧ a0 ∈ c1.authorsAndFixers.toList) ∨
                (∃ r0, (c2.changeId, r0) ∈ s.ledger.changeAuthors ∧ a0 ∈ r0.toList) ∨
                (c2.changeId ∈ targetCids ∧ a0 ∈ candActors) :=
              fun c2 hc2 a0 ha0 => hEBound b hbOld c2 (by simpa [hxb] using hc2) a0 ha0
            have hfindEq : led'.sm1.find? (fun r => r.source == d.source) = s.ledger.sm1.find? (fun r => r.source == d.source) := by rw [f3]
            change validateSnapshotAuthority led'.ownership p.certifierRecord (stagedProposalReqOwner p)
              (stagedProposalAuthors s' br' d p) (stagedProposalForElim p) _ = .ok ()
            rw [f2]
            apply vsa_extend_compat hauth
            intro a ha
            have hBase : ∀ a0,
                a0 ∈ (if stagedProposalSourceWide p then
                  (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' d.source ++
                    lookupLedgerAuthors led' d.attributedChanges (br'.changes ++ br'.ejectedChanges)).eraseDups
                else lookupLedgerAuthors led' d.attributedChanges (br'.changes ++ br'.ejectedChanges)) →
                a0 ∈ (if stagedProposalSourceWide p then
                  (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger d.source ++
                    lookupLedgerAuthors s.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)).eraseDups
                else lookupLedgerAuthors s.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)) ∨
                authorityConflictsWithAuthor p.certifierRecord (stagedProposalForElim p) a0 = false := by
              intro a0 ha0
              cases hsw : stagedProposalSourceWide p with
              | false =>
                simp only [hsw, Bool.false_eq_true, ↓reduceIte] at ha0 ⊢
                rcases lookupLedgerAuthors_extend_bound hLBound hEb ha0 with hOld | ⟨hhit, hInC⟩
                · exact .inl hOld
                · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                    (hpChk (by have hh' : occHits d.attributedChanges = true := hhit; rw [hh']; rfl)) a0 hInC)
              | true =>
                simp only [hsw, ↓reduceIte] at ha0 ⊢
                rw [mem_eraseDups_iff, List.mem_append] at ha0
                rcases ha0 with haE | haL
                · rw [hfindEq] at haE
                  rcases hElimBound d.source _ a0 rfl haE with hOld | ⟨hOr, hInC⟩
                  · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                  · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                      (hpChk (by rw [hsw, hOr]; simp)) a0 hInC)
                · rcases lookupLedgerAuthors_extend_bound hLBound hEb haL with hOld | ⟨hhit, hInC⟩
                  · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
                  · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                      (hpChk (by have hh' : occHits d.attributedChanges = true := hhit; rw [hh']; rfl)) a0 hInC)
            unfold stagedProposalAuthors at ha ⊢
            cases hfx : p.fixerActor with
            | none => exact hBase a (by simpa [hfx] using ha)
            | some fx =>
              simp only [hfx] at ha ⊢
              rw [mem_eraseDups_iff, List.mem_cons] at ha
              rcases ha with rfl | haRest
              · exact .inl ((mem_eraseDups_iff _ _).mpr List.mem_cons_self)
              · rcases hBase a haRest with hOld | hOk
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_cons_of_mem _ hOld))
                · exact .inr hOk
        · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨b1, fun cid hc => hAnyMono cid (b2 cid hc),
                  fun pol hp => by rw [f1]; exact b3 pol hp,
                  fun c hc => by
                    obtain ⟨hcr, rec0, hf0, hmem0⟩ := b4 c hc
                    obtain ⟨rec1, hf1', hsub1⟩ := hmono' c.changeId rec0 hf0
                    exact ⟨by rw [f1]; exact hcr, rec1, hf1',
                      fun a ha => (nel_contains_iff_mem _ _).mpr (hsub1 a ((nel_contains_iff_mem _ _).mp (hmem0 a ha)))⟩,
                  fun d hd => ⟨(b5 d hd).1, compat_defect_valid f1 f2 f3 hAnyMono hLBound
                    (fun c2 hc2 a0 ha0 => .inl ⟨c2, hc2, rfl, ha0⟩)
                    (hCDef d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hd⟩))) (b5 d hd).2⟩,
                  fun k hk => by rw [f1]; exact b6 k hk, ?_, ?_, b9,
                  fun hreq => by obtain ⟨sn, ha⟩ := b10 hreq; exact ⟨sn, fun d hd => ⟨(ha d hd).1, by rw [f3]; exact (ha d hd).2⟩⟩,
                  b11⟩
          · intro p tgt hph
            obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
            refine ⟨by rw [f1]; exact p1, p2, fun src forms ls cert ca hs rem ht => ?_⟩
            have hOld := p3 src forms ls cert ca hs rem ht
            have hfindEq : led'.sm1.find? (fun r => r.source == src) = s.ledger.sm1.find? (fun r => r.source == src) := by rw [f3]
            change validateSnapshotAuthority led'.ownership cert ca.isSome
              (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' src (led'.sm1.find? (fun r => r.source == src))) true _ = .ok ()
            rw [f2, hfindEq]
            apply vsa_extend_compat hOld
            intro a ha
            rcases hElimBound src _ a rfl ha with hInOld | ⟨hOr, hInC⟩
            · exact .inl hInOld
            · right
              split at hcb
              · cases hcb
              · have hph' : b.phase = .awaitingEffect p (.afterVerifyUpstreamCommit src forms ls cert ca hs rem) := by
                  rw [← ht]; exact hph
                rw [hph'] at hcb
                dsimp only at hcb
                have hCond : (b.defects.any (fun d => d.source == src && occHits d.attributedChanges) ||
                    (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)).any
                      (fun d => d.source == src && occHits d.attributedChanges) ||
                    s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits) = true := by
                  rw [Bool.or_eq_true] at hOr
                  rcases hOr with hD | hS
                  · rw [Bool.or_eq_true]; left; rw [Bool.or_eq_true]; exact .inr hD
                  · rw [Bool.or_eq_true]; exact .inr hS
                dsimp only [occHits] at hCond
                rw [hCond] at hcb
                simp only [↓reduceIte] at hcb
                exact (checkCertifierAgainstActors_ok_iff _ _ _).mp hcb a hInC
          · intro hne
            obtain ⟨s1, s2, s3⟩ := b8 hne
            refine ⟨s1, s2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := s3 p hp
            refine ⟨d, hfd, ?_⟩
            have hPropOk : checkProposalListCertifiersCompatibility occHits
                (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
                (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits)
                candActors b b.stagedClosures = .ok () := by
              split at hcb
              · cases hcb
              · rename_i hP; exact hP
            have hpChk := checkProposalCompat_extract hPropOk hp hfd
            have hfindEq : led'.sm1.find? (fun r => r.source == d.source) = s.ledger.sm1.find? (fun r => r.source == d.source) := by rw [f3]
            change validateSnapshotAuthority led'.ownership p.certifierRecord (stagedProposalReqOwner p)
              (stagedProposalAuthors s' b d p) (stagedProposalForElim p) _ = .ok ()
            rw [f2]
            apply vsa_extend_compat hauth
            intro a ha
            have hBase : ∀ a0,
                a0 ∈ (if stagedProposalSourceWide p then
                  (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' d.source ++
                    lookupLedgerAuthors led' d.attributedChanges (b.changes ++ b.ejectedChanges)).eraseDups
                else lookupLedgerAuthors led' d.attributedChanges (b.changes ++ b.ejectedChanges)) →
                a0 ∈ (if stagedProposalSourceWide p then
                  (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger d.source ++
                    lookupLedgerAuthors s.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)).eraseDups
                else lookupLedgerAuthors s.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)) ∨
                authorityConflictsWithAuthor p.certifierRecord (stagedProposalForElim p) a0 = false := by
              intro a0 ha0
              cases hsw : stagedProposalSourceWide p with
              | false =>
                simp only [hsw, Bool.false_eq_true, ↓reduceIte] at ha0 ⊢
                rcases lookupLedgerAuthors_extend_bound hLBound (fun c2 hc2 a1 ha1 => .inl ⟨c2, hc2, rfl, ha1⟩) ha0 with hOld | ⟨hhit, hInC⟩
                · exact .inl hOld
                · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                    (hpChk (by have hh' : occHits d.attributedChanges = true := hhit; rw [hh']; rfl)) a0 hInC)
              | true =>
                simp only [hsw, ↓reduceIte] at ha0 ⊢
                rw [mem_eraseDups_iff, List.mem_append] at ha0
                rcases ha0 with haE | haL
                · rw [hfindEq] at haE
                  rcases hElimBound d.source _ a0 rfl haE with hOld | ⟨hOr, hInC⟩
                  · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                  · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                      (hpChk (by rw [hsw, hOr]; simp)) a0 hInC)
                · rcases lookupLedgerAuthors_extend_bound hLBound (fun c2 hc2 a1 ha1 => .inl ⟨c2, hc2, rfl, ha1⟩) haL with hOld | ⟨hhit, hInC⟩
                  · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
                  · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                      (hpChk (by have hh' : occHits d.attributedChanges = true := hhit; rw [hh']; rfl)) a0 hInC)
            unfold stagedProposalAuthors at ha ⊢
            cases hfx : p.fixerActor with
            | none => exact hBase a (by simpa [hfx] using ha)
            | some fx =>
              simp only [hfx] at ha ⊢
              rw [mem_eraseDups_iff, List.mem_cons] at ha
              rcases ha with rfl | haRest
              · exact .inl ((mem_eraseDups_iff _ _).mpr List.mem_cons_self)
              · rcases hBase a haRest with hOld | hOk
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_cons_of_mem _ hOld))
                · exact .inr hOk
      escapesValid := fun esc hesc => by
        rw [f6] at hesc
        obtain ⟨e1, e2, e3⟩ := hInv.escapesValid esc hesc
        exact ⟨by rw [f1]; exact e1, by rw [f1]; exact e2, by rw [f5]; exact e3⟩
      pendingAgentSafe := by
        intro b' hb'
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, _⟩
        · exact hInv.pendingAgentSafe br hbr
        · exact hInv.pendingAgentSafe b' hbOld
      prePushSafe := by
        intro b' hb'
        rw [f1]
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, _⟩
        · exact hInv.prePushSafe br hbr
        · exact hInv.prePushSafe b' hbOld
      recheckWF := by
        intro b' hb'
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, _⟩
        · exact hInv.recheckWF br hbr
        · exact hInv.recheckWF b' hbOld
      defectChangesInSeen := by
        intro d hd
        rw [f3]
        rcases List.mem_append.mp hd with hEj | hBr
        · rw [f4] at hEj; exact hInv.defectChangesInSeen d (List.mem_append_left _ hEj)
        · obtain ⟨b', hb'In, hdIn⟩ := List.mem_flatMap.mp hBr
          rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb'In with rfl | ⟨hbOld, _⟩
          · exact hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨br, hbr, hdIn⟩))
          · exact hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b', hbOld, hdIn⟩))
      sm1SeenNodup := by intro r hr; rw [f3] at hr; exact hInv.sm1SeenNodup r hr
      branchChangesNodup := by
        intro b' hb'
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, _⟩
        · have hOld := hInv.branchChangesNodup br hbr
          simp only [List.map_append] at hOld ⊢
          change (cs'.map (·.changeId) ++ br.ejectedChanges.map (·.changeId)).Nodup
          rw [hids']; exact hOld
        · exact hInv.branchChangesNodup b' hbOld
      settledSeqLe := by
        intro b' hb' k hk
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, _⟩
        · exact hInv.settledSeqLe br hbr k hk
        · exact hInv.settledSeqLe b' hbOld k hk
      pendingMetaValid := by
        intro b' hb' p tgt hph
        have hpm : pendingMetaFor s (if b'.branch.branch == br.branch.branch then br else b') p tgt := by
          rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, hne⟩
          · simp only [br', beq_self_eq_true, ↓reduceIte]; exact hInv.pendingMetaValid br hbr p tgt hph
          · have hnb : (b'.branch.branch == br.branch.branch) = false := by
              cases h : (b'.branch.branch == br.branch.branch) with
              | false => rfl
              | true => exact absurd (mem_eq_of_map_nodup hInv.branchNamesNodup hbOld hbr (beq_iff_eq.mp h)) hne
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]; exact hInv.pendingMetaValid b' hbOld p tgt hph
        have hrunEq : (if b'.branch.branch == br.branch.branch then br else b').runId = b'.runId := by
          rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, hne⟩
          · simp [br']
          · have hnb : (b'.branch.branch == br.branch.branch) = false := by
              cases h : (b'.branch.branch == br.branch.branch) with
              | false => rfl
              | true => exact absurd (mem_eq_of_map_nodup hInv.branchNamesNodup hbOld hbr (beq_iff_eq.mp h)) hne
            simp [hnb]
        have hsetEq : (if b'.branch.branch == br.branch.branch then br else b').settledEffects = b'.settledEffects := by
          rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, hne⟩
          · simp [br']
          · have hnb : (b'.branch.branch == br.branch.branch) = false := by
              cases h : (b'.branch.branch == br.branch.branch) with
              | false => rfl
              | true => exact absurd (mem_eq_of_map_nodup hInv.branchNamesNodup hbOld hbr (beq_iff_eq.mp h)) hne
            simp [hnb]
        obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hpm
        refine ⟨pm1, by rw [← hsetEq]; exact pm2, ?_, pm4, fun src forms ls cert ca hs rem ht =>
          ⟨by rw [f1]; exact (pm5 src forms ls cert ca hs rem ht).1,
           by rw [f3]; exact (pm5 src forms ls cert ca hs rem ht).2⟩⟩
        generalize p.command = cmd at pm3 ⊢
        cases cmd <;> simp only [validatePendingEffectCommand, f1, hrunEq] at pm3 ⊢ <;> exact pm3
      custodyValid := by
        intro b' hb'
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb b').mp hb' with rfl | ⟨hbOld, _⟩
        · exact hInv.custodyValid br hbr
        · exact hInv.custodyValid b' hbOld
      escapesOccInLedger := by
        intro esc hesc
        rw [f6] at hesc
        exact occInLedger_mono hAnyMono (hInv.escapesOccInLedger esc hesc) }

theorem coreInv_of_recordFixerOnRun
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState} {fixer : ActorId}
    {extra? : Option (BranchRunState × List PersistedClosureProposal)}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hcompat : validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fixer] extra? = .ok ()) :
    let (led', br') := recordFixerOnRun s.ledger br fixer
    CoreInv ownership { s with ledger := led', branchRuns := upsertBranchRun s.branchRuns br' } := by
  unfold recordFixerOnRun
  have hspec := recordFixerOnChanges_spec (ledger := s.ledger) (fixer := fixer) (cs := br.changes) hInv.changeAuthorKeysNodup
  obtain ⟨f1, f2, f3, f4, f5, f6, hnd', hlen', hids', hcs', _, hmono', hbound', hcb'⟩ := hspec
  have hbrOld := hInv.branchRunsValid br hbr
  refine coreInv_of_changeAuthors_extend_br hInv hbr f1 f2 f3 f4 f5 f6 hnd' ?_ hids' ?_ hmono' ?_ ?_ hcompat
  · intro hnil; apply hbrOld.1; rw [hnil] at hlen'; exact List.eq_nil_of_length_eq_zero hlen'.symm
  · intro c' hc'
    obtain ⟨hrep, rec, hf, hmem⟩ := hcs' c' hc'
    obtain ⟨c0, hc0, hc0r⟩ := List.mem_map.mp hrep
    exact ⟨hc0r ▸ (hbrOld.2.2.2.1 c0 (List.mem_append_left _ hc0)).1, rec, hf, hmem⟩
  · intro c0 r1 a0 hm1 ha1
    rcases hbound' c0 r1 a0 hm1 ha1 with hOld | ⟨hInCid, rfl | ⟨c, hc, hcEq, haC⟩⟩
    · exact .inl hOld
    · exact .inr ⟨hInCid, List.mem_cons_self⟩
    · obtain ⟨_, rec0, hf0, hmem0⟩ := hbrOld.2.2.2.1 c (List.mem_append_left _ hc)
      rw [hcEq] at hf0
      exact .inl ⟨rec0, List.mem_of_find?_eq_some hf0, (nel_contains_iff_mem _ _).mp (hmem0 a0 haC)⟩
  · intro c' hc' a0 ha0
    rcases hcb' c' hc' a0 ha0 with hOldL | ⟨c1, hc1, hc1Eq, ha1⟩ | ⟨hInCid, rfl⟩
    · exact .inr (.inl hOldL)
    · exact .inl ⟨c1, List.mem_append_left _ hc1, hc1Eq, ha1⟩
    · exact .inr (.inr ⟨hInCid, List.mem_cons_self⟩)

theorem coreInv_of_changeAuthors_extend_ledgerOnly
    {ownership : RepoOwnership} {s : KernelState} {led' : RepoLedger}
    {targetCids : List ChangeId} {candActors : List ActorId}
    {extra? : Option (BranchRunState × List PersistedClosureProposal)}
    (hInv : CoreInv ownership s)
    (f1 : led'.repo = s.ledger.repo) (f2 : led'.ownership = s.ledger.ownership)
    (f3 : led'.sm1 = s.ledger.sm1) (f4 : led'.ejectedDefects = s.ledger.ejectedDefects)
    (f5 : led'.passedChangeSets = s.ledger.passedChangeSets) (f6 : led'.gateEscapes = s.ledger.gateEscapes)
    (hnd' : (led'.changeAuthors.map (·.1)).Nodup)
    (hmono' : ∀ c0 r0, s.ledger.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r0) →
      ∃ r1, led'.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r1) ∧
        ∀ a ∈ r0.toList, a ∈ r1.toList)
    (hLBound : ∀ c0 r1 a0, (c0, r1) ∈ led'.changeAuthors → a0 ∈ r1.toList →
      (∃ r0, (c0, r0) ∈ s.ledger.changeAuthors ∧ a0 ∈ r0.toList) ∨
      (c0 ∈ targetCids ∧ a0 ∈ candActors))
    (hcompat : validateActorsCompatibleWithExistingCertifiers s targetCids candActors extra? = .ok ()) :
    CoreInv ownership { s with ledger := led' } := by
  let s' : KernelState := { s with ledger := led' }
  have hAnyMono : ∀ cid, s.ledger.changeAuthors.any (fun p => p.1 == cid) = true →
      led'.changeAuthors.any (fun p => p.1 == cid) = true := by
    intro cid h
    obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp h
    have hcEq : p.1 = cid := beq_iff_eq.mp hpc
    have hf0 : s.ledger.changeAuthors.find? (fun q => q.1 == cid) = some (cid, p.2) := by
      rw [← hcEq]; exact find?_eq_some_of_mem_nodup (f := Prod.fst) hInv.changeAuthorKeysNodup hp
    obtain ⟨r1, hf1', _⟩ := hmono' cid p.2 hf0
    exact List.any_eq_true.mpr ⟨(cid, r1), List.mem_of_find?_eq_some hf1', beq_self_eq_true _⟩
  obtain ⟨hCDef, hCBr, _, hCSM1⟩ := validateActorsCompat_extract hcompat
  let occHits : OccurrenceKey → Bool := fun occ => occ.changes.toList.any (fun cid => targetCids.contains cid)
  have hDefAuthorsBound : ∀ src pred a,
      a ∈ defectsAuthorsForSource (takeSnapshot s') led' src pred →
      a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred ∨
      ((s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)).any
        (fun d => d.source == src && occHits d.attributedChanges && pred d) = true ∧ a ∈ candActors) := by
    intro src pred a ha
    unfold defectsAuthorsForSource takeSnapshot at ha
    rw [mem_eraseDups_iff, List.mem_append] at ha
    rcases ha with hEj | hBr
    · rw [f4, List.mem_flatMap] at hEj
      obtain ⟨d, hdF, haD⟩ := hEj
      rw [List.mem_filter] at hdF
      rcases lookupLedgerAuthors_extend_bound (extra1 := []) hLBound (fun _ h => (by cases h)) haD with hOld | ⟨hhit, hInC⟩
      · left
        unfold defectsAuthorsForSource takeSnapshot
        rw [mem_eraseDups_iff, List.mem_append]
        exact .inl (List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, hOld⟩)
      · right
        refine ⟨List.any_eq_true.mpr ⟨d, List.mem_append_left _ hdF.1, ?_⟩, hInC⟩
        have h12 := (Bool.and_eq_true _ _).mp hdF.2
        have hh' : occHits d.attributedChanges = true := hhit
        simp only [h12.1, h12.2, hh', Bool.and_self]
    · rw [List.mem_flatMap] at hBr
      obtain ⟨b, hbOld, hd⟩ := hBr
      rw [List.mem_flatMap] at hd
      obtain ⟨d, hdF, haD⟩ := hd
      rw [List.mem_filter] at hdF
      rcases lookupLedgerAuthors_extend_bound hLBound (fun c2 hc2 a0 ha0 => .inl ⟨c2, hc2, rfl, ha0⟩) haD with hOld | ⟨hhit, hInC⟩
      · left
        unfold defectsAuthorsForSource takeSnapshot
        rw [mem_eraseDups_iff, List.mem_append]
        exact .inr (List.mem_flatMap.mpr ⟨b, hbOld, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, hOld⟩⟩)
      · right
        refine ⟨List.any_eq_true.mpr ⟨d, List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdF.1⟩), ?_⟩, hInC⟩
        have h12 := (Bool.and_eq_true _ _).mp hdF.2
        have hh' : occHits d.attributedChanges = true := hhit
        simp only [h12.1, h12.2, hh', Bool.and_self]
  have hElimBound : ∀ src sm1? a,
      (sm1? = s.ledger.sm1.find? (fun r => r.source == src)) →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' src sm1? →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1? ∨
      ((((s.ledger.ejectedDefects ++ (s.branchRuns.filter fun b => !b.phase.isTerminal).flatMap (·.defects)).any
          (fun d => d.source == src && occHits d.attributedChanges)) ||
        (s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits)) = true ∧ a ∈ candActors) := by
    intro src sm1? a hsm1Eq ha
    unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
    rw [mem_eraseDups_iff, List.mem_append] at ha
    rcases ha with hActEj | hSeen
    · rw [mem_eraseDups_iff, List.mem_append] at hActEj
      rcases hActEj with hAct | hEj
      · rw [List.mem_flatMap] at hAct
        obtain ⟨b, hbF, hd⟩ := hAct
        rw [List.mem_filter] at hbF
        rw [List.mem_flatMap] at hd
        obtain ⟨d, hdF, haD⟩ := hd
        rw [List.mem_filter] at hdF
        rcases lookupLedgerAuthors_extend_bound hLBound (fun c2 hc2 a0 ha0 => .inl ⟨c2, hc2, rfl, ha0⟩) haD with hOld | ⟨hhit, hInC⟩
        · left
          unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
          rw [mem_eraseDups_iff, List.mem_append]
          left; rw [mem_eraseDups_iff, List.mem_append]; left
          exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr hbF, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, hOld⟩⟩
        · right
          refine ⟨?_, hInC⟩
          rw [Bool.or_eq_true]; left
          refine List.any_eq_true.mpr ⟨d, List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr hbF, hdF.1⟩), ?_⟩
          have hh' : occHits d.attributedChanges = true := hhit
          simp only [hdF.2, hh', Bool.and_self]
      · rw [f4, List.mem_flatMap] at hEj
        obtain ⟨d, hdF, haD⟩ := hEj
        rw [List.mem_filter] at hdF
        rcases lookupLedgerAuthors_extend_bound (extra1 := []) hLBound (fun _ h => (by cases h)) haD with hOld | ⟨hhit, hInC⟩
        · left
          unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
          rw [mem_eraseDups_iff, List.mem_append]
          left; rw [mem_eraseDups_iff, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr hdF, hOld⟩
        · right
          refine ⟨?_, hInC⟩
          rw [Bool.or_eq_true]; left
          refine List.any_eq_true.mpr ⟨d, List.mem_append_left _ hdF.1, ?_⟩
          have hh' : occHits d.attributedChanges = true := hhit
          simp only [hdF.2, hh', Bool.and_self]
    · cases hsm : sm1? with
      | none => rw [hsm] at hSeen; cases hSeen
      | some r =>
        rw [hsm] at hSeen hsm1Eq
        rw [List.mem_flatMap] at hSeen
        obtain ⟨occ, hocc, haO⟩ := hSeen
        rcases lookupLedgerAuthors_extend_bound (extra1 := []) hLBound (fun _ h => (by cases h)) haO with hOld | ⟨hhit, hInC⟩
        · left
          unfold eliminationAuthorsForSourceInSnapshot
          rw [mem_eraseDups_iff, List.mem_append]
          right
          exact List.mem_flatMap.mpr ⟨occ, hocc, hOld⟩
        · right
          have hrMem := List.mem_of_find?_eq_some hsm1Eq.symm
          have hrSrc : (r.source == src) = true := List.find?_some (p := fun x : SM1Record => x.source == src) hsm1Eq.symm
          refine ⟨?_, hInC⟩
          rw [Bool.or_eq_true]; right
          refine List.any_eq_true.mpr ⟨r, hrMem, ?_⟩
          simp only [hrSrc, Bool.true_and]
          exact List.any_eq_true.mpr ⟨occ, hocc, hhit⟩
  exact
    { repoEq := f1.trans hInv.repoEq
      ownershipEq := f2.trans hInv.ownershipEq
      branchNamesNodup := hInv.branchNamesNodup
      runIdsNodup := hInv.runIdsNodup
      nonTerminalChangesNodup := hInv.nonTerminalChangesNodup
      changeAuthorKeysNodup := hnd'
      sm1SourcesNodup := by rw [f3]; exact hInv.sm1SourcesNodup
      defectIdsNodup := by rw [f4]; exact hInv.defectIdsNodup
      sm1Valid := by
        intro r hr
        rw [f3] at hr
        obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
        obtain ⟨hcDef, hcElim, hcAcc, hcReop, hcWm⟩ := checkSM1CertifiersCompat_extract (hCSM1 r hr)
        have hfindR : some r = s.ledger.sm1.find? (fun x => x.source == r.source) :=
          (find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hr).symm
        have hSrcHitOfOr :
            (((s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)).any
                (fun d => d.source == r.source && occHits d.attributedChanges)) ||
              (s.ledger.sm1.any fun r0 => r0.source == r.source && r0.seenOccurrences.toList.any occHits)) = true →
            (r.seenOccurrences.toList.any occHits ||
              (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)).any
                (fun d => d.source == r.source && occHits d.attributedChanges)) = true := by
          intro hOr
          rw [Bool.or_eq_true] at hOr ⊢
          rcases hOr with hD | hS
          · exact .inr hD
          · left
            obtain ⟨r0, hr0, h0⟩ := List.any_eq_true.mp hS
            have h0p := (Bool.and_eq_true _ _).mp h0
            have heq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr0 hr (beq_iff_eq.mp h0p.1)
            subst heq; exact h0p.2
        refine ⟨by rw [f1]; exact r1, fun occ hocc => occInLedger_mono hAnyMono (r2 occ hocc), ?_, ?_⟩
        · cases hst : r.state with
          | defectDetected => trivial
          | deferredExpired _ trig =>
            rw [hst] at r3
            exact triggerOccInLedger_mono hAnyMono r3
          | eliminationFalsified _ focc => rw [hst] at r3; exact occInLedger_mono hAnyMono r3
          | deferredActive bounds cert originOcc =>
            rw [hst] at r3
            refine ⟨r3.1, r3.2.1, r3.2.2.1, ?_⟩
            change validateSnapshotAuthority led'.ownership cert false
              (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r)) false _ = .ok ()
            rw [f2]
            apply vsa_extend_compat r3.2.2.2
            intro a ha
            rcases hElimBound r.source (some r) a hfindR ha with hOld | ⟨hOr, hInC⟩
            · exact .inl hOld
            · right
              have hCond := hSrcHitOfOr hOr
              exact (checkCertifierAgainstActors_ok_iff _ _ _).mp
                (hcDef bounds cert originOcc hst (by rw [hCond]; rfl)) a hInC
          | eliminatedUpstream forms cert sha =>
            rw [hst] at r3
            change validateSnapshotAuthority led'.ownership cert false
              (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r)) true _ = .ok ()
            rw [f2]
            apply vsa_extend_compat r3
            intro a ha
            rcases hElimBound r.source (some r) a hfindR ha with hOld | ⟨hOr, hInC⟩
            · exact .inl hOld
            · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hcElim forms cert sha hst (hSrcHitOfOr hOr)) a hInC)
          | ownerAcceptedRisk acc rat =>
            rw [hst] at r3
            change validateSnapshotAuthority led'.ownership acc true
              (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r) ++
                defectsAuthorsForSource (takeSnapshot s') led' r.source _).eraseDups false _ = .ok ()
            rw [f2]
            apply vsa_extend_compat r3
            intro a ha
            rw [mem_eraseDups_iff, List.mem_append] at ha
            rcases ha with haS | haD
            · rcases hElimBound r.source (some r) a hfindR haS with hOld | ⟨hOr, hInC⟩
              · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
              · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hcAcc acc rat hst (.inl (hSrcHitOfOr hOr))) a hInC)
            · rcases hDefAuthorsBound r.source _ a haD with hOld | ⟨hAnyD, hInC⟩
              · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
              · right
                obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hAnyD
                have h1 := (Bool.and_eq_true _ _).mp hdp
                have h2 := (Bool.and_eq_true _ _).mp h1.1
                have hsc : ∃ s0 a0 r0, d.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) ∧ (a0.actor == acc.actor) = true := by
                  cases hc : d.systemicClosure with
                  | none => rw [hc] at h1; cases h1.2
                  | some sc =>
                    rw [hc] at h1
                    cases sc with
                    | ownerAcceptedRisk s0 a0 r0 => exact ⟨s0, a0, r0, rfl, h1.2⟩
                    | eliminatedUpstream _ _ _ _ => cases h1.2
                    | deferredWithinBounds _ _ _ => cases h1.2
                exact (checkCertifierAgainstActors_ok_iff _ _ _).mp (hcAcc acc rat hst (.inr ⟨d, hd, h2.1, h2.2, hsc⟩)) a hInC
          | reopenedByOwner priorAcc reop rat =>
            rw [hst] at r3
            obtain ⟨hPr, hRe⟩ := hcReop priorAcc reop rat hst
            constructor
            · change validateSnapshotAuthority led'.ownership priorAcc true
                (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r) ++
                  defectsAuthorsForSource (takeSnapshot s') led' r.source _).eraseDups false _ = .ok ()
              rw [f2]
              apply vsa_extend_compat r3.1
              intro a ha
              rw [mem_eraseDups_iff, List.mem_append] at ha
              rcases ha with haS | haD
              · rcases hElimBound r.source (some r) a hfindR haS with hOld | ⟨hOr, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hPr (.inl (hSrcHitOfOr hOr))) a hInC)
              · rcases hDefAuthorsBound r.source _ a haD with hOld | ⟨hAnyD, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
                · right
                  obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hAnyD
                  have h1 := (Bool.and_eq_true _ _).mp hdp
                  have h2 := (Bool.and_eq_true _ _).mp h1.1
                  have hsc : ∃ s0 a0 r0, d.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) ∧ (a0.actor == priorAcc.actor) = true := by
                    cases hc : d.systemicClosure with
                    | none => rw [hc] at h1; cases h1.2
                    | some sc =>
                      rw [hc] at h1
                      cases sc with
                      | ownerAcceptedRisk s0 a0 r0 => exact ⟨s0, a0, r0, rfl, h1.2⟩
                      | eliminatedUpstream _ _ _ _ => cases h1.2
                      | deferredWithinBounds _ _ _ => cases h1.2
                  exact (checkCertifierAgainstActors_ok_iff _ _ _).mp (hPr (.inr ⟨d, hd, h2.1, h2.2, hsc⟩)) a hInC
            · change validateSnapshotAuthority led'.ownership reop true
                (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r) ++
                  defectsAuthorsForSource (takeSnapshot s') led' r.source _).eraseDups false _ = .ok ()
              rw [f2]
              apply vsa_extend_compat r3.2
              intro a ha
              rw [mem_eraseDups_iff, List.mem_append] at ha
              rcases ha with haS | haD
              · rcases hElimBound r.source (some r) a hfindR haS with hOld | ⟨hOr, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hRe (.inl (hSrcHitOfOr hOr))) a hInC)
              · rcases hDefAuthorsBound r.source _ a haD with hOld | ⟨hAnyD, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
                · right
                  obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hAnyD
                  have h1 := (Bool.and_eq_true _ _).mp hdp
                  have h2 := (Bool.and_eq_true _ _).mp h1.1
                  have hsc : ∃ s0 a0 r0, d.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) ∧
                      (a0.actor == priorAcc.actor || a0.actor == reop.actor) = true := by
                    cases hc : d.systemicClosure with
                    | none => rw [hc] at h1; cases h1.2
                    | some sc =>
                      rw [hc] at h1
                      cases sc with
                      | ownerAcceptedRisk s0 a0 r0 => exact ⟨s0, a0, r0, rfl, h1.2⟩
                      | eliminatedUpstream _ _ _ _ => cases h1.2
                      | deferredWithinBounds _ _ _ => cases h1.2
                  exact (checkCertifierAgainstActors_ok_iff _ _ _).mp (hRe (.inr ⟨d, hd, h2.1, h2.2, hsc⟩)) a hInC
        · intro wm hwm
          obtain ⟨w1, w2, w3⟩ := r4 wm hwm
          refine ⟨w1, w2, ?_⟩
          change validateSnapshotAuthority led'.ownership wm.acknowledgedBy true
            (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' r.source (some r) ++
              defectsAuthorsForSource (takeSnapshot s') led' r.source _).eraseDups false _ = .ok ()
          rw [f2]
          apply vsa_extend_compat w3
          intro a ha
          rw [mem_eraseDups_iff, List.mem_append] at ha
          rcases ha with haS | haD
          · rcases hElimBound r.source (some r) a hfindR haS with hOld | ⟨hOr, hInC⟩
            · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
            · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp (hcWm wm hwm (.inl (hSrcHitOfOr hOr))) a hInC)
          · rcases hDefAuthorsBound r.source _ a haD with hOld | ⟨hAnyD, hInC⟩
            · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
            · right
              obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp hAnyD
              have h1 := (Bool.and_eq_true _ _).mp hdp
              have h2 := (Bool.and_eq_true _ _).mp h1.1
              have hsc : (∃ s0 a0 r0, d.systemicClosure = some (.ownerAcceptedRisk s0 a0 r0) ∧ (a0.actor == wm.acknowledgedBy.actor) = true) ∨
                  (∃ s0 f0 c0 l0, d.systemicClosure = some (.eliminatedUpstream s0 f0 c0 l0) ∧ (c0.actor == wm.acknowledgedBy.actor) = true) := by
                cases hc : d.systemicClosure with
                | none => rw [hc] at h1; cases h1.2
                | some sc =>
                  rw [hc] at h1
                  cases sc with
                  | ownerAcceptedRisk s0 a0 r0 => exact .inl ⟨s0, a0, r0, rfl, h1.2⟩
                  | eliminatedUpstream s0 f0 c0 l0 => exact .inr ⟨s0, f0, c0, l0, rfl, h1.2⟩
                  | deferredWithinBounds _ _ _ => cases h1.2
              exact (checkCertifierAgainstActors_ok_iff _ _ _).mp (hcWm wm hwm (.inr ⟨d, hd, h2.1, h2.2, hsc⟩)) a hInC
      ejectedDefectsValid := by
        intro d hd
        rw [f4] at hd
        exact compat_defect_valid f1 f2 f3 hAnyMono hLBound (fun _ h => (by cases h))
          (hCDef d (List.mem_append_left _ hd)) (hInv.ejectedDefectsValid d hd)
      branchRunsValid := by
        intro b hbOld
        have hcb := hCBr b hbOld
        unfold checkBranchRunCertifiersCompatibility at hcb
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hbOld
        refine ⟨b1, fun cid hc => hAnyMono cid (b2 cid hc),
                fun pol hp => by rw [f1]; exact b3 pol hp,
                fun c hc => by
                  obtain ⟨hcr, rec0, hf0, hmem0⟩ := b4 c hc
                  obtain ⟨rec1, hf1', hsub1⟩ := hmono' c.changeId rec0 hf0
                  exact ⟨by rw [f1]; exact hcr, rec1, hf1',
                    fun a ha => (nel_contains_iff_mem _ _).mpr (hsub1 a ((nel_contains_iff_mem _ _).mp (hmem0 a ha)))⟩,
                fun d hd => ⟨(b5 d hd).1, compat_defect_valid f1 f2 f3 hAnyMono hLBound
                  (fun c2 hc2 a0 ha0 => .inl ⟨c2, hc2, rfl, ha0⟩)
                  (hCDef d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hd⟩))) (b5 d hd).2⟩,
                fun k hk => by rw [f1]; exact b6 k hk, ?_, ?_, b9,
                fun hreq => by obtain ⟨sn, ha⟩ := b10 hreq; exact ⟨sn, fun d hd => ⟨(ha d hd).1, by rw [f3]; exact (ha d hd).2⟩⟩,
                b11⟩
        · intro p tgt hph
          obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
          refine ⟨by rw [f1]; exact p1, p2, fun src forms ls cert ca hs rem ht => ?_⟩
          have hOld := p3 src forms ls cert ca hs rem ht
          have hfindEq : led'.sm1.find? (fun r => r.source == src) = s.ledger.sm1.find? (fun r => r.source == src) := by rw [f3]
          change validateSnapshotAuthority led'.ownership cert ca.isSome
            (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' src (led'.sm1.find? (fun r => r.source == src))) true _ = .ok ()
          rw [f2, hfindEq]
          apply vsa_extend_compat hOld
          intro a ha
          rcases hElimBound src _ a rfl ha with hInOld | ⟨hOr, hInC⟩
          · exact .inl hInOld
          · right
            split at hcb
            · cases hcb
            · have hph' : b.phase = .awaitingEffect p (.afterVerifyUpstreamCommit src forms ls cert ca hs rem) := by
                rw [← ht]; exact hph
              rw [hph'] at hcb
              dsimp only at hcb
              have hCond : (b.defects.any (fun d => d.source == src && occHits d.attributedChanges) ||
                  (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)).any
                    (fun d => d.source == src && occHits d.attributedChanges) ||
                  s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits) = true := by
                rw [Bool.or_eq_true] at hOr
                rcases hOr with hD | hS
                · rw [Bool.or_eq_true]; left; rw [Bool.or_eq_true]; exact .inr hD
                · rw [Bool.or_eq_true]; exact .inr hS
              dsimp only [occHits] at hCond
              rw [hCond] at hcb
              simp only [↓reduceIte] at hcb
              exact (checkCertifierAgainstActors_ok_iff _ _ _).mp hcb a hInC
        · intro hne
          obtain ⟨s1, s2, s3⟩ := b8 hne
          refine ⟨s1, s2, fun p hp => ?_⟩
          obtain ⟨d, hfd, hauth⟩ := s3 p hp
          refine ⟨d, hfd, ?_⟩
          have hPropOk : checkProposalListCertifiersCompatibility occHits
              (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
              (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits)
              candActors b b.stagedClosures = .ok () := by
            split at hcb
            · cases hcb
            · rename_i hP; exact hP
          have hpChk := checkProposalCompat_extract hPropOk hp hfd
          have hfindEq : led'.sm1.find? (fun r => r.source == d.source) = s.ledger.sm1.find? (fun r => r.source == d.source) := by rw [f3]
          change validateSnapshotAuthority led'.ownership p.certifierRecord (stagedProposalReqOwner p)
            (stagedProposalAuthors s' b d p) (stagedProposalForElim p) _ = .ok ()
          rw [f2]
          apply vsa_extend_compat hauth
          intro a ha
          have hBase : ∀ a0,
              a0 ∈ (if stagedProposalSourceWide p then
                (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') led' d.source ++
                  lookupLedgerAuthors led' d.attributedChanges (b.changes ++ b.ejectedChanges)).eraseDups
              else lookupLedgerAuthors led' d.attributedChanges (b.changes ++ b.ejectedChanges)) →
              a0 ∈ (if stagedProposalSourceWide p then
                (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger d.source ++
                  lookupLedgerAuthors s.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)).eraseDups
              else lookupLedgerAuthors s.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)) ∨
              authorityConflictsWithAuthor p.certifierRecord (stagedProposalForElim p) a0 = false := by
            intro a0 ha0
            cases hsw : stagedProposalSourceWide p with
            | false =>
              simp only [hsw, Bool.false_eq_true, ↓reduceIte] at ha0 ⊢
              rcases lookupLedgerAuthors_extend_bound hLBound (fun c2 hc2 a1 ha1 => .inl ⟨c2, hc2, rfl, ha1⟩) ha0 with hOld | ⟨hhit, hInC⟩
              · exact .inl hOld
              · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                  (hpChk (by have hh' : occHits d.attributedChanges = true := hhit; rw [hh']; rfl)) a0 hInC)
            | true =>
              simp only [hsw, ↓reduceIte] at ha0 ⊢
              rw [mem_eraseDups_iff, List.mem_append] at ha0
              rcases ha0 with haE | haL
              · rw [hfindEq] at haE
                rcases hElimBound d.source _ a0 rfl haE with hOld | ⟨hOr, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                    (hpChk (by rw [hsw, hOr]; simp)) a0 hInC)
              · rcases lookupLedgerAuthors_extend_bound hLBound (fun c2 hc2 a1 ha1 => .inl ⟨c2, hc2, rfl, ha1⟩) haL with hOld | ⟨hhit, hInC⟩
                · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ hOld))
                · exact .inr ((checkCertifierAgainstActors_ok_iff _ _ _).mp
                    (hpChk (by have hh' : occHits d.attributedChanges = true := hhit; rw [hh']; rfl)) a0 hInC)
          unfold stagedProposalAuthors at ha ⊢
          cases hfx : p.fixerActor with
          | none => exact hBase a (by simpa [hfx] using ha)
          | some fx =>
            simp only [hfx] at ha ⊢
            rw [mem_eraseDups_iff, List.mem_cons] at ha
            rcases ha with rfl | haRest
            · exact .inl ((mem_eraseDups_iff _ _).mpr List.mem_cons_self)
            · rcases hBase a haRest with hOld | hOk
              · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_cons_of_mem _ hOld))
              · exact .inr hOk
      escapesValid := fun esc hesc => by
        rw [f6] at hesc
        obtain ⟨e1, e2, e3⟩ := hInv.escapesValid esc hesc
        exact ⟨by rw [f1]; exact e1, by rw [f1]; exact e2, by rw [f5]; exact e3⟩
      pendingAgentSafe := hInv.pendingAgentSafe
      prePushSafe := fun b hb => by rw [f1]; exact hInv.prePushSafe b hb
      recheckWF := hInv.recheckWF
      defectChangesInSeen := by
        intro d hd
        rw [f3]
        rw [f4] at hd
        exact hInv.defectChangesInSeen d hd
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
        intro esc hesc
        rw [f6] at hesc
        exact occInLedger_mono hAnyMono (hInv.escapesOccInLedger esc hesc) }

theorem validateActorsCompat_ledger_irrel
    {s : KernelState} {led : RepoLedger}
    {targetCids : List ChangeId} {candActors : List ActorId}
    {extra? : Option (BranchRunState × List PersistedClosureProposal)}
    (hsm1 : led.sm1 = s.ledger.sm1) (hej : led.ejectedDefects = s.ledger.ejectedDefects) :
    validateActorsCompatibleWithExistingCertifiers { s with ledger := led } targetCids candActors extra? =
    validateActorsCompatibleWithExistingCertifiers s targetCids candActors extra? := by
  unfold validateActorsCompatibleWithExistingCertifiers
  simp only [hsm1, hej]

theorem mergeEntryChanges_preserves_coreInv
    {ownership : RepoOwnership} {s : KernelState} {led : RepoLedger}
    {cs cs' : List ChangeRecord} {led' : RepoLedger}
    (hInv : CoreInv ownership { s with ledger := led })
    (hsm1 : led.sm1 = s.ledger.sm1) (hej : led.ejectedDefects = s.ledger.ejectedDefects)
    (hcsRepo : ∀ c ∈ cs, c.repo = led.repo)
    (hm : mergeEntryChanges s led cs = .ok (led', cs')) :
    CoreInv ownership { s with ledger := led' } ∧
    led'.repo = led.repo ∧ led'.ownership = led.ownership ∧ led'.sm1 = led.sm1 ∧
    led'.ejectedDefects = led.ejectedDefects ∧ led'.passedChangeSets = led.passedChangeSets ∧
    led'.gateEscapes = led.gateEscapes ∧
    cs'.length = cs.length ∧
    cs'.map (·.changeId) = cs.map (·.changeId) ∧
    (∀ c' ∈ cs', c'.repo = led.repo ∧
      ∃ rec, led'.changeAuthors.find? (fun p => p.1 == c'.changeId) = some (c'.changeId, rec) ∧
        ∀ a ∈ c'.authorsAndFixers.toList, rec.contains a = true) ∧
    (∀ c0 r0, led.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r0) →
      ∃ r1, led'.changeAuthors.find? (fun p => p.1 == c0) = some (c0, r1) ∧
        ∀ a ∈ r0.toList, a ∈ r1.toList) := by
  induction cs generalizing led led' cs' with
  | nil =>
    unfold mergeEntryChanges at hm
    injection hm with hp
    injection hp with h1 h2
    subst h1; subst h2
    exact ⟨hInv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h => (by cases h), fun _ r0 hf => ⟨r0, hf, fun _ ha => ha⟩⟩
  | cons c rest ih =>
    unfold mergeEntryChanges at hm
    cases hcompat : validateActorsCompatibleWithExistingCertifiers s [c.changeId] c.authorsAndFixers.toList none with
    | error err => rw [hcompat] at hm; cases hm
    | ok u =>
      rw [hcompat] at hm
      dsimp only at hm
      have hcompat1 : validateActorsCompatibleWithExistingCertifiers { s with ledger := led } [c.changeId] c.authorsAndFixers.toList none = .ok () := by
        rw [validateActorsCompat_ledger_irrel hsm1 hej]; exact hcompat
      have hf1 := recordChangeAuthorsInLedger_fields led c.changeId c.authorsAndFixers
      have hs1 := recordChangeAuthorsInLedger_spec (ledger := led) (cid := c.changeId) (actors := c.authorsAndFixers) hInv.changeAuthorKeysNodup
      let r1 := recordChangeAuthorsInLedger led c.changeId c.authorsAndFixers
      have hInv1 : CoreInv ownership { s with ledger := r1.1 } :=
        coreInv_of_changeAuthors_extend_ledgerOnly (s := { s with ledger := led }) (led' := r1.1) hInv
          hf1.1 hf1.2.1 hf1.2.2.1 hf1.2.2.2.1 hf1.2.2.2.2.1 hf1.2.2.2.2.2 hs1.1 hs1.2.2.2.1
          (fun c0 r0 a0 hm0 ha0 => by
            rcases hs1.2.2.2.2 c0 r0 a0 hm0 ha0 with hOld | ⟨rfl, haC⟩
            · exact .inl hOld
            · exact .inr ⟨List.mem_cons_self, haC⟩)
          hcompat1
      cases hm2 : mergeEntryChanges s r1.1 rest with
      | error err => rw [hm2] at hm; cases hm
      | ok res2 =>
        rw [hm2] at hm
        injection hm with hp
        injection hp with hledEq hcsEq
        subst hledEq; subst hcsEq
        obtain ⟨hInv2, g1, g2, g3, g4, g5, g6, hlen2, hids2, hcs2, hmono2⟩ :=
          ih hInv1 (hf1.2.2.1.trans hsm1) (hf1.2.2.2.1.trans hej)
            (fun x hx => (hcsRepo x (List.mem_cons_of_mem _ hx)).trans hf1.1.symm) hm2
        refine ⟨hInv2, g1.trans hf1.1, g2.trans hf1.2.1, g3.trans hf1.2.2.1,
          g4.trans hf1.2.2.2.1, g5.trans hf1.2.2.2.2.1, g6.trans hf1.2.2.2.2.2,
          by simp only [List.length_cons, hlen2],
          by simp only [List.map_cons, hids2], ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_cons.mp hc' with rfl | hInR
          · refine ⟨hcsRepo c List.mem_cons_self, ?_⟩
            obtain ⟨rec2, hfind2, hsub2⟩ := hmono2 c.changeId r1.2 hs1.2.1
            exact ⟨rec2, hfind2, fun a ha => (nel_contains_iff_mem _ _).mpr (hsub2 a ha)⟩
          · obtain ⟨hrep, rec2, hf2, hsub2⟩ := hcs2 c' hInR
            exact ⟨hf1.1 ▸ hrep, rec2, hf2, hsub2⟩
        · intro c0 r0 hf0
          obtain ⟨rMid, hfMid, hsubMid⟩ := hs1.2.2.2.1 c0 r0 hf0
          obtain ⟨rFin, hfFin, hsubFin⟩ := hmono2 c0 rMid hfMid
          exact ⟨rFin, hfFin, fun a ha => hsubFin a (hsubMid a ha)⟩

end

end VandVCore.Proofs
