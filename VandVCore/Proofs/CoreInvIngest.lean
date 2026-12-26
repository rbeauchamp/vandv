module

public import VandVCore.Proofs.CoreInvAuth

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

theorem vsa_of_sub {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {requireOwner : Bool} {authors1 authors2 : List ActorId} {forElim : Bool} {ctx : String}
    (hok : validateSnapshotAuthority ownership rec requireOwner authors1 forElim ctx = .ok ())
    (hsub : ∀ a, a ∈ authors2 → a ∈ authors1) :
    validateSnapshotAuthority ownership rec requireOwner authors2 forElim ctx = .ok () :=
  vsa_sub hsub hok

theorem nodup_map_filter {α β : Type} {f : α → β} {p : α → Bool} {xs : List α}
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup :=
  ((List.filter_sublist).map f).nodup h

theorem self_mem_upsertBranchRun (runs : List BranchRunState) (br : BranchRunState) :
    br ∈ upsertBranchRun runs br := by
  unfold upsertBranchRun
  split
  · rename_i hany
    obtain ⟨x, hx, hxb⟩ := List.any_eq_true.mp hany
    exact List.mem_map.mpr ⟨x, hx, by simp [hxb]⟩
  · exact List.mem_append_right _ List.mem_cons_self

theorem nodup_map_source_upsertSM1_replace {sm1s : List SM1Record} {r r' : SM1Record}
    (_hr : r ∈ sm1s) (hnd : (sm1s.map (·.source)).Nodup) (_hsr : r'.source = r.source) :
    ((upsertSM1 sm1s r').map (·.source)).Nodup :=
  upsertSM1_sources_nodup hnd

theorem mem_nel_appendList_iff {α : Type} (xs : NonEmptyList α) (ys : List α) (a : α) :
    a ∈ (xs.appendList ys).toList ↔ a ∈ xs.toList ∨ a ∈ ys :=
  nel_mem_appendList xs ys a

theorem list_flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem list_filter_congr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem allocateFreshDefectIdFromBase_go_fresh
    (s : KernelState) (curDefects : List ChangeDefect) (baseStr : String) :
    ∀ fuel n did,
      allocateFreshDefectIdFromBase.go s curDefects baseStr fuel n = .ok did →
      isDefectIdUsed s curDefects did = false
  | 0, _, _, h => by unfold allocateFreshDefectIdFromBase.go at h; cases h
  | fuel + 1, n, did, h => by
    unfold allocateFreshDefectIdFromBase.go at h
    dsimp only at h
    cases hp : DefectId.parse (if (s!"{baseStr}-{n}").utf8ByteSize ≤ maxIdentifierBytes then s!"{baseStr}-{n}" else s!"def-dup-{n}") with
    | error e => rw [hp] at h; cases h
    | ok candId =>
      rw [hp] at h
      dsimp only at h
      cases hu : isDefectIdUsed s curDefects candId with
      | false =>
        simp only [hu, Bool.not_false, ↓reduceIte, Except.ok.injEq] at h
        subst h; exact hu
      | true =>
        simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact allocateFreshDefectIdFromBase_go_fresh s curDefects baseStr fuel (n + 1) did h

theorem allocateFreshDefectIdFromBase_fresh
    {s : KernelState} {curDefects : List ChangeDefect} {baseStr : String} {startCounter : Nat} {did : DefectId}
    (h : allocateFreshDefectIdFromBase s curDefects baseStr startCounter = .ok did) :
    isDefectIdUsed s curDefects did = false := by
  unfold allocateFreshDefectIdFromBase at h
  dsimp only at h
  split at h
  · cases hp : DefectId.parse baseStr with
    | error e => rw [hp] at h; cases h
    | ok baseId =>
      rw [hp] at h
      dsimp only at h
      cases hu : isDefectIdUsed s curDefects baseId with
      | false =>
        simp only [hu, Bool.not_false, ↓reduceIte, Except.ok.injEq] at h
        subst h; exact hu
      | true =>
        simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact allocateFreshDefectIdFromBase_go_fresh s curDefects baseStr _ startCounter did h
  · exact allocateFreshDefectIdFromBase_go_fresh s curDefects baseStr _ startCounter did h

theorem allocateFreshDefectId_fresh
    {s : KernelState} {curDefects : List ChangeDefect} {fid : FindingId} {startCounter : Nat} {did : DefectId}
    (h : allocateFreshDefectId s curDefects fid startCounter = .ok did) :
    isDefectIdUsed s curDefects did = false :=
  allocateFreshDefectIdFromBase_fresh h

theorem isDefectIdUsed_false_extract
    {s : KernelState} {curDefects : List ChangeDefect} {did : DefectId}
    (h : isDefectIdUsed s curDefects did = false) :
    did ∉ curDefects.map (·.defectId) ∧
    did ∉ s.ledger.ejectedDefects.map (·.defectId) ∧
    ∀ b ∈ s.branchRuns, did ∉ b.defects.map (·.defectId) := by
  unfold isDefectIdUsed at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hm
    have := List.any_eq_false.mp h1 d hd
    simp [hdeq] at this
  · intro hm
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hm
    have := List.any_eq_false.mp h2 d hd
    simp [hdeq] at this
  · intro b hb hm
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hm
    have hbF := Bool.eq_false_iff.mpr (List.any_eq_false.mp h3 b hb)
    have hdF := List.any_eq_false.mp hbF d hd
    simp [hdeq] at hdF

theorem sm1Record_totalDistinct_append_ge (r : SM1Record) (occ : OccurrenceKey) :
    ({ r with seenOccurrences := r.seenOccurrences.appendList [occ] } : SM1Record).totalDistinctOccurrences ≥
    r.totalDistinctOccurrences := by
  unfold SM1Record.totalDistinctOccurrences NonEmptyList.appendList NonEmptyList.length
  simp only [List.length_append, List.length_singleton]
  omega

theorem sm1CoversOccurrence_mem_changes {r : SM1Record} {occ : OccurrenceKey}
    (h : sm1CoversOccurrence r occ = true) :
    ∀ cid ∈ occ.changes.toList, ∃ seen ∈ r.seenOccurrences.toList, seen.contains cid = true := by
  unfold sm1CoversOccurrence at h
  obtain ⟨seen, hSeenIn, hCov⟩ := (nel_any_iff _ _).mp h
  unfold occurrenceCoveredBy at hCov
  have hall := (nel_all_iff _ _).mp hCov
  intro cid hcid
  exact ⟨seen, hSeenIn, hall cid hcid⟩

private theorem sm1CoversOcc_of_mem {r : SM1Record} {occ : OccurrenceKey}
    (h : occ ∈ r.seenOccurrences.toList) : sm1CoversOccurrence r occ = true := by
  unfold sm1CoversOccurrence
  rw [nel_any_iff]
  refine ⟨occ, h, ?_⟩
  unfold occurrenceCoveredBy
  rw [nel_all_iff]
  intro c hc
  unfold OccurrenceKey.contains
  exact (nel_contains_iff_mem occ.changes c).mpr hc

theorem sm1CoversOccurrence_false_not_mem {r : SM1Record} {occ : OccurrenceKey}
    (h : sm1CoversOccurrence r occ = false) : occ ∉ r.seenOccurrences.toList := by
  intro hm
  have hc := sm1CoversOcc_of_mem hm
  rw [h] at hc; cases hc

theorem nodup_nel_append_singleton {α : Type} {xs : NonEmptyList α} {a : α}
    (hnd : xs.toList.Nodup) (hnot : a ∉ xs.toList) :
    (xs.appendList [a]).toList.Nodup := by
  have heq : (xs.appendList [a]).toList = xs.toList ++ [a] := by
    cases xs; rfl
  rw [heq]
  refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_singleton] at hy
  subst hy; subst hxy; exact hnot hx

theorem sm1ObserveOccurrence_spec
    {sm1s : List SM1Record} {source : DefectSource} {occ : OccurrenceKey}
    {repairIntroduced : Bool} {threshold : Nat} {hThresh : threshold >= 2}
    (hnd : (sm1s.map (·.source)).Nodup)
    (hseenNd : ∀ r ∈ sm1s, r.seenOccurrences.toList.Nodup) :
    let sm1' := sm1ObserveOccurrence sm1s source occ repairIntroduced threshold hThresh
    (sm1'.map (·.source)).Nodup ∧
    sm1StepMono sm1s sm1' ∧
    (∃ r' ∈ sm1', r'.source = source ∧ sm1CoversOccurrence r' occ = true) ∧
    (∀ r ∈ sm1s, ∃ r' ∈ sm1', r'.source = r.source ∧
      ∀ o ∈ r.seenOccurrences.toList, o ∈ r'.seenOccurrences.toList) ∧
    (∀ r' ∈ sm1', r'.seenOccurrences.toList.Nodup) ∧
    (∀ r ∈ sm1s, ∀ b c o, r.source = source → r.state = .deferredActive b c o →
      r ∈ sm1' → sm1CoversOccurrence r occ = true) ∧
    (∀ r' ∈ sm1',
      r' ∈ sm1s ∨
      (r'.source = source ∧
       (∀ o ∈ r'.seenOccurrences.toList, o = occ ∨ ∃ r ∈ sm1s, r.source = source ∧ o ∈ r.seenOccurrences.toList) ∧
       ((findSM1? sm1s source = none ∧ r'.state = .defectDetected ∧ r'.watermark = none) ∨
        (∃ r ∈ sm1s, r.source = source ∧
          r'.watermark = r.watermark ∧
          r'.totalDistinctOccurrences ≥ r.totalDistinctOccurrences ∧
          (r'.state = r.state ∨
           (∃ b trig, r'.state = .deferredExpired b trig ∧
             match trig with
             | .recurrenceOnDistinctChange o0 => o0 = occ
             | .repairIntroducedDefect o0 => o0 = occ
             | .chronicChurnBreach _ _ => True) ∨
           (∃ forms, r'.state = .eliminationFalsified forms occ)) ∧
          (∀ f c l, r'.state = .eliminatedUpstream f c l → False) ∧
          (∀ b c o, r'.state = .deferredActive b c o → False))))) := by
  unfold sm1ObserveOccurrence
  cases hf : findSM1? sm1s source with
  | none =>
    dsimp only
    let rec0 : SM1Record :=
      { source := source
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := threshold
        thresholdValid := hThresh }
    have hnotin : source ∉ sm1s.map (·.source) := by
      intro hm
      obtain ⟨r, hr, hsr⟩ := List.mem_map.mp hm
      have hbad := List.find?_eq_none.mp hf r hr
      simp [hsr] at hbad
    have hanyF : sm1s.any (fun r => r.source == source) = false := by
      apply List.any_eq_false.mpr
      intro r hr hbeq
      exact hnotin (List.mem_map.mpr ⟨r, hr, beq_iff_eq.mp hbeq⟩)
    have hUp : upsertSM1 sm1s rec0 = sm1s ++ [rec0] := by
      unfold upsertSM1; simp [rec0, hanyF]
    have hnd' : ((upsertSM1 sm1s rec0).map (·.source)).Nodup := by
      rw [hUp, List.map_append, List.map_singleton]
      refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hy; subst hxy; exact hnotin hx
    refine ⟨hnd', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun r hr pb trig hst r' hr' hsrc b' c' o' hdef => ?_,
              fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
      · rw [hUp] at hr'
        rcases List.mem_append.mp hr' with hOld | hNew
        · have := mem_eq_of_map_nodup hnd hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
        · simp only [List.mem_singleton] at hNew; subst hNew; cases hdef
      · rw [hUp] at hr'
        rcases List.mem_append.mp hr' with hOld | hNew
        · have := mem_eq_of_map_nodup hnd hOld hr hsrc; subst this; rw [hst] at hdef; cases hdef
        · simp only [List.mem_singleton] at hNew; subst hNew; cases hdef
    · refine ⟨rec0, by rw [hUp]; exact List.mem_append_right _ List.mem_cons_self, rfl, ?_⟩
      exact sm1CoversOcc_of_mem List.mem_cons_self
    · intro r hr
      exact ⟨r, by rw [hUp]; exact List.mem_append_left _ hr, rfl, fun _ ho => ho⟩
    · intro r' hr'
      rw [hUp] at hr'
      rcases List.mem_append.mp hr' with hOld | hNew
      · exact hseenNd r' hOld
      · simp only [List.mem_singleton] at hNew; subst hNew; simp [rec0, NonEmptyList.singleton, NonEmptyList.toList]
    · intro r hr _ _ _ hsrc _ _
      exact absurd (List.mem_map.mpr ⟨r, hr, hsrc⟩) hnotin
    · intro r' hr'
      rw [hUp] at hr'
      rcases List.mem_append.mp hr' with hOld | hNew
      · exact .inl hOld
      · simp only [List.mem_singleton] at hNew; subst hNew
        right
        refine ⟨rfl, fun o ho => ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        simp only [rec0, NonEmptyList.singleton, NonEmptyList.toList, List.mem_singleton] at ho
        exact .inl ho
  | some r =>
    have hrMem : r ∈ sm1s := List.mem_of_find?_eq_some hf
    have hrSrc : r.source = source := beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == source) hf)
    dsimp only
    by_cases hrep : repairIntroduced = true
    · simp only [hrep, ↓reduceIte]
      let r1 : SM1Record :=
        if sm1CoversOccurrence r occ then
          { r with repairIntroducedCount := r.repairIntroducedCount + 1 }
        else
          { r with seenOccurrences := r.seenOccurrences.appendList [occ] }
      let nextState : SM1State :=
        match r1.state with
        | .deferredActive bounds _ _ => .deferredExpired bounds (.repairIntroducedDefect occ)
        | .eliminatedUpstream forms _ _ => .eliminationFalsified forms occ
        | other => other
      let rNew : SM1Record := { r1 with state := nextState }
      have hsrNew : rNew.source = r.source := by
        dsimp only [rNew, r1]; split <;> rfl
      have hnd' : ((upsertSM1 sm1s rNew).map (·.source)).Nodup :=
        nodup_map_source_upsertSM1_replace hrMem hnd hsrNew
      have hseenSub : ∀ o ∈ r.seenOccurrences.toList, o ∈ rNew.seenOccurrences.toList := by
        intro o ho
        change o ∈ r1.seenOccurrences.toList
        dsimp only [r1]; split
        · exact ho
        · exact (mem_nel_appendList_iff _ _ _).mpr (.inl ho)
      have hcovNew : sm1CoversOccurrence rNew occ = true := by
        change sm1CoversOccurrence { r1 with state := nextState } occ = true
        dsimp only [r1]
        by_cases hc : sm1CoversOccurrence r occ = true
        · simp only [hc, ↓reduceIte]; exact hc
        · simp only [hc]
          exact sm1CoversOcc_of_mem ((mem_nel_appendList_iff _ _ _).mpr (.inr List.mem_cons_self))
      have hseenNdNew : rNew.seenOccurrences.toList.Nodup := by
        change r1.seenOccurrences.toList.Nodup
        dsimp only [r1]
        by_cases hc : sm1CoversOccurrence r occ = true
        · simp only [hc, ↓reduceIte]; exact hseenNd r hrMem
        · simp only [hc]
          have hcf : sm1CoversOccurrence r occ = false := Bool.eq_false_iff.mpr hc
          exact nodup_nel_append_singleton (hseenNd r hrMem) (sm1CoversOccurrence_false_not_mem hcf)
      have hseenBound : ∀ o ∈ rNew.seenOccurrences.toList, o = occ ∨ ∃ r0 ∈ sm1s, r0.source = source ∧ o ∈ r0.seenOccurrences.toList := by
        intro o ho
        change o ∈ r1.seenOccurrences.toList at ho
        dsimp only [r1] at ho; split at ho
        · exact .inr ⟨r, hrMem, hrSrc, ho⟩
        · rcases (mem_nel_appendList_iff _ _ _).mp ho with hOld | hEq
          · exact .inr ⟨r, hrMem, hrSrc, hOld⟩
          · simp only [List.mem_singleton] at hEq; exact .inl hEq
      have htotGe : rNew.totalDistinctOccurrences ≥ r.totalDistinctOccurrences := by
        change r1.totalDistinctOccurrences ≥ r.totalDistinctOccurrences
        dsimp only [r1]; split
        · unfold SM1Record.totalDistinctOccurrences; dsimp only; omega
        · exact sm1Record_totalDistinct_append_ge r occ
      have hwmEq : rNew.watermark = r.watermark := by
        change r1.watermark = r.watermark; dsimp only [r1]; split <;> rfl
      have hr1St : r1.state = r.state := by dsimp only [r1]; split <;> rfl
      have hstCase : (rNew.state = r.state ∨
          (∃ b trig, rNew.state = .deferredExpired b trig ∧
            match trig with
            | .recurrenceOnDistinctChange o0 => o0 = occ
            | .repairIntroducedDefect o0 => o0 = occ
            | .chronicChurnBreach _ _ => True) ∨
          (∃ forms, rNew.state = .eliminationFalsified forms occ)) ∧
          (∀ f c l, rNew.state = .eliminatedUpstream f c l → False) ∧
          (∀ b c o, rNew.state = .deferredActive b c o → False) := by
        change (nextState = r.state ∨
            (∃ b trig, nextState = .deferredExpired b trig ∧
              match trig with
              | .recurrenceOnDistinctChange o0 => o0 = occ
              | .repairIntroducedDefect o0 => o0 = occ
              | .chronicChurnBreach _ _ => True) ∨
            (∃ forms, nextState = .eliminationFalsified forms occ)) ∧
            (∀ f c l, nextState = .eliminatedUpstream f c l → False) ∧
            (∀ b c o, nextState = .deferredActive b c o → False)
        dsimp only [nextState]; rw [hr1St]
        cases hst : r.state with
        | defectDetected => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
        | eliminatedUpstream forms _ _ =>
          exact ⟨.inr (.inr ⟨forms, rfl⟩), ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
        | eliminationFalsified _ _ => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
        | deferredActive bounds _ _ =>
          exact ⟨.inr (.inl ⟨bounds, .repairIntroducedDefect occ, rfl, rfl⟩), ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
        | deferredExpired _ _ => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
        | ownerAcceptedRisk _ _ => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
        | reopenedByOwner _ _ _ => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
      refine ⟨hnd', ?_, ⟨rNew, self_mem_upsertSM1 sm1s rNew, hsrNew.trans hrSrc, hcovNew⟩, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun r0 hr0 pb trig hst0 r' hr' hsrc b' c' o' hdef => ?_,
                fun r0 hr0 pf fals hst0 r' hr' hsrc b' c' o' hdef => ?_⟩
        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
          · exact hstCase.2.2 b' c' o' hdef
          · have := mem_eq_of_map_nodup hnd hOld hr0 hsrc; subst this; rw [hst0] at hdef; cases hdef
        · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
          · exact hstCase.2.2 b' c' o' hdef
          · have := mem_eq_of_map_nodup hnd hOld hr0 hsrc; subst this; rw [hst0] at hdef; cases hdef
      · intro r0 hr0
        by_cases hsrc : r0.source = r.source
        · have heq := mem_eq_of_map_nodup hnd hr0 hrMem hsrc; subst heq
          exact ⟨rNew, self_mem_upsertSM1 sm1s rNew, hsrNew, hseenSub⟩
        · exact ⟨r0, upsertSM1_preserves_other hr0 (by rw [hsrNew]; exact hsrc), rfl, fun _ ho => ho⟩
      · intro r' hr'
        rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
        · exact hseenNdNew
        · exact hseenNd r' hOld
      · intro r0 hr0 b c o hsrc hst0 hIn'
        have heq := mem_eq_of_map_nodup hnd hr0 hrMem (hsrc.trans hrSrc.symm); subst heq
        rcases mem_upsertSM1_iff _ hIn' with hEqNew | ⟨_, hne⟩
        · rw [hEqNew] at hst0; exact absurd hst0 (hstCase.2.2 b c o)
        · exact absurd hsrNew.symm hne
      · intro r' hr'
        rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
        · exact .inr ⟨hsrNew.trans hrSrc, hseenBound,
            .inr ⟨r, hrMem, hrSrc, hwmEq, htotGe, hstCase.1, hstCase.2.1, hstCase.2.2⟩⟩
        · exact .inl hOld
    · simp only [hrep, Bool.false_eq_true, ↓reduceIte]
      cases hcov : sm1CoversOccurrence r occ with
      | true =>
        simp only [↓reduceIte]
        refine ⟨hnd, sm1StepMono_refl sm1s hnd, ⟨r, hrMem, hrSrc, hcov⟩,
          fun r0 hr0 => ⟨r0, hr0, rfl, fun _ ho => ho⟩, hseenNd, ?_, fun _ hr' => .inl hr'⟩
        intro r0 hr0 _ _ _ hsrc _ _
        have heq := mem_eq_of_map_nodup hnd hr0 hrMem (hsrc.trans hrSrc.symm); subst heq
        exact hcov
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let r1 : SM1Record := { r with seenOccurrences := r.seenOccurrences.appendList [occ] }
        let nextState : SM1State :=
          match r1.state with
          | .deferredActive bounds _ _ =>
            if r1.isChronicChurnActive then
              .deferredExpired bounds (.chronicChurnBreach r1.unacknowledgedChurn r1.churnThreshold)
            else
              .deferredExpired bounds (.recurrenceOnDistinctChange occ)
          | .eliminatedUpstream forms _ _ => .eliminationFalsified forms occ
          | other => other
        let rNew : SM1Record := { r1 with state := nextState }
        have hnd' : ((upsertSM1 sm1s rNew).map (·.source)).Nodup :=
          nodup_map_source_upsertSM1_replace hrMem hnd rfl
        have hseenSub : ∀ o ∈ r.seenOccurrences.toList, o ∈ rNew.seenOccurrences.toList :=
          fun o ho => (mem_nel_appendList_iff _ _ _).mpr (.inl ho)
        have hcovNew : sm1CoversOccurrence rNew occ = true :=
          sm1CoversOcc_of_mem ((mem_nel_appendList_iff _ _ _).mpr (.inr List.mem_cons_self))
        have hseenNdNew : rNew.seenOccurrences.toList.Nodup :=
          nodup_nel_append_singleton (hseenNd r hrMem) (sm1CoversOccurrence_false_not_mem hcov)
        have hseenBound : ∀ o ∈ rNew.seenOccurrences.toList, o = occ ∨ ∃ r0 ∈ sm1s, r0.source = source ∧ o ∈ r0.seenOccurrences.toList := by
          intro o ho
          rcases (mem_nel_appendList_iff _ _ _).mp ho with hOld | hEq
          · exact .inr ⟨r, hrMem, hrSrc, hOld⟩
          · simp only [List.mem_singleton] at hEq; exact .inl hEq
        have htotGe : rNew.totalDistinctOccurrences ≥ r.totalDistinctOccurrences :=
          sm1Record_totalDistinct_append_ge r occ
        have hstCase : (rNew.state = r.state ∨
            (∃ b trig, rNew.state = .deferredExpired b trig ∧
              match trig with
              | .recurrenceOnDistinctChange o0 => o0 = occ
              | .repairIntroducedDefect o0 => o0 = occ
              | .chronicChurnBreach _ _ => True) ∨
            (∃ forms, rNew.state = .eliminationFalsified forms occ)) ∧
            (∀ f c l, rNew.state = .eliminatedUpstream f c l → False) ∧
            (∀ b c o, rNew.state = .deferredActive b c o → False) := by
          change (nextState = r.state ∨
              (∃ b trig, nextState = .deferredExpired b trig ∧
                match trig with
                | .recurrenceOnDistinctChange o0 => o0 = occ
                | .repairIntroducedDefect o0 => o0 = occ
                | .chronicChurnBreach _ _ => True) ∨
              (∃ forms, nextState = .eliminationFalsified forms occ)) ∧
              (∀ f c l, nextState = .eliminatedUpstream f c l → False) ∧
              (∀ b c o, nextState = .deferredActive b c o → False)
          dsimp only [nextState]
          have hr1St : r1.state = r.state := rfl
          rw [hr1St]
          cases hst : r.state with
          | defectDetected => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
          | eliminatedUpstream forms _ _ =>
            exact ⟨.inr (.inr ⟨forms, rfl⟩), ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
          | eliminationFalsified _ _ => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
          | deferredActive bounds _ _ =>
            cases hch : r1.isChronicChurnActive with
            | true =>
              simp only [↓reduceIte]
              exact ⟨.inr (.inl ⟨bounds, _, rfl, trivial⟩), ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨.inr (.inl ⟨bounds, _, rfl, rfl⟩), ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
          | deferredExpired _ _ => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
          | ownerAcceptedRisk _ _ => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
          | reopenedByOwner _ _ _ => exact ⟨.inl rfl, ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
        refine ⟨hnd', ?_, ⟨rNew, self_mem_upsertSM1 sm1s rNew, hrSrc, hcovNew⟩, ?_, ?_, ?_, ?_⟩
        · refine ⟨fun r0 hr0 pb trig hst0 r' hr' hsrc b' c' o' hdef => ?_,
                  fun r0 hr0 pf fals hst0 r' hr' hsrc b' c' o' hdef => ?_⟩
          · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
            · exact hstCase.2.2 b' c' o' hdef
            · have := mem_eq_of_map_nodup hnd hOld hr0 hsrc; subst this; rw [hst0] at hdef; cases hdef
          · rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
            · exact hstCase.2.2 b' c' o' hdef
            · have := mem_eq_of_map_nodup hnd hOld hr0 hsrc; subst this; rw [hst0] at hdef; cases hdef
        · intro r0 hr0
          by_cases hsrc : r0.source = r.source
          · have heq := mem_eq_of_map_nodup hnd hr0 hrMem hsrc; subst heq
            exact ⟨rNew, self_mem_upsertSM1 sm1s rNew, rfl, hseenSub⟩
          · exact ⟨r0, upsertSM1_preserves_other hr0 hsrc, rfl, fun _ ho => ho⟩
        · intro r' hr'
          rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
          · exact hseenNdNew
          · exact hseenNd r' hOld
        · intro r0 hr0 b c o hsrc hst0 hIn'
          have heq := mem_eq_of_map_nodup hnd hr0 hrMem (hsrc.trans hrSrc.symm); subst heq
          rcases mem_upsertSM1_iff _ hIn' with hEqNew | ⟨_, hne⟩
          · rw [hEqNew] at hst0; exact absurd hst0 (hstCase.2.2 b c o)
          · exact absurd rfl hne
        · intro r' hr'
          rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
          · exact .inr ⟨hrSrc, hseenBound,
              .inr ⟨r, hrMem, hrSrc, rfl, htotGe, hstCase.1, hstCase.2.1, hstCase.2.2⟩⟩
          · exact .inl hOld

def stateOfIngestAcc
    (s : KernelState) (ledger : RepoLedger) (br : BranchRunState) (acc : IngestAcc) : KernelState :=
  { s with
    ledger := { ledger with sm1 := acc.sm1s, totalConfirmedDefectsObserved := acc.totalObs }
    branchRuns := upsertBranchRun acc.sibRuns
      { br with
        defects := acc.defects
        stagedClosures := acc.staged
        passedWithOverride := hasActiveShippedException acc.defects || br.ciOverrideRationale.isSome } }

def pruneSingleSib (curRunId : RunId) (src : DefectSource) (fAuthors : List ActorId)
    (sib : BranchRunState) : BranchRunState :=
  if !sib.phase.isTerminal && sib.runId != curRunId && !sib.stagedClosures.isEmpty then
    let kept := sib.stagedClosures.filter fun p =>
      let forElim := proposalIsElimination p
      if proposalIsSourceWide p then
        match sib.defects.find? (fun d => d.defectId == p.defectId) with
        | some d => !(d.source == src && fAuthors.any (authorityConflictsWithAuthor p.certifierRecord forElim))
        | none => false
      else
        true
    if kept.length == sib.stagedClosures.length then sib
    else { sib with stagedClosures := kept }
  else sib

theorem pruneConflictingSiblingElimStaged_eq_map (runs : List BranchRunState)
    (curRunId : RunId) (src : DefectSource) (fAuthors : List ActorId) :
    pruneConflictingSiblingElimStaged runs curRunId src fAuthors =
    runs.map (pruneSingleSib curRunId src fAuthors) := rfl

theorem pruneSingleSib_fields (curRunId : RunId) (src : DefectSource) (fAuthors : List ActorId)
    (sib : BranchRunState) :
    let sib' := pruneSingleSib curRunId src fAuthors sib
    sib'.branch = sib.branch ∧ sib'.runId = sib.runId ∧ sib'.phase = sib.phase ∧
    sib'.policy = sib.policy ∧ sib'.changes = sib.changes ∧ sib'.ejectedChanges = sib.ejectedChanges ∧
    sib'.sweptChanges = sib.sweptChanges ∧ sib'.defects = sib.defects ∧
    sib'.settledEffects = sib.settledEffects ∧ sib'.passedWithOverride = sib.passedWithOverride ∧
    sib'.ciOverrideRationale = sib.ciOverrideRationale ∧ sib'.custody = sib.custody ∧
    sib'.verifiedUpstreamCommits = sib.verifiedUpstreamCommits ∧
    (sib.runId = curRunId → sib' = sib) ∧
    (∀ p ∈ sib'.stagedClosures, p ∈ sib.stagedClosures) := by
  unfold pruneSingleSib
  split
  · dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩
    · rename_i hcond _
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun p hp => (List.mem_filter.mp hp).1⟩
      intro heq; simp [heq] at hcond
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩

theorem pruneSingleSib_staged_nodup (curRunId : RunId) (src : DefectSource) (fAuthors : List ActorId)
    (sib : BranchRunState) (hnd : (sib.stagedClosures.map (·.defectId)).Nodup) :
    ((pruneSingleSib curRunId src fAuthors sib).stagedClosures.map (·.defectId)).Nodup := by
  unfold pruneSingleSib
  split
  · dsimp only; split
    · exact hnd
    · exact nodup_map_filter hnd
  · exact hnd

theorem pruneSingleSib_sourceWide_noConflict (curRunId : RunId) (src : DefectSource) (fAuthors : List ActorId)
    (sib : BranchRunState) (hnt : sib.phase.isTerminal = false) (hneq : sib.runId ≠ curRunId)
    (p : PersistedClosureProposal) (hp : p ∈ (pruneSingleSib curRunId src fAuthors sib).stagedClosures)
    (hsw : stagedProposalSourceWide p = true)
    (d : ChangeDefect) (hfd : sib.defects.find? (fun x => x.defectId == p.defectId) = some d)
    (hdSrc : d.source = src) :
    ∀ a ∈ fAuthors, authorityConflictsWithAuthor p.certifierRecord (stagedProposalForElim p) a = false := by
  have hne : (!sib.stagedClosures.isEmpty) = true := by
    have hIn : p ∈ sib.stagedClosures := (pruneSingleSib_fields curRunId src fAuthors sib).2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp
    cases hst : sib.stagedClosures with
    | nil => rw [hst] at hIn; cases hIn
    | cons _ _ => rfl
  have hcond : (!sib.phase.isTerminal && sib.runId != curRunId && !sib.stagedClosures.isEmpty) = true := by
    rw [hnt]; simp only [Bool.not_false, Bool.true_and]; rw [hne]; simp [bne, hneq]
  unfold pruneSingleSib at hp
  simp only [hcond, ↓reduceIte] at hp
  let pred : PersistedClosureProposal → Bool := fun p =>
    let forElim := proposalIsElimination p
    if proposalIsSourceWide p then
      match sib.defects.find? (fun d => d.defectId == p.defectId) with
      | some d => !(d.source == src && fAuthors.any (authorityConflictsWithAuthor p.certifierRecord forElim))
      | none => false
    else
      true
  have hpPred : pred p = true := by
    split at hp
    · rename_i hlen
      have hlenEq : (sib.stagedClosures.filter pred).length = sib.stagedClosures.length := beq_iff_eq.mp hlen
      have hAll : ∀ q ∈ sib.stagedClosures, pred q = true := by
        have hgo : ∀ (xs : List PersistedClosureProposal),
            (xs.filter pred).length = xs.length → ∀ q ∈ xs, pred q = true := by
          intro xs hl q hq
          induction xs with
          | nil => cases hq
          | cons x rest ih =>
            cases hx : pred x with
            | true =>
              simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons] at hl
              rcases List.mem_cons.mp hq with rfl | hr
              · exact hx
              · exact ih (Nat.succ.inj hl) hr
            | false =>
              simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hl
              have := List.length_filter_le (l := rest) (p := pred)
              omega
        exact hgo sib.stagedClosures hlenEq
      exact hAll p hp
    · exact (List.mem_filter.mp hp).2
  dsimp only [pred] at hpPred
  have hsw' : proposalIsSourceWide p = true := hsw
  rw [hsw'] at hpPred
  simp only [↓reduceIte, hfd, hdSrc, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hpPred
  intro a ha
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hpPred a ha)

theorem checkSM1CoordAuthorConflict_extract
    {sm1s : List SM1Record} {src : DefectSource} {fAuthors : List ActorId}
    (h : checkSM1CoordAuthorConflict sm1s src fAuthors = .ok ()) :
    ∀ sm, findSM1? sm1s src = some sm →
      (∀ acc rat, sm.state = .ownerAcceptedRisk acc rat →
        ∀ a ∈ fAuthors, authorityConflictsWithAuthor acc false a = false) ∧
      (∀ priorAcc reop rat, sm.state = .reopenedByOwner priorAcc reop rat →
        (∀ a ∈ fAuthors, authorityConflictsWithAuthor priorAcc false a = false) ∧
        (∀ a ∈ fAuthors, authorityConflictsWithAuthor reop false a = false)) ∧
      (∀ wm, sm.watermark = some wm →
        ∀ a ∈ fAuthors, authorityConflictsWithAuthor wm.acknowledgedBy false a = false) := by
  intro sm hf
  unfold checkSM1CoordAuthorConflict at h
  rw [hf] at h
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · intro acc rat hst a ha
    rw [hst] at h; dsimp only at h
    cases hc : checkCertifierAgainstActors fAuthors acc false with
    | error e => rw [hc] at h; cases h
    | ok _ => exact (checkCertifierAgainstActors_ok_iff _ _ _).mp hc a ha
  · intro priorAcc reop rat hst
    rw [hst] at h; dsimp only at h
    cases hc1 : checkCertifierAgainstActors fAuthors priorAcc false with
    | error e => rw [hc1] at h; cases h
    | ok _ =>
      rw [hc1] at h; dsimp only at h
      cases hc2 : checkCertifierAgainstActors fAuthors reop false with
      | error e => rw [hc2] at h; cases h
      | ok _ =>
        exact ⟨fun a ha => (checkCertifierAgainstActors_ok_iff _ _ _).mp hc1 a ha,
               fun a ha => (checkCertifierAgainstActors_ok_iff _ _ _).mp hc2 a ha⟩
  · intro wm hwm a ha
    split at h
    · cases h
    · rw [hwm] at h
      exact (checkCertifierAgainstActors_ok_iff _ _ _).mp h a ha

structure IngestLoopInv (ownership : RepoOwnership) (s : KernelState) (ledger : RepoLedger)
    (br : BranchRunState) (acc : IngestAcc) : Prop where
  core : CoreInv ownership (stateOfIngestAcc s ledger br acc)
  mono : sm1StepMono ledger.sm1 acc.sm1s
  sibMap : acc.sibRuns.map (fun b => (b.branch.branch, b.runId, b.defects)) =
    s.branchRuns.map (fun b => (b.branch.branch, b.runId, b.defects))
  brInSib : ∃ b0 ∈ acc.sibRuns, b0.branch.branch = br.branch.branch ∧ b0.runId = br.runId

theorem upsertBranchRun_pruneSingleSib_eq
    {runs : List BranchRunState} {br br' : BranchRunState}
    {src : DefectSource} {fAuthors : List ActorId}
    (hbb : br'.branch.branch = br.branch.branch)
    (hbr : ∃ b0 ∈ runs, b0.branch.branch = br.branch.branch ∧ b0.runId = br.runId)
    (_hnd : (runs.map (·.branch.branch)).Nodup) :
    upsertBranchRun (runs.map (pruneSingleSib br.runId src fAuthors)) br' =
    (upsertBranchRun runs br').map fun b =>
      if b.branch.branch == br.branch.branch then br' else pruneSingleSib br.runId src fAuthors b := by
  obtain ⟨b0, hb0In, hb0b, _⟩ := hbr
  have hany1 : (runs.map (pruneSingleSib br.runId src fAuthors)).any (fun x => x.branch.branch == br'.branch.branch) = true :=
    List.any_eq_true.mpr ⟨pruneSingleSib br.runId src fAuthors b0, List.mem_map.mpr ⟨b0, hb0In, rfl⟩,
      by rw [(pruneSingleSib_fields _ _ _ b0).1, hb0b, hbb]; exact beq_self_eq_true _⟩
  have hany2 : runs.any (fun x => x.branch.branch == br'.branch.branch) = true :=
    List.any_eq_true.mpr ⟨b0, hb0In, by rw [hb0b, hbb]; exact beq_self_eq_true _⟩
  unfold upsertBranchRun
  simp only [hany1, hany2, ↓reduceIte, List.map_map]
  apply List.map_congr_left
  intro b _
  dsimp only [Function.comp_def]
  rw [(pruneSingleSib_fields _ _ _ b).1, hbb]
  by_cases h : (b.branch.branch == br.branch.branch) = true
  · simp only [h, ↓reduceIte, hbb, beq_self_eq_true]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem ingestSingleConfirmedDefect_preserves
    {ownership : RepoOwnership} {s : KernelState} {ledger : RepoLedger} {br : BranchRunState}
    {detectedAtHead : CommitSha} {thresh : Nat} {hThresh : thresh >= 2}
    {acc acc' : IngestAcc} {f : ConfirmedDefectFinding}
    (hEjEq : s.ledger.ejectedDefects = ledger.ejectedDefects)
    (hphase : ∃ st rem h, br.phase = .sweeping st rem h)
    (hInv : IngestLoopInv ownership s ledger br acc)
    (hstep : ingestSingleConfirmedDefect s ledger br detectedAtHead thresh hThresh acc f = .ok acc') :
    IngestLoopInv ownership s ledger br acc' := by
  unfold ingestSingleConfirmedDefect at hstep
  by_cases hfRepo : (f.source.repo != ledger.repo) = true
  · simp only [hfRepo, ↓reduceIte] at hstep; cases hstep
  simp only [hfRepo, Bool.false_eq_true, ↓reduceIte] at hstep
  have hfRepoEq : f.source.repo = ledger.repo := by
    cases h : (f.source.repo == ledger.repo)
    · simp [bne, h] at hfRepo
    · exact beq_iff_eq.mp h
  cases hSwept : allExcept
      (fun cid => if br.sweptChanges.contains cid then .ok () else .error (DomainRejection.defectAttributedToUnsweptChange cid))
      f.attributedChanges.changes.toList with
  | error e => rw [hSwept] at hstep; cases hstep
  | ok _ =>
    rw [hSwept] at hstep; dsimp only at hstep
    have hAttrSwept : ∀ cid ∈ f.attributedChanges.changes.toList, br.sweptChanges.contains cid = true := by
      intro cid hcid
      have h1 := forall_of_allExcept_ok hSwept cid hcid
      split at h1
      · rename_i hc; exact hc
      · cases h1
    let fAuthors := activeAuthorsForOccurrence ledger br f.attributedChanges
    cases hSibChk : checkSiblingInFlightVerifyElimConflict acc.sibRuns br.runId f.source fAuthors with
    | error e => rw [hSibChk] at hstep; cases hstep
    | ok _ =>
      rw [hSibChk] at hstep; dsimp only at hstep
      have hSibNoConf : ∀ sib ∈ acc.sibRuns,
          sib.phase.isTerminal = false → sib.runId ≠ br.runId →
          ∀ p forms ls cert ca hs rem,
            sib.phase = .awaitingEffect p (.afterVerifyUpstreamCommit f.source forms ls cert ca hs rem) →
            ∀ a ∈ fAuthors, authorityConflictsWithAuthor cert true a = false := by
        intro sib hsib hnt hneq p forms ls cert ca hs rem hph a ha
        have h1 := forall_of_allExcept_ok hSibChk sib hsib
        have hcond : (!sib.phase.isTerminal && sib.runId != br.runId) = true := by rw [hnt]; simp [bne, hneq]
        rw [hcond] at h1
        simp only [↓reduceIte, hph, beq_self_eq_true, Bool.true_and] at h1
        cases hc : fAuthors.any (authorityConflictsWithAuthor cert true) with
        | true => simp only [hc, ↓reduceIte] at h1; cases h1
        | false => exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hc a ha)
      cases hSm1Coord : checkSM1CoordAuthorConflict acc.sm1s f.source fAuthors with
      | error e => rw [hSm1Coord] at hstep; cases hstep
      | ok _ =>
      rw [hSm1Coord] at hstep; dsimp only at hstep
      have hCoordNoConf := checkSM1CoordAuthorConflict_extract hSm1Coord
      let sibRuns' := pruneConflictingSiblingElimStaged acc.sibRuns br.runId f.source fAuthors
      have hSibMap' : sibRuns'.map (fun b => (b.branch.branch, b.runId, b.defects)) =
          s.branchRuns.map (fun b => (b.branch.branch, b.runId, b.defects)) := by
        dsimp only [sibRuns']
        rw [← hInv.sibMap, pruneConflictingSiblingElimStaged_eq_map, List.map_map]
        apply List.map_congr_left
        intro b _
        dsimp only [Function.comp_def]
        have hf := pruneSingleSib_fields br.runId f.source fAuthors b
        rw [hf.1, hf.2.1, hf.2.2.2.2.2.2.2.1]
      have hBrInSib' : ∃ b0 ∈ sibRuns', b0.branch.branch = br.branch.branch ∧ b0.runId = br.runId := by
        obtain ⟨b0, hb0, hb0b, hb0r⟩ := hInv.brInSib
        exact ⟨pruneSingleSib br.runId f.source fAuthors b0, List.mem_map.mpr ⟨b0, hb0, rfl⟩,
          by rw [(pruneSingleSib_fields _ _ _ b0).1]; exact hb0b,
          by rw [(pruneSingleSib_fields _ _ _ b0).2.1]; exact hb0r⟩
      let s0 := stateOfIngestAcc s ledger br acc
      let brCur : BranchRunState :=
        { br with
          defects := acc.defects
          stagedClosures := acc.staged
          passedWithOverride := hasActiveShippedException acc.defects || br.ciOverrideRationale.isSome }
      have hBrCurIn : brCur ∈ s0.branchRuns := self_mem_upsertBranchRun acc.sibRuns brCur
      have hBrCurVal := hInv.core.branchRunsValid brCur hBrCurIn
      have hBrNotTerm : br.phase.isTerminal = false := by
        obtain ⟨st, rem, h, hph⟩ := hphase; rw [hph]; rfl
      have hSibNd : (acc.sibRuns.map (·.branch.branch)).Nodup := by
        have hEq : s0.branchRuns.map (·.branch.branch) = acc.sibRuns.map (·.branch.branch) := by
          obtain ⟨b0, hb0, hb0b, _⟩ := hInv.brInSib
          exact upsertBranchRun_map_branch_replace hb0 hb0b.symm
        rw [← hEq]; exact hInv.core.branchNamesNodup
      have hSibUpEq : ∀ brNext : BranchRunState, brNext.branch.branch = br.branch.branch →
          upsertBranchRun sibRuns' brNext =
          (upsertBranchRun acc.sibRuns brNext).map (fun b =>
            if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b) :=
        fun brNext hbb => upsertBranchRun_pruneSingleSib_eq hbb hInv.brInSib hSibNd
      have hMemS0OfSib : ∀ b ∈ acc.sibRuns, b.branch.branch ≠ br.branch.branch → b ∈ s0.branchRuns := by
        intro b hb hneq
        obtain ⟨b0, hb0, hb0b, _⟩ := hInv.brInSib
        have hbb : brCur.branch.branch = b0.branch.branch := hb0b.symm
        change b ∈ upsertBranchRun acc.sibRuns brCur
        exact (mem_upsertBranchRun_replace_iff hb0 hSibNd hbb b).mpr (.inr ⟨hb, fun h => hneq ((congrArg (fun x => x.branch.branch) h).trans hb0b)⟩)
      have hRunIdNeqOfBranchNeq : ∀ b ∈ acc.sibRuns, b.branch.branch ≠ br.branch.branch → b.runId ≠ br.runId := by
        intro b hb hneq hridEq
        have hbIn := hMemS0OfSib b hb hneq
        have hEq := mem_eq_of_map_nodup hInv.core.runIdsNodup hbIn hBrCurIn hridEq
        exact hneq (congrArg (fun x => x.branch.branch) hEq)
      cases hFindEx : acc.defects.find? (fun d => defectMatchesFinding d f) with
      | some existing =>
        rw [hFindEx] at hstep
        dsimp only at hstep
        have hExIn : existing ∈ acc.defects := List.mem_of_find?_eq_some hFindEx
        have hExVal := hBrCurVal.2.2.2.2.1 existing hExIn
        have hAccDefNd : (acc.defects.map (·.defectId)).Nodup := by
          have hAll := hInv.core.defectIdsNodup
          rw [List.map_append] at hAll
          have hBrAll := (List.nodup_append.mp hAll).2.1
          rw [List.map_flatMap] at hBrAll
          exact nodup_of_mem_flatMap (f := fun b => b.defects.map (·.defectId)) hBrAll hBrCurIn
        by_cases hNotExc : (!isDefectExcusedByShippedException ledger.repo acc.defects acc.sm1s acc.staged existing f) = true
        · simp only [hNotExc, ↓reduceIte] at hstep
          injection hstep with hAccEq; subst hAccEq
          let staged' := (pruneStagedForSource acc.defects acc.staged existing.source).filter fun p => p.defectId != existing.defectId
          let reopened :=
            if existing.instanceClosure == some .fixedBeforeLanding then
              { existing with detectedAtHead := detectedAtHead, instanceClosure := none, systemicClosure := none }
            else
              { existing with detectedAtHead := detectedAtHead }
          let sm1s' :=
            if existing.instanceClosure == some .fixedBeforeLanding then
              match findSM1? acc.sm1s existing.source with
              | some sm =>
                match sm.state with
                | .eliminatedUpstream forms _ _ =>
                  upsertSM1 acc.sm1s { sm with state := .eliminationFalsified forms existing.attributedChanges }
                | _ => acc.sm1s
              | none => acc.sm1s
            else
              acc.sm1s
          let defects' := acc.defects.map fun x => if x.defectId == existing.defectId then reopened else x
          have hReopFields : reopened.defectId = existing.defectId ∧ reopened.source = existing.source ∧
              reopened.attributedChanges = existing.attributedChanges := by
            dsimp only [reopened]; split <;> exact ⟨rfl, rfl, rfl⟩
          have hDefIdsEq : defects'.map (·.defectId) = acc.defects.map (·.defectId) := by
            dsimp only [defects']; rw [List.map_map]
            apply List.map_congr_left; intro x _
            dsimp only [Function.comp_def]
            split
            · rename_i heq; exact hReopFields.1.trans (beq_iff_eq.mp heq).symm
            · rfl
          have hExp : sm1ExpStep s0.ledger acc.sm1s sm1s' := by
            dsimp only [sm1s']
            split
            · cases hfSm : findSM1? acc.sm1s existing.source with
              | none => exact sm1ExpStep_refl _ _ hInv.core.sm1SourcesNodup
              | some sm =>
                dsimp only
                have hsmIn := List.mem_of_find?_eq_some hfSm
                cases hstSm : sm.state with
                | eliminatedUpstream forms _ _ =>
                  dsimp only
                  let smF := { sm with state := .eliminationFalsified forms existing.attributedChanges }
                  refine ⟨nodup_map_source_upsertSM1_replace hsmIn hInv.core.sm1SourcesNodup rfl, ?_, ?_⟩
                  · intro r0 hr0
                    by_cases hsr : r0.source = sm.source
                    · exact ⟨smF, self_mem_upsertSM1 _ _, hsr.symm⟩
                    · exact ⟨r0, upsertSM1_preserves_other hr0 hsr, rfl⟩
                  · intro r' hr'
                    rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                    · exact .inr ⟨sm, hsmIn, rfl, rfl, rfl, rfl, rfl, .inr ⟨forms, existing.attributedChanges, rfl, hExVal.2.2.2.1⟩⟩
                    · exact .inl hOld
                | defectDetected => exact sm1ExpStep_refl _ _ hInv.core.sm1SourcesNodup
                | eliminationFalsified _ _ => exact sm1ExpStep_refl _ _ hInv.core.sm1SourcesNodup
                | deferredActive _ _ _ => exact sm1ExpStep_refl _ _ hInv.core.sm1SourcesNodup
                | deferredExpired _ _ => exact sm1ExpStep_refl _ _ hInv.core.sm1SourcesNodup
                | ownerAcceptedRisk _ _ => exact sm1ExpStep_refl _ _ hInv.core.sm1SourcesNodup
                | reopenedByOwner _ _ _ => exact sm1ExpStep_refl _ _ hInv.core.sm1SourcesNodup
            · exact sm1ExpStep_refl _ _ hInv.core.sm1SourcesNodup
          have hMonoStep : sm1StepMono acc.sm1s sm1s' := sm1StepMono_of_expStep hInv.core.sm1SourcesNodup hExp
          have hMonoAll : sm1StepMono ledger.sm1 sm1s' := by
            refine ⟨fun r hr pb trig hst r' hr' hsrc b' c' o' hdef => ?_,
                    fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
            · rcases hExp.2.2 r' hr' with hIn0 | ⟨_, _, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
              · exact hInv.mono.1 r hr pb trig hst r' hIn0 hsrc b' c' o' hdef
              · rw [he] at hdef; cases hdef
              · rw [he] at hdef; cases hdef
            · rcases hExp.2.2 r' hr' with hIn0 | ⟨_, _, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
              · exact hInv.mono.2 r hr pf fals hst r' hIn0 hsrc b' c' o' hdef
              · rw [he] at hdef; cases hdef
              · rw [he] at hdef; cases hdef
          have hInvExp := coreInv_of_sm1_exp hInv.core hExp
          let sExp := { s0 with ledger := { s0.ledger with sm1 := sm1s' } }
          let brNext : BranchRunState :=
            { br with
              defects := defects'
              stagedClosures := staged'
              passedWithOverride := hasActiveShippedException defects' || br.ciOverrideRationale.isSome }
          have hUpNew : upsertBranchRun sibRuns' brNext =
              sExp.branchRuns.map (fun b =>
                if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b) := by
            have hEq1 := hSibUpEq brNext rfl
            rw [hEq1]
            have hEq2 : upsertBranchRun acc.sibRuns brNext =
                sExp.branchRuns.map (fun b => if b.branch.branch == br.branch.branch then brNext else b) := by
              obtain ⟨b0, hb0, hb0b, _⟩ := hInv.brInSib
              have hanyA : acc.sibRuns.any (fun x => x.branch.branch == br.branch.branch) = true :=
                List.any_eq_true.mpr ⟨b0, hb0, beq_iff_eq.mpr hb0b⟩
              change upsertBranchRun acc.sibRuns brNext =
                (upsertBranchRun acc.sibRuns brCur).map _
              unfold upsertBranchRun
              simp only [show brNext.branch.branch = br.branch.branch from rfl,
                show brCur.branch.branch = br.branch.branch from rfl, hanyA, ↓reduceIte, List.map_map]
              apply List.map_congr_left; intro b _; dsimp only [Function.comp_def]
              by_cases h : (b.branch.branch == br.branch.branch) = true
              · simp [h, brCur]
              · simp [h]
            rw [hEq2, List.map_map]
            apply List.map_congr_left; intro b _; dsimp only [Function.comp_def]
            by_cases h : (b.branch.branch == br.branch.branch) = true
            · simp [h, brNext]
            · simp [h]
          have hDefSub : ∀ d' ∈ defects', ∃ d ∈ acc.defects,
              d'.defectId = d.defectId ∧ d'.source = d.source ∧ d'.attributedChanges = d.attributedChanges ∧
              (d'.systemicClosure = none ∨ d'.systemicClosure = d.systemicClosure) ∧
              (d'.instanceClosure = none ∨ d'.instanceClosure = d.instanceClosure) := by
            intro d' hd'
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd'
            by_cases hxeq : (x.defectId == existing.defectId) = true
            · have heq := mem_eq_of_map_nodup hAccDefNd hx hExIn (beq_iff_eq.mp hxeq); subst heq
              simp only [hxeq, ↓reduceIte]
              dsimp only [reopened]; split
              · exact ⟨x, hx, rfl, rfl, rfl, .inl rfl, .inl rfl⟩
              · exact ⟨x, hx, rfl, rfl, rfl, .inr rfl, .inr rfl⟩
            · simp only [hxeq, Bool.false_eq_true, ↓reduceIte]
              exact ⟨x, hx, rfl, rfl, rfl, .inr rfl, .inr rfl⟩
          have hElimSub : ∀ src sm1? a,
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot (stateOfIngestAcc s ledger br
                { defects := defects', sm1s := sm1s', staged := staged', sibRuns := sibRuns',
                  totalObs := acc.totalObs, openIds := acc.openIds ++ [existing.defectId] })) sExp.ledger src sm1? →
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sExp) sExp.ledger src sm1? := by
            intro src sm1? a ha
            unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha ⊢
            rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with hActEj | hSeen
            · left
              rw [mem_eraseDups_iff, List.mem_append] at hActEj ⊢
              rcases hActEj with hAct | hEj
              · left
                obtain ⟨b', hb'F, hdB⟩ := List.mem_flatMap.mp hAct
                rw [List.mem_filter] at hb'F
                obtain ⟨hb'In, hb'Nt⟩ := hb'F
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'In
                rw [hUpNew] at hb'In
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'In
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq
                  simp only [hxb, ↓reduceIte] at hb'Nt hdB
                  obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                  rw [List.mem_filter] at hd'F
                  obtain ⟨d, hdIn, _, hdSrc, hdAttr, _, _⟩ := hDefSub d' hd'F.1
                  refine List.mem_flatMap.mpr ⟨brCur, List.mem_filter.mpr ⟨hBrCurIn, hb'Nt⟩,
                    List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, by rw [← hdSrc]; exact hd'F.2⟩, ?_⟩⟩
                  simpa [brNext, brCur, hdAttr] using haD
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hb'Nt hdB
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.1] at hb'Nt
                  rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.1] at hdB
                  exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbIn, hb'Nt⟩, hdB⟩
              · exact .inr hEj
            · exact .inr hSeen
          have hDefAuthorsSub : ∀ src (pred : ChangeDefect → Bool),
              (∀ d, d.systemicClosure = none → pred d = false) →
              (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
              ∀ a ∈ defectsAuthorsForSource (takeSnapshot (stateOfIngestAcc s ledger br
                { defects := defects', sm1s := sm1s', staged := staged', sibRuns := sibRuns',
                  totalObs := acc.totalObs, openIds := acc.openIds ++ [existing.defectId] })) sExp.ledger src pred,
              a ∈ defectsAuthorsForSource (takeSnapshot sExp) sExp.ledger src pred := by
            intro src pred hNone hCong a ha
            unfold defectsAuthorsForSource takeSnapshot at ha ⊢
            rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with hEj | hBr
            · exact .inl hEj
            · right
              obtain ⟨b', hb'In, hdB⟩ := List.mem_flatMap.mp hBr
              change b' ∈ upsertBranchRun sibRuns' brNext at hb'In
              rw [hUpNew] at hb'In
              obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'In
              by_cases hxb : (b.branch.branch == br.branch.branch) = true
              · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                subst hEq
                simp only [hxb, ↓reduceIte] at hdB
                obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                rw [List.mem_filter] at hd'F
                have h12 := (Bool.and_eq_true _ _).mp hd'F.2
                obtain ⟨d, hdIn, _, hdSrc, hdAttr, hdSys, _⟩ := hDefSub d' hd'F.1
                rcases hdSys with hSysNone | hSysEq
                · rw [hNone d' hSysNone] at h12; cases h12.2
                · refine List.mem_flatMap.mpr ⟨brCur, hBrCurIn,
                    List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, ?_⟩, ?_⟩⟩
                  · rw [← hdSrc, ← hCong d' d hSysEq]; exact hd'F.2
                  · simpa [brNext, brCur, hdAttr] using haD
              · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hdB
                have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.1] at hdB
                exact List.mem_flatMap.mpr ⟨b, hbIn, hdB⟩
          have hStagedSub : ∀ p ∈ staged', p ∈ acc.staged := fun p hp =>
            (List.mem_filter.mp (List.mem_filter.mp hp).1).1
          refine ⟨?_, hMonoAll, hSibMap', hBrInSib'⟩
          refine
            { repoEq := hInvExp.repoEq
              ownershipEq := hInvExp.ownershipEq
              branchNamesNodup := by
                change ((upsertBranchRun sibRuns' brNext).map (·.branch.branch)).Nodup
                rw [hUpNew, List.map_map]
                have hEq : (sExp.branchRuns.map (fun x => (if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x).branch.branch)) =
                    sExp.branchRuns.map (·.branch.branch) := by
                  apply List.map_congr_left; intro b _
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · simp [(beq_iff_eq.mp h).symm, brNext]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).1]
                exact hEq ▸ hInvExp.branchNamesNodup
              runIdsNodup := by
                change ((upsertBranchRun sibRuns' brNext).map (·.runId)).Nodup
                rw [hUpNew, List.map_map]
                have hEq : (sExp.branchRuns.map (fun x => (if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x).runId)) =
                    sExp.branchRuns.map (·.runId) := by
                  apply List.map_congr_left; intro b hb
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.1]
                exact hEq ▸ hInvExp.runIdsNodup
              nonTerminalChangesNodup := by
                change (((upsertBranchRun sibRuns' brNext).filter fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId)).Nodup
                rw [hUpNew, List.filter_map, List.flatMap_map]
                have hEq : (sExp.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun x => if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x)) =
                    (sExp.branchRuns.filter fun x => !x.phase.isTerminal) := by
                  apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.2.1]
                rw [hEq]
                have hFmEq : ((sExp.branchRuns.filter fun x => !x.phase.isTerminal).flatMap fun b =>
                    (if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b).changes.map (·.changeId)) =
                    ((sExp.branchRuns.filter fun x => !x.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId)) := by
                  apply list_flatMap_congr; intro b hb
                  have hbIn := (List.mem_filter.mp hb).1
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.2.2.2.1]
                exact hFmEq ▸ hInvExp.nonTerminalChangesNodup
              changeAuthorKeysNodup := hInvExp.changeAuthorKeysNodup
              sm1SourcesNodup := hInvExp.sm1SourcesNodup
              defectIdsNodup := by
                change ((sExp.ledger.ejectedDefects ++ (upsertBranchRun sibRuns' brNext).flatMap (·.defects)).map (·.defectId)).Nodup
                rw [hUpNew, List.map_append, List.map_flatMap, List.flatMap_map]
                have hFmEq : (sExp.branchRuns.flatMap fun b =>
                    (if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b).defects.map (·.defectId)) =
                    (sExp.branchRuns.flatMap fun b => b.defects.map (·.defectId)) := by
                  apply list_flatMap_congr; intro b hb
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp only [h, ↓reduceIte]; exact hDefIdsEq
                  · simp only [h, Bool.false_eq_true, ↓reduceIte, (pruneSingleSib_fields _ _ _ b).2.2.2.2.2.2.2.1]
                rw [hFmEq, ← List.map_flatMap, ← List.map_append]
                exact hInvExp.defectIdsNodup
              sm1Valid := by
                intro r hr
                obtain ⟨r1, r2, r3, r4⟩ := hInvExp.sm1Valid r hr
                refine ⟨r1, r2, ?_, ?_⟩
                · cases hst : r.state with
                  | defectDetected => trivial
                  | deferredExpired _ _ => rw [hst] at r3; exact r3
                  | eliminationFalsified _ _ => rw [hst] at r3; exact r3
                  | deferredActive _ _ _ =>
                    rw [hst] at r3
                    exact ⟨r3.1, r3.2.1, r3.2.2.1, vsa_of_sub r3.2.2.2 (hElimSub r.source (some r))⟩
                  | eliminatedUpstream _ cert _ =>
                    rw [hst] at r3
                    apply vsa_of_sub r3; intro a ha; exact hElimSub r.source (some r) a ha
                  | ownerAcceptedRisk acc _ =>
                    rw [hst] at r3
                    exact vsa_of_sub r3 (eraseDups_append_sub (hElimSub r.source (some r))
                      (hDefAuthorsSub r.source _ (fun d hn => by rw [hn]) (fun d1 d2 he => by rw [he])))
                  | reopenedByOwner pAcc reop _ =>
                    rw [hst] at r3
                    exact ⟨vsa_of_sub r3.1 (eraseDups_append_sub (hElimSub r.source (some r))
                             (hDefAuthorsSub r.source _ (fun d hn => by rw [hn]) (fun d1 d2 he => by rw [he]))),
                           vsa_of_sub r3.2 (eraseDups_append_sub (hElimSub r.source (some r))
                             (hDefAuthorsSub r.source _ (fun d hn => by rw [hn]) (fun d1 d2 he => by rw [he])))⟩
                · intro wm hwm
                  obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                  exact ⟨w1, w2, vsa_of_sub w3 (eraseDups_append_sub (hElimSub r.source (some r))
                    (hDefAuthorsSub r.source _ (fun d hn => by rw [hn]) (fun d1 d2 he => by rw [he])))⟩
              ejectedDefectsValid := hInvExp.ejectedDefectsValid
              branchRunsValid := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq
                  simp only [hxb, ↓reduceIte]
                  obtain ⟨b1, b2, b3, b4, b5, b6, _, b8, _, _, _⟩ := hInvExp.branchRunsValid brCur hBrCurIn
                  refine ⟨b1, b2, b3, b4, ?_, b6, ?_, ?_, rfl, ?_, ?_⟩
                  · intro d' hd'
                    obtain ⟨d, hdIn, _, hdSrc, hdAttr, hdSys, hdInst⟩ := hDefSub d' hd'
                    obtain ⟨hs1, ⟨v1, v2, v3, v4, v5⟩⟩ := b5 d hdIn
                    refine ⟨by rw [hdAttr]; exact hs1, by rw [hdSrc]; exact v1, by rw [hdSrc]; exact v2, by rw [hdAttr]; exact v3, ?_, ?_⟩
                    · intro rr app rat attr hic
                      rcases hdInst with hN | hEqI
                      · rw [hN] at hic; cases hic
                      · rw [hdAttr]; exact v4 rr app rat attr (hEqI.symm.trans hic)
                    · intro sc hsc
                      rcases hdSys with hN | hEqS
                      · rw [hN] at hsc; cases hsc
                      · rw [hdSrc, hdAttr]; exact v5 sc (hEqS.symm.trans hsc)
                  · intro p tgt hph
                    obtain ⟨st, rem, h, hsw⟩ := hphase
                    change br.phase = _ at hph; rw [hsw] at hph; cases hph
                  · intro hne
                    have hneOld : acc.staged ≠ [] := fun h => hne (by
                      apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                      have := hStagedSub p hp; rw [h] at this; cases this)
                    obtain ⟨s1, s2, s3⟩ := b8 hneOld
                    refine ⟨s1, nodup_map_filter (nodup_map_filter s2), fun p hp => ?_⟩
                    have hpOld := hStagedSub p hp
                    have hpNeqEx : (p.defectId == existing.defectId) = false := by
                      have := (List.mem_filter.mp hp).2
                      cases h : (p.defectId == existing.defectId)
                      · rfl
                      · simp [bne, h] at this
                    obtain ⟨d, hfd, hauth⟩ := s3 p hpOld
                    have hdIn := List.mem_of_find?_eq_some hfd
                    have hdId : d.defectId = p.defectId := beq_iff_eq.mp (List.find?_some (p := fun x : ChangeDefect => x.defectId == p.defectId) hfd)
                    have hdNeqEx : (d.defectId == existing.defectId) = false := by rw [hdId]; exact hpNeqEx
                    have hdInNew : d ∈ defects' :=
                      List.mem_map.mpr ⟨d, hdIn, by simp [hdNeqEx]⟩
                    have hndDef' : (defects'.map (·.defectId)).Nodup := by rw [hDefIdsEq]; exact hAccDefNd
                    have hfd' : defects'.find? (fun x => x.defectId == p.defectId) = some d := by
                      rw [← hdId]; exact find?_eq_some_of_mem_nodup (f := ChangeDefect.defectId) hndDef' hdInNew
                    refine ⟨d, hfd', ?_⟩
                    exact vsa_of_sub hauth (stagedProposalAuthors_sub (hElimSub d.source _) (fun _ ha => ha))
                  · intro hreq
                    obtain ⟨st, rem, h, hsw⟩ := hphase
                    change requiresClosedDefectsForPhase br.phase = true at hreq
                    rw [hsw] at hreq; cases hreq
                  · obtain ⟨st, rem, h, hsw⟩ := hphase
                    unfold branchRunPhaseConsistency
                    change (∀ rs h0 rem0, br.phase = _ → _) ∧ (match br.phase with | _ => _)
                    rw [hsw]; exact ⟨fun _ _ _ h0 => (by cases h0), trivial⟩
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInvExp.branchRunsValid b hbIn
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  refine ⟨by rw [hpf.2.2.2.2.1]; exact b1,
                          by rw [hpf.2.2.2.2.2.2.1]; exact b2,
                          by rw [hpf.2.2.2.1, hpf.1]; exact b3,
                          by rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact b4,
                          by rw [hpf.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.1, hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact b5,
                          by rw [hpf.2.2.2.2.2.2.2.2.1, hpf.2.1]; exact b6,
                          ?_, ?_,
                          by rw [hpf.2.2.2.2.2.2.2.2.2.1]; unfold hasBranchRunOverride; rw [hpf.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.2.2.1]; exact b9,
                          ?_,
                          by unfold branchRunPhaseConsistency hasBranchRunOverride at b11 ⊢
                             rw [hpf.2.2.1, hpf.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.2.2.1]
                             refine ⟨b11.1, ?_⟩
                             cases hbp : b.phase with
                             | awaitingEffect _ tgt =>
                               cases tgt with
                               | afterCleanup out => cases out <;> (rw [hbp] at b11; exact b11.2)
                               | _ => rw [hbp] at b11; exact b11.2
                             | parkedForOwner rs tgt =>
                               cases tgt with
                               | resumeWorktreePrepare sh =>
                                 rw [hbp] at b11
                                 apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                                 have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [b11.2] at this; cases this
                               | resumeCleanup out => cases out <;> (rw [hbp] at b11; exact b11.2)
                               | _ => rw [hbp] at b11; exact b11.2
                             | _ => rw [hbp] at b11; exact b11.2⟩
                  · intro p tgt hph
                    rw [hpf.2.2.1] at hph
                    obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                    exact ⟨p1, by rw [hpf.2.1]; exact p2, fun src forms ls cert ca hs rem ht =>
                      vsa_of_sub (p3 src forms ls cert ca hs rem ht) (fun a ha => hElimSub src _ a ha)⟩
                  · intro hne
                    have hneOld : b.stagedClosures ≠ [] := fun h => hne (by
                      apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                      have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [h] at this; cases this)
                    obtain ⟨s1, s2, s3⟩ := b8 hneOld
                    refine ⟨by rw [hpf.2.2.1]; exact s1, pruneSingleSib_staged_nodup _ _ _ b s2, fun p hp => ?_⟩
                    obtain ⟨d, hfd, hauth⟩ := s3 p (hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp)
                    refine ⟨d, by rw [hpf.2.2.2.2.2.2.2.1]; exact hfd, ?_⟩
                    exact vsa_of_sub hauth (stagedProposalAuthors_sub (hElimSub d.source _)
                      (by rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact fun _ ha => ha))
                  · intro hreq
                    rw [hpf.2.2.1] at hreq
                    obtain ⟨sn, ha⟩ := b10 hreq
                    refine ⟨?_, by rw [hpf.2.2.2.2.2.2.2.1]; exact ha⟩
                    apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                    have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [sn] at this; cases this
              escapesValid := hInvExp.escapesValid
              pendingAgentSafe := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInvExp.pendingAgentSafe brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  unfold isSafePhase isSafePending isSafeAgentCmd
                  rw [hpf.2.2.1, hpf.2.1, hpf.2.2.2.1]
                  exact hInvExp.pendingAgentSafe b hbIn
              prePushSafe := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInvExp.prePushSafe brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  have hp := hInvExp.prePushSafe b hbIn
                  unfold prePushPhaseInv at hp ⊢
                  rw [hpf.2.2.1, hpf.2.1, hpf.2.2.2.2.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.1]
                  exact hp
              recheckWF := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInvExp.recheckWF brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.1]
                  exact hInvExp.recheckWF b hbIn
              defectChangesInSeen := by
                intro d' hd'
                rcases List.mem_append.mp hd' with hEj | hBr
                · exact hInvExp.defectChangesInSeen d' (List.mem_append_left _ hEj)
                · obtain ⟨b', hb'In, hdIn⟩ := List.mem_flatMap.mp hBr
                  change b' ∈ upsertBranchRun sibRuns' brNext at hb'In
                  rw [hUpNew] at hb'In
                  obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'In
                  by_cases hxb : (b.branch.branch == br.branch.branch) = true
                  · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                    subst hEq; simp only [hxb, ↓reduceIte] at hdIn
                    obtain ⟨d, hdOld, _, hdSrc, hdAttr, _, _⟩ := hDefSub d' hdIn
                    rw [hdSrc, hdAttr]
                    exact hInvExp.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨brCur, hBrCurIn, hdOld⟩))
                  · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hdIn
                    rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.1] at hdIn
                    exact hInvExp.defectChangesInSeen d' (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbIn, hdIn⟩))
              sm1SeenNodup := hInvExp.sm1SeenNodup
              branchChangesNodup := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInvExp.branchChangesNodup brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact hInvExp.branchChangesNodup b hbIn
              settledSeqLe := by
                intro b' hb' k hk
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte] at hk; exact hInvExp.settledSeqLe brCur hBrCurIn k hk
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hk
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.2.1] at hk
                  exact hInvExp.settledSeqLe b hbIn k hk
              pendingMetaValid := by
                intro b' hb' p tgt hph
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte] at hph ⊢
                  exact hInvExp.pendingMetaValid brCur hBrCurIn p tgt hph
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hph ⊢
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.1] at hph
                  obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInvExp.pendingMetaValid b hbIn p tgt hph
                  refine ⟨pm1, by rw [hpf.2.2.2.2.2.2.2.2.1]; exact pm2, ?_, pm4, pm5⟩
                  generalize p.command = cmd at pm3 ⊢
                  cases cmd <;> simp only [validatePendingEffectCommand, hpf.2.1] at pm3 ⊢ <;> exact pm3
              custodyValid := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInvExp.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInvExp.custodyValid brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.2.2.2.2.1]
                  exact hInvExp.custodyValid b hbIn
              escapesOccInLedger := hInvExp.escapesOccInLedger }
        · simp only [hNotExc, Bool.false_eq_true, ↓reduceIte] at hstep
          injection hstep with hAccEq; subst hAccEq
          let refreshed := { existing with detectedAtHead := detectedAtHead }
          let defects' := acc.defects.map fun x => if x.defectId == existing.defectId then refreshed else x
          have hDefIdsEq : defects'.map (·.defectId) = acc.defects.map (·.defectId) := by
            dsimp only [defects']; rw [List.map_map]
            apply List.map_congr_left; intro x _; dsimp only [Function.comp_def]
            split
            · rename_i heq; exact (beq_iff_eq.mp heq).symm
            · rfl
          let brNext : BranchRunState :=
            { br with
              defects := defects'
              stagedClosures := acc.staged
              passedWithOverride := hasActiveShippedException defects' || br.ciOverrideRationale.isSome }
          have hUpNew : upsertBranchRun sibRuns' brNext =
              s0.branchRuns.map (fun b =>
                if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b) := by
            rw [hSibUpEq brNext rfl]
            obtain ⟨b0, hb0, hb0b, _⟩ := hInv.brInSib
            have hanyA : acc.sibRuns.any (fun x => x.branch.branch == br.branch.branch) = true :=
              List.any_eq_true.mpr ⟨b0, hb0, beq_iff_eq.mpr hb0b⟩
            change (upsertBranchRun acc.sibRuns brNext).map _ = (upsertBranchRun acc.sibRuns brCur).map _
            unfold upsertBranchRun
            simp only [show brNext.branch.branch = br.branch.branch from rfl,
              show brCur.branch.branch = br.branch.branch from rfl, hanyA, ↓reduceIte, List.map_map]
            apply List.map_congr_left; intro b _; dsimp only [Function.comp_def]
            by_cases h : (b.branch.branch == br.branch.branch) = true
            · simp [h, brNext, brCur]
            · simp [h]
          have hDefRel : ∀ d' ∈ defects', ∃ d ∈ acc.defects,
              d'.defectId = d.defectId ∧ d'.source = d.source ∧ d'.attributedChanges = d.attributedChanges ∧
              d'.systemicClosure = d.systemicClosure ∧ d'.instanceClosure = d.instanceClosure := by
            intro d' hd'
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd'
            by_cases hxeq : (x.defectId == existing.defectId) = true
            · have heq := mem_eq_of_map_nodup hAccDefNd hx hExIn (beq_iff_eq.mp hxeq); subst heq
              simp only [hxeq, ↓reduceIte]; exact ⟨x, hx, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [hxeq, Bool.false_eq_true, ↓reduceIte]; exact ⟨x, hx, rfl, rfl, rfl, rfl, rfl⟩
          have hElimSub : ∀ src sm1? a,
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot (stateOfIngestAcc s ledger br
                { acc with defects := defects', sibRuns := sibRuns' })) s0.ledger src sm1? →
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s0) s0.ledger src sm1? := by
            intro src sm1? a ha
            unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha ⊢
            rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with hActEj | hSeen
            · left; rw [mem_eraseDups_iff, List.mem_append] at hActEj ⊢
              rcases hActEj with hAct | hEj
              · left
                obtain ⟨b', hb'F, hdB⟩ := List.mem_flatMap.mp hAct
                rw [List.mem_filter] at hb'F
                obtain ⟨hb'In, hb'Nt⟩ := hb'F
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'In
                rw [hUpNew] at hb'In
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'In
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte] at hb'Nt hdB
                  obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                  rw [List.mem_filter] at hd'F
                  obtain ⟨d, hdIn, _, hdSrc, hdAttr, _, _⟩ := hDefRel d' hd'F.1
                  refine List.mem_flatMap.mpr ⟨brCur, List.mem_filter.mpr ⟨hBrCurIn, hb'Nt⟩,
                    List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, by rw [← hdSrc]; exact hd'F.2⟩, ?_⟩⟩
                  simpa [brNext, brCur, hdAttr] using haD
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hb'Nt hdB
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.1] at hb'Nt
                  rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.1] at hdB
                  exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbIn, hb'Nt⟩, hdB⟩
              · exact .inr hEj
            · exact .inr hSeen
          have hDefAuthorsSub : ∀ src (pred : ChangeDefect → Bool),
              (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
              ∀ a ∈ defectsAuthorsForSource (takeSnapshot (stateOfIngestAcc s ledger br
                { acc with defects := defects', sibRuns := sibRuns' })) s0.ledger src pred,
              a ∈ defectsAuthorsForSource (takeSnapshot s0) s0.ledger src pred := by
            intro src pred hCong a ha
            unfold defectsAuthorsForSource takeSnapshot at ha ⊢
            rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with hEj | hBr
            · exact .inl hEj
            · right
              obtain ⟨b', hb'In, hdB⟩ := List.mem_flatMap.mp hBr
              change b' ∈ upsertBranchRun sibRuns' brNext at hb'In
              rw [hUpNew] at hb'In
              obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'In
              by_cases hxb : (b.branch.branch == br.branch.branch) = true
              · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                subst hEq; simp only [hxb, ↓reduceIte] at hdB
                obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                rw [List.mem_filter] at hd'F
                obtain ⟨d, hdIn, _, hdSrc, hdAttr, hdSys, _⟩ := hDefRel d' hd'F.1
                refine List.mem_flatMap.mpr ⟨brCur, hBrCurIn,
                  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdIn, ?_⟩, ?_⟩⟩
                · rw [← hdSrc, ← hCong d' d hdSys]; exact hd'F.2
                · simpa [brNext, brCur, hdAttr] using haD
              · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hdB
                have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.1] at hdB
                exact List.mem_flatMap.mpr ⟨b, hbIn, hdB⟩
          refine ⟨?_, hInv.mono, hSibMap', hBrInSib'⟩
          refine
            { repoEq := hInv.core.repoEq
              ownershipEq := hInv.core.ownershipEq
              branchNamesNodup := by
                change ((upsertBranchRun sibRuns' brNext).map (·.branch.branch)).Nodup
                rw [hUpNew, List.map_map]
                have hEq : (s0.branchRuns.map (fun x => (if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x).branch.branch)) =
                    s0.branchRuns.map (·.branch.branch) := by
                  apply List.map_congr_left; intro b _
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · simp [(beq_iff_eq.mp h).symm, brNext]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).1]
                exact hEq ▸ hInv.core.branchNamesNodup
              runIdsNodup := by
                change ((upsertBranchRun sibRuns' brNext).map (·.runId)).Nodup
                rw [hUpNew, List.map_map]
                have hEq : (s0.branchRuns.map (fun x => (if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x).runId)) =
                    s0.branchRuns.map (·.runId) := by
                  apply List.map_congr_left; intro b hb
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.1]
                exact hEq ▸ hInv.core.runIdsNodup
              nonTerminalChangesNodup := by
                change (((upsertBranchRun sibRuns' brNext).filter fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId)).Nodup
                rw [hUpNew, List.filter_map, List.flatMap_map]
                have hEq : (s0.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun x => if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x)) =
                    (s0.branchRuns.filter fun x => !x.phase.isTerminal) := by
                  apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.2.1]
                rw [hEq]
                have hFmEq : ((s0.branchRuns.filter fun x => !x.phase.isTerminal).flatMap fun b =>
                    (if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b).changes.map (·.changeId)) =
                    ((s0.branchRuns.filter fun x => !x.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId)) := by
                  apply list_flatMap_congr; intro b hb
                  have hbIn := (List.mem_filter.mp hb).1
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.2.2.2.1]
                exact hFmEq ▸ hInv.core.nonTerminalChangesNodup
              changeAuthorKeysNodup := hInv.core.changeAuthorKeysNodup
              sm1SourcesNodup := hInv.core.sm1SourcesNodup
              defectIdsNodup := by
                change ((s0.ledger.ejectedDefects ++ (upsertBranchRun sibRuns' brNext).flatMap (·.defects)).map (·.defectId)).Nodup
                rw [hUpNew, List.map_append, List.map_flatMap, List.flatMap_map]
                have hFmEq : (s0.branchRuns.flatMap fun b =>
                    (if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b).defects.map (·.defectId)) =
                    (s0.branchRuns.flatMap fun b => b.defects.map (·.defectId)) := by
                  apply list_flatMap_congr; intro b hb
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp only [h, ↓reduceIte]; exact hDefIdsEq
                  · simp only [h, Bool.false_eq_true, ↓reduceIte, (pruneSingleSib_fields _ _ _ b).2.2.2.2.2.2.2.1]
                rw [hFmEq, ← List.map_flatMap, ← List.map_append]
                exact hInv.core.defectIdsNodup
              sm1Valid := by
                intro r hr
                obtain ⟨r1, r2, r3, r4⟩ := hInv.core.sm1Valid r hr
                refine ⟨r1, r2, ?_, ?_⟩
                · cases hst : r.state with
                  | defectDetected => trivial
                  | deferredExpired _ _ => rw [hst] at r3; exact r3
                  | eliminationFalsified _ _ => rw [hst] at r3; exact r3
                  | deferredActive _ _ _ =>
                    rw [hst] at r3
                    exact ⟨r3.1, r3.2.1, r3.2.2.1, vsa_of_sub r3.2.2.2 (hElimSub r.source (some r))⟩
                  | eliminatedUpstream _ cert _ =>
                    rw [hst] at r3
                    exact vsa_of_sub r3 (fun a ha => hElimSub r.source (some r) a ha)
                  | ownerAcceptedRisk acc _ =>
                    rw [hst] at r3
                    exact vsa_of_sub r3 (eraseDups_append_sub (hElimSub r.source (some r))
                      (hDefAuthorsSub r.source _ (fun _ _ he => by simp [he])))
                  | reopenedByOwner _ _ _ =>
                    rw [hst] at r3
                    exact ⟨vsa_of_sub r3.1 (eraseDups_append_sub (hElimSub r.source (some r))
                             (hDefAuthorsSub r.source _ (fun _ _ he => by simp [he]))),
                           vsa_of_sub r3.2 (eraseDups_append_sub (hElimSub r.source (some r))
                             (hDefAuthorsSub r.source _ (fun _ _ he => by simp [he])))⟩
                · intro wm hwm
                  obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                  exact ⟨w1, w2, vsa_of_sub w3 (eraseDups_append_sub (hElimSub r.source (some r))
                    (hDefAuthorsSub r.source _ (fun _ _ he => by simp [he])))⟩
              ejectedDefectsValid := hInv.core.ejectedDefectsValid
              branchRunsValid := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]
                  obtain ⟨b1, b2, b3, b4, b5, b6, _, b8, _, _, _⟩ := hInv.core.branchRunsValid brCur hBrCurIn
                  refine ⟨b1, b2, b3, b4, ?_, b6, ?_, ?_, rfl, ?_, ?_⟩
                  · intro d' hd'
                    obtain ⟨d, hdIn, _, hdSrc, hdAttr, hdSys, hdInst⟩ := hDefRel d' hd'
                    obtain ⟨hs1, ⟨v1, v2, v3, v4, v5⟩⟩ := b5 d hdIn
                    refine ⟨by rw [hdAttr]; exact hs1, by rw [hdSrc]; exact v1, by rw [hdSrc]; exact v2, by rw [hdAttr]; exact v3,
                      fun rr app rat attr hic => by rw [hdAttr]; exact v4 rr app rat attr (hdInst.symm.trans hic),
                      fun sc hsc => by rw [hdSrc, hdAttr]; exact v5 sc (hdSys.symm.trans hsc)⟩
                  · intro p tgt hph
                    obtain ⟨st, rem, h, hsw⟩ := hphase
                    change br.phase = _ at hph; rw [hsw] at hph; cases hph
                  · intro hne
                    obtain ⟨s1, s2, s3⟩ := b8 hne
                    refine ⟨s1, s2, fun p hp => ?_⟩
                    obtain ⟨d, hfd, hauth⟩ := s3 p hp
                    have hdIn := List.mem_of_find?_eq_some hfd
                    have hdId : d.defectId = p.defectId := beq_iff_eq.mp (List.find?_some (p := fun x : ChangeDefect => x.defectId == p.defectId) hfd)
                    let d' := if d.defectId == existing.defectId then refreshed else d
                    have hd'In : d' ∈ defects' := List.mem_map.mpr ⟨d, hdIn, rfl⟩
                    have hd'Fields : d'.defectId = d.defectId ∧ d'.source = d.source ∧ d'.attributedChanges = d.attributedChanges := by
                      dsimp only [d']; split
                      · rename_i heq
                        have := mem_eq_of_map_nodup hAccDefNd hdIn hExIn (beq_iff_eq.mp heq); subst this
                        exact ⟨rfl, rfl, rfl⟩
                      · exact ⟨rfl, rfl, rfl⟩
                    have hndDef' : (defects'.map (·.defectId)).Nodup := by rw [hDefIdsEq]; exact hAccDefNd
                    have hfd' : defects'.find? (fun x => x.defectId == p.defectId) = some d' := by
                      rw [← hdId, ← hd'Fields.1]
                      exact find?_eq_some_of_mem_nodup (f := ChangeDefect.defectId) hndDef' hd'In
                    refine ⟨d', hfd', ?_⟩
                    exact vsa_of_sub hauth (stagedProposalAuthors_sub
                      (by rw [hd'Fields.2.1]; exact hElimSub d.source _)
                      (by rw [hd'Fields.2.2]; exact fun _ ha => ha))
                  · intro hreq
                    obtain ⟨st, rem, h, hsw⟩ := hphase
                    change requiresClosedDefectsForPhase br.phase = true at hreq
                    rw [hsw] at hreq; cases hreq
                  · obtain ⟨st, rem, h, hsw⟩ := hphase
                    unfold branchRunPhaseConsistency
                    change (∀ rs h0 rem0, br.phase = _ → _) ∧ (match br.phase with | _ => _)
                    rw [hsw]; exact ⟨fun _ _ _ h0 => (by cases h0), trivial⟩
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.core.branchRunsValid b hbIn
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  refine ⟨by rw [hpf.2.2.2.2.1]; exact b1,
                          by rw [hpf.2.2.2.2.2.2.1]; exact b2,
                          by rw [hpf.2.2.2.1, hpf.1]; exact b3,
                          by rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact b4,
                          by rw [hpf.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.1, hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact b5,
                          by rw [hpf.2.2.2.2.2.2.2.2.1, hpf.2.1]; exact b6,
                          ?_, ?_,
                          by rw [hpf.2.2.2.2.2.2.2.2.2.1]; unfold hasBranchRunOverride; rw [hpf.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.2.2.1]; exact b9,
                          ?_,
                          by unfold branchRunPhaseConsistency hasBranchRunOverride at b11 ⊢
                             rw [hpf.2.2.1, hpf.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.2.2.1]
                             refine ⟨b11.1, ?_⟩
                             cases hbp : b.phase with
                             | awaitingEffect _ tgt =>
                               cases tgt with
                               | afterCleanup out => cases out <;> (rw [hbp] at b11; exact b11.2)
                               | _ => rw [hbp] at b11; exact b11.2
                             | parkedForOwner rs tgt =>
                               cases tgt with
                               | resumeWorktreePrepare sh =>
                                 rw [hbp] at b11
                                 apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                                 have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [b11.2] at this; cases this
                               | resumeCleanup out => cases out <;> (rw [hbp] at b11; exact b11.2)
                               | _ => rw [hbp] at b11; exact b11.2
                             | _ => rw [hbp] at b11; exact b11.2⟩
                  · intro p tgt hph
                    rw [hpf.2.2.1] at hph
                    obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                    exact ⟨p1, by rw [hpf.2.1]; exact p2, fun src forms ls cert ca hs rem ht =>
                      vsa_of_sub (p3 src forms ls cert ca hs rem ht) (fun a ha => hElimSub src _ a ha)⟩
                  · intro hne
                    have hneOld : b.stagedClosures ≠ [] := fun h => hne (by
                      apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                      have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [h] at this; cases this)
                    obtain ⟨s1, s2, s3⟩ := b8 hneOld
                    refine ⟨by rw [hpf.2.2.1]; exact s1, pruneSingleSib_staged_nodup _ _ _ b s2, fun p hp => ?_⟩
                    obtain ⟨d, hfd, hauth⟩ := s3 p (hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp)
                    refine ⟨d, by rw [hpf.2.2.2.2.2.2.2.1]; exact hfd, ?_⟩
                    exact vsa_of_sub hauth (stagedProposalAuthors_sub (hElimSub d.source _)
                      (by rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact fun _ ha => ha))
                  · intro hreq
                    rw [hpf.2.2.1] at hreq
                    obtain ⟨sn, ha⟩ := b10 hreq
                    refine ⟨?_, by rw [hpf.2.2.2.2.2.2.2.1]; exact ha⟩
                    apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                    have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [sn] at this; cases this
              escapesValid := hInv.core.escapesValid
              pendingAgentSafe := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.pendingAgentSafe brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  unfold isSafePhase isSafePending isSafeAgentCmd
                  rw [hpf.2.2.1, hpf.2.1, hpf.2.2.2.1]
                  exact hInv.core.pendingAgentSafe b hbIn
              prePushSafe := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.prePushSafe brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  have hp := hInv.core.prePushSafe b hbIn
                  unfold prePushPhaseInv at hp ⊢
                  rw [hpf.2.2.1, hpf.2.1, hpf.2.2.2.2.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.1]
                  exact hp
              recheckWF := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.recheckWF brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.1]
                  exact hInv.core.recheckWF b hbIn
              defectChangesInSeen := by
                intro d' hd'
                rcases List.mem_append.mp hd' with hEj | hBr
                · exact hInv.core.defectChangesInSeen d' (List.mem_append_left _ hEj)
                · obtain ⟨b', hb'In, hdIn⟩ := List.mem_flatMap.mp hBr
                  change b' ∈ upsertBranchRun sibRuns' brNext at hb'In
                  rw [hUpNew] at hb'In
                  obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'In
                  by_cases hxb : (b.branch.branch == br.branch.branch) = true
                  · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                    subst hEq; simp only [hxb, ↓reduceIte] at hdIn
                    obtain ⟨d, hdOld, _, hdSrc, hdAttr, _, _⟩ := hDefRel d' hdIn
                    rw [hdSrc, hdAttr]
                    exact hInv.core.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨brCur, hBrCurIn, hdOld⟩))
                  · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hdIn
                    rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.1] at hdIn
                    exact hInv.core.defectChangesInSeen d' (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbIn, hdIn⟩))
              sm1SeenNodup := hInv.core.sm1SeenNodup
              branchChangesNodup := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.branchChangesNodup brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact hInv.core.branchChangesNodup b hbIn
              settledSeqLe := by
                intro b' hb' k hk
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte] at hk; exact hInv.core.settledSeqLe brCur hBrCurIn k hk
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hk
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.2.1] at hk
                  exact hInv.core.settledSeqLe b hbIn k hk
              pendingMetaValid := by
                intro b' hb' p tgt hph
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte] at hph ⊢
                  exact hInv.core.pendingMetaValid brCur hBrCurIn p tgt hph
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hph ⊢
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.1] at hph
                  obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.core.pendingMetaValid b hbIn p tgt hph
                  refine ⟨pm1, by rw [hpf.2.2.2.2.2.2.2.2.1]; exact pm2, ?_, pm4, pm5⟩
                  generalize p.command = cmd at pm3 ⊢
                  cases cmd <;> simp only [validatePendingEffectCommand, hpf.2.1] at pm3 ⊢ <;> exact pm3
              custodyValid := by
                intro b' hb'
                change b' ∈ upsertBranchRun sibRuns' brNext at hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.custodyValid brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.2.2.2.2.1]
                  exact hInv.core.custodyValid b hbIn
              escapesOccInLedger := hInv.core.escapesOccInLedger }
      | none =>
        rw [hFindEx] at hstep
        dsimp only at hstep
        cases hAlloc : allocateFreshDefectId s acc.defects f.findingId (acc.totalObs + 1) with
        | error e => rw [hAlloc] at hstep; cases hstep
        | ok did =>
          rw [hAlloc] at hstep
          injection hstep with hAccEq; subst hAccEq
          obtain ⟨hDidNotCur, hDidNotEjS, hDidNotBrS⟩ := isDefectIdUsed_false_extract (allocateFreshDefectId_fresh hAlloc)
          have hOccInLed : occInLedger ledger f.attributedChanges :=
            fun cid hcid => hBrCurVal.2.1 cid ((list_contains_eq_true_iff _ _).mp (hAttrSwept cid hcid))
          let staged' := pruneStagedForSource acc.defects acc.staged f.source
          let newDef : ChangeDefect :=
            { defectId := did
              source := f.source
              attributedChanges := f.attributedChanges
              rootCauses := f.rootCauses
              contentKey := f.contentKey
              description := f.description
              repairIntroduced := f.repairIntroduced
              detectedAtHead := detectedAtHead
              instanceClosure := none
              systemicClosure := none }
          let sm1s1 := sm1ObserveOccurrence acc.sm1s f.source f.attributedChanges f.repairIntroduced thresh hThresh
          obtain ⟨hSm1Nd1, _, hSm1HasSrc, hSm1Pres1, hSm1SeenNd1, hSm1DefCov1, hSm1Cases1⟩ :=
            sm1ObserveOccurrence_spec (sm1s := acc.sm1s) (source := f.source) (occ := f.attributedChanges)
              (repairIntroduced := f.repairIntroduced) (threshold := thresh) (hThresh := hThresh)
              hInv.core.sm1SourcesNodup hInv.core.sm1SeenNodup
          let sm1s2 :=
            match findSM1? sm1s1 f.source with
            | some sm =>
              match sm.state with
              | .eliminatedUpstream forms cert _ =>
                if fAuthors.any (authorityConflictsWithAuthor cert true) then
                  upsertSM1 sm1s1 { sm with state := .eliminationFalsified forms f.attributedChanges }
                else
                  sm1s1
              | _ => sm1s1
            | none => sm1s1
          have hExp2 : sm1ExpStep s0.ledger sm1s1 sm1s2 := by
            dsimp only [sm1s2]
            cases hf1 : findSM1? sm1s1 f.source with
            | none => exact sm1ExpStep_refl _ _ hSm1Nd1
            | some sm =>
              dsimp only
              have hsmIn := List.mem_of_find?_eq_some hf1
              cases hst1 : sm.state with
              | eliminatedUpstream forms cert _ =>
                dsimp only; split
                · let smF := { sm with state := .eliminationFalsified forms f.attributedChanges }
                  refine ⟨nodup_map_source_upsertSM1_replace hsmIn hSm1Nd1 rfl, ?_, ?_⟩
                  · intro r0 hr0
                    by_cases hsr : r0.source = sm.source
                    · exact ⟨smF, self_mem_upsertSM1 _ _, hsr.symm⟩
                    · exact ⟨r0, upsertSM1_preserves_other hr0 hsr, rfl⟩
                  · intro r' hr'
                    rcases mem_upsertSM1_iff _ hr' with rfl | ⟨hOld, _⟩
                    · exact .inr ⟨sm, hsmIn, rfl, rfl, rfl, rfl, rfl, .inr ⟨forms, f.attributedChanges, rfl, hOccInLed⟩⟩
                    · exact .inl hOld
                · exact sm1ExpStep_refl _ _ hSm1Nd1
              | defectDetected => exact sm1ExpStep_refl _ _ hSm1Nd1
              | eliminationFalsified _ _ => exact sm1ExpStep_refl _ _ hSm1Nd1
              | deferredActive _ _ _ => exact sm1ExpStep_refl _ _ hSm1Nd1
              | deferredExpired _ _ => exact sm1ExpStep_refl _ _ hSm1Nd1
              | ownerAcceptedRisk _ _ => exact sm1ExpStep_refl _ _ hSm1Nd1
              | reopenedByOwner _ _ _ => exact sm1ExpStep_refl _ _ hSm1Nd1
          have hSm1Nd2 : (sm1s2.map (·.source)).Nodup := hExp2.1
          have hSm1PresAll : ∀ r ∈ acc.sm1s, ∃ r' ∈ sm1s2, r'.source = r.source ∧
              ∀ o ∈ r.seenOccurrences.toList, o ∈ r'.seenOccurrences.toList := by
            intro r hr
            obtain ⟨r1, hr1, hsr1, hsub1⟩ := hSm1Pres1 r hr
            obtain ⟨r2, hr2, hsr2⟩ := hExp2.2.1 r1 hr1
            rcases hExp2.2.2 r2 hr2 with hIn1 | ⟨r1', hr1', hsr1', hso1', _, _, _, _⟩
            · have heq := mem_eq_of_map_nodup hSm1Nd1 hIn1 hr1 hsr2; subst heq
              exact ⟨r2, hr2, hsr1, hsub1⟩
            · have heq := mem_eq_of_map_nodup hSm1Nd1 hr1' hr1 (hsr1'.symm.trans hsr2); subst heq
              exact ⟨r2, hr2, hsr2.trans hsr1, fun o ho => by rw [hso1']; exact hsub1 o ho⟩
          have hSm1AnyMono : ∀ src, acc.sm1s.any (fun r => r.source == src) = true →
              sm1s2.any (fun r => r.source == src) = true := by
            intro src h
            obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp h
            obtain ⟨r', hr', hsr', _⟩ := hSm1PresAll r hr
            exact List.any_eq_true.mpr ⟨r', hr', by simpa [hsr'] using hsr⟩
          have hSm1HasF : ∃ r' ∈ sm1s2, r'.source = f.source ∧ sm1CoversOccurrence r' f.attributedChanges = true := by
            obtain ⟨r1, hr1, hsr1, hcov1⟩ := hSm1HasSrc
            obtain ⟨r2, hr2, hsr2⟩ := hExp2.2.1 r1 hr1
            rcases hExp2.2.2 r2 hr2 with hIn1 | ⟨r1', hr1', hsr1', hso1', _, _, _, _⟩
            · have heq := mem_eq_of_map_nodup hSm1Nd1 hIn1 hr1 hsr2; subst heq
              exact ⟨r2, hr2, hsr1, hcov1⟩
            · have heq := mem_eq_of_map_nodup hSm1Nd1 hr1' hr1 (hsr1'.symm.trans hsr2); subst heq
              refine ⟨r2, hr2, hsr2.trans hsr1, ?_⟩
              unfold sm1CoversOccurrence at hcov1 ⊢; rw [hso1']; exact hcov1
          have hSm1NotDetPres : ∀ src, acc.sm1s.any (fun r => r.source == src) = true →
              (∀ sm0, acc.sm1s.find? (fun r => r.source == src) = some sm0 → sm0.state ≠ .defectDetected) →
              ∀ sm2, sm1s2.find? (fun r => r.source == src) = some sm2 → sm2.state ≠ .defectDetected := by
            intro src hAnyOld hOld sm2 hf2
            have hsm2In := List.mem_of_find?_eq_some hf2
            have hsm2Src : sm2.source = src :=
              beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == src) hf2)
            rcases hExp2.2.2 sm2 hsm2In with hIn1 | ⟨_, _, _, _, _, _, _, (⟨_, _, hst, _⟩ | ⟨_, _, hst, _⟩)⟩
            · rcases hSm1Cases1 sm2 hIn1 with hIn0 | ⟨hsrF, _, ⟨hfNone, _, _⟩ | ⟨r0, hr0, hsr0, _, _, hstRel, _, _⟩⟩
              · have hf0 : acc.sm1s.find? (fun r => r.source == src) = some sm2 := by
                  rw [← hsm2Src]; exact find?_eq_some_of_mem_nodup hInv.core.sm1SourcesNodup hIn0
                exact hOld sm2 hf0
              · obtain ⟨r0, hr0, hsr0⟩ := List.any_eq_true.mp hAnyOld
                have hbad := List.find?_eq_none.mp hfNone r0 hr0
                have hEqS : r0.source = f.source := (beq_iff_eq.mp hsr0).trans (hsm2Src.symm.trans hsrF)
                simp [hEqS] at hbad
              · rcases hstRel with hEqS | ⟨_, _, hEqS, _⟩ | ⟨_, hEqS⟩
                · have hf0 : acc.sm1s.find? (fun r => r.source == src) = some r0 := by
                    have hEqSrc : r0.source = src := hsr0.trans (hsrF.symm.trans hsm2Src)
                    rw [← hEqSrc]; exact find?_eq_some_of_mem_nodup hInv.core.sm1SourcesNodup hr0
                  rw [hEqS]; exact hOld r0 hf0
                · rw [hEqS]; intro hc; cases hc
                · rw [hEqS]; intro hc; cases hc
            · rw [hst]; intro hc; cases hc
            · rw [hst]; intro hc; cases hc
          have hMonoAll : sm1StepMono ledger.sm1 sm1s2 := by
            refine ⟨fun r hr pb trig hst r' hr' hsrc b' c' o' hdef => ?_,
                    fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
            · rcases hExp2.2.2 r' hr' with hIn1 | ⟨_, _, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
              · rcases hSm1Cases1 r' hIn1 with hIn0 | ⟨_, _, ⟨_, hdef0, _⟩ | ⟨_, _, _, _, _, _, _, hno⟩⟩
                · exact hInv.mono.1 r hr pb trig hst r' hIn0 hsrc b' c' o' hdef
                · rw [hdef0] at hdef; cases hdef
                · exact hno b' c' o' hdef
              · rw [he] at hdef; cases hdef
              · rw [he] at hdef; cases hdef
            · rcases hExp2.2.2 r' hr' with hIn1 | ⟨_, _, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
              · rcases hSm1Cases1 r' hIn1 with hIn0 | ⟨_, _, ⟨_, hdef0, _⟩ | ⟨_, _, _, _, _, _, _, hno⟩⟩
                · exact hInv.mono.2 r hr pf fals hst r' hIn0 hsrc b' c' o' hdef
                · rw [hdef0] at hdef; cases hdef
                · exact hno b' c' o' hdef
              · rw [he] at hdef; cases hdef
              · rw [he] at hdef; cases hdef
          let brNext : BranchRunState :=
            { br with
              defects := acc.defects ++ [newDef]
              stagedClosures := staged'
              passedWithOverride := hasActiveShippedException (acc.defects ++ [newDef]) || br.ciOverrideRationale.isSome }
          let sNew := stateOfIngestAcc s ledger br
            { defects := acc.defects ++ [newDef], sm1s := sm1s2, staged := staged', sibRuns := sibRuns',
              totalObs := acc.totalObs + 1, openIds := acc.openIds ++ [did] }
          have hUpNew : sNew.branchRuns =
              s0.branchRuns.map (fun b =>
                if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b) := by
            change upsertBranchRun sibRuns' brNext = _
            rw [hSibUpEq brNext rfl]
            obtain ⟨b0, hb0, hb0b, _⟩ := hInv.brInSib
            have hanyA : acc.sibRuns.any (fun x => x.branch.branch == br.branch.branch) = true :=
              List.any_eq_true.mpr ⟨b0, hb0, beq_iff_eq.mpr hb0b⟩
            change (upsertBranchRun acc.sibRuns brNext).map _ = (upsertBranchRun acc.sibRuns brCur).map _
            unfold upsertBranchRun
            simp only [show brNext.branch.branch = br.branch.branch from rfl,
              show brCur.branch.branch = br.branch.branch from rfl, hanyA, ↓reduceIte, List.map_map]
            apply List.map_congr_left; intro b _; dsimp only [Function.comp_def]
            by_cases h : (b.branch.branch == br.branch.branch) = true
            · simp [h, brNext, brCur]
            · simp [h]
          have hDefAuthorsSub : ∀ src (pred : ChangeDefect → Bool),
              (∀ d, d.systemicClosure = none → pred d = false) →
              ∀ a ∈ defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger src pred,
              a ∈ defectsAuthorsForSource (takeSnapshot s0) s0.ledger src pred := by
            intro src pred hNone a ha
            unfold defectsAuthorsForSource takeSnapshot at ha ⊢
            rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
            rcases ha with hEj | hBr
            · exact .inl hEj
            · right
              obtain ⟨b', hb'In, hdB⟩ := List.mem_flatMap.mp hBr
              rw [hUpNew] at hb'In
              obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'In
              by_cases hxb : (b.branch.branch == br.branch.branch) = true
              · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                subst hEq; simp only [hxb, ↓reduceIte] at hdB
                obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                rw [List.mem_filter] at hd'F
                rcases List.mem_append.mp hd'F.1 with hOld | hNew
                · exact List.mem_flatMap.mpr ⟨brCur, hBrCurIn,
                    List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hOld, hd'F.2⟩, haD⟩⟩
                · simp only [List.mem_singleton] at hNew; subst hNew
                  have h12 := (Bool.and_eq_true _ _).mp hd'F.2
                  rw [hNone newDef rfl] at h12; cases h12.2
              · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hdB
                have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.1] at hdB
                exact List.mem_flatMap.mpr ⟨b, hbIn, hdB⟩
          have hElimBound : ∀ src a,
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger src (sm1s2.find? (fun r => r.source == src)) →
              a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s0) s0.ledger src (acc.sm1s.find? (fun r => r.source == src)) ∨
              (src = f.source ∧ a ∈ fAuthors) := by
            intro src a ha
            unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
            rw [mem_eraseDups_iff, List.mem_append] at ha
            rcases ha with hActEj | hSeen
            · rw [mem_eraseDups_iff, List.mem_append] at hActEj
              rcases hActEj with hAct | hEj
              · obtain ⟨b', hb'F, hdB⟩ := List.mem_flatMap.mp hAct
                rw [List.mem_filter] at hb'F
                rw [hUpNew] at hb'F
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'F.1
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte] at hb'F hdB
                  obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                  rw [List.mem_filter] at hd'F
                  rcases List.mem_append.mp hd'F.1 with hOld | hNew
                  · left
                    unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
                    rw [mem_eraseDups_iff, List.mem_append]; left
                    rw [mem_eraseDups_iff, List.mem_append]; left
                    exact List.mem_flatMap.mpr ⟨brCur, List.mem_filter.mpr ⟨hBrCurIn, hb'F.2⟩,
                      List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hOld, hd'F.2⟩, haD⟩⟩
                  · simp only [List.mem_singleton] at hNew; subst hNew
                    right
                    exact ⟨(beq_iff_eq.mp hd'F.2).symm, haD⟩
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hb'F hdB
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.1] at hb'F
                  rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.1] at hdB
                  left
                  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
                  rw [mem_eraseDups_iff, List.mem_append]; left
                  rw [mem_eraseDups_iff, List.mem_append]; left
                  exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbIn, hb'F.2⟩, hdB⟩
              · left
                unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
                rw [mem_eraseDups_iff, List.mem_append]; left
                rw [mem_eraseDups_iff, List.mem_append]; right
                exact hEj
            · cases hf2 : sm1s2.find? (fun r => r.source == src) with
              | none => rw [hf2] at hSeen; cases hSeen
              | some r2 =>
                rw [hf2] at hSeen
                have hr2Mem := List.mem_of_find?_eq_some hf2
                have hr2Src : r2.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hf2)
                obtain ⟨occ, hocc2, haO⟩ := List.mem_flatMap.mp hSeen
                have hInSm1 : ∃ r1 ∈ sm1s1, r1.source = src ∧ occ ∈ r1.seenOccurrences.toList := by
                  rcases hExp2.2.2 r2 hr2Mem with hIn1 | ⟨r1, hr1, hsr1, hso1, _, _, _, _⟩
                  · exact ⟨r2, hIn1, hr2Src, hocc2⟩
                  · exact ⟨r1, hr1, hsr1.symm.trans hr2Src, by rw [← hso1]; exact hocc2⟩
                obtain ⟨r1, hr1, hsr1, hocc1⟩ := hInSm1
                rcases hSm1Cases1 r1 hr1 with hIn0 | ⟨hsrF, hoccB, _⟩
                · left
                  have hf0 : acc.sm1s.find? (fun r => r.source == src) = some r1 := by
                    rw [← hsr1]; exact find?_eq_some_of_mem_nodup hInv.core.sm1SourcesNodup hIn0
                  unfold eliminationAuthorsForSourceInSnapshot
                  rw [mem_eraseDups_iff, List.mem_append]; right; rw [hf0]
                  exact List.mem_flatMap.mpr ⟨occ, hocc1, haO⟩
                · rcases hoccB occ hocc1 with rfl | ⟨r0, hr0, hsr0, hocc0⟩
                  · right
                    refine ⟨hsr1.symm.trans hsrF, ?_⟩
                    unfold fAuthors activeAuthorsForOccurrence
                    rw [mem_lookupLedgerAuthors_iff] at haO ⊢
                    rcases haO with hL | ⟨_, h, _, _⟩
                    · exact .inl hL
                    · cases h
                  · left
                    have hf0 : acc.sm1s.find? (fun r => r.source == src) = some r0 := by
                      rw [← hsr1, hsrF, ← hsr0]; exact find?_eq_some_of_mem_nodup hInv.core.sm1SourcesNodup hr0
                    unfold eliminationAuthorsForSourceInSnapshot
                    rw [mem_eraseDups_iff, List.mem_append]; right; rw [hf0]
                    exact List.mem_flatMap.mpr ⟨occ, hocc0, haO⟩
          have hNewDefValid : defectValid sNew.ledger (brNext.changes ++ brNext.ejectedChanges) newDef :=
            ⟨hfRepoEq, by obtain ⟨r', hr', hsr', _⟩ := hSm1HasF; exact List.any_eq_true.mpr ⟨r', hr', beq_iff_eq.mpr hsr'⟩,
              hOccInLed, fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
          have hStagedSub : ∀ p ∈ staged', p ∈ acc.staged := fun p hp => (List.mem_filter.mp hp).1
          refine ⟨?_, hMonoAll, hSibMap', hBrInSib'⟩
          show CoreInv ownership sNew
          refine
            { repoEq := hInv.core.repoEq
              ownershipEq := hInv.core.ownershipEq
              branchNamesNodup := by
                rw [hUpNew, List.map_map]
                have hEq : (s0.branchRuns.map (fun x => (if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x).branch.branch)) =
                    s0.branchRuns.map (·.branch.branch) := by
                  apply List.map_congr_left; intro b _
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · simp [(beq_iff_eq.mp h).symm, brNext]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).1]
                exact hEq ▸ hInv.core.branchNamesNodup
              runIdsNodup := by
                rw [hUpNew, List.map_map]
                have hEq : (s0.branchRuns.map (fun x => (if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x).runId)) =
                    s0.branchRuns.map (·.runId) := by
                  apply List.map_congr_left; intro b hb
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.1]
                exact hEq ▸ hInv.core.runIdsNodup
              nonTerminalChangesNodup := by
                rw [hUpNew, List.filter_map, List.flatMap_map]
                have hEq : (s0.branchRuns.filter ((fun b => !b.phase.isTerminal) ∘ fun x => if x.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors x)) =
                    (s0.branchRuns.filter fun x => !x.phase.isTerminal) := by
                  apply list_filter_congr; intro b hb; dsimp only [Function.comp_def]
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.2.1]
                rw [hEq]
                have hFmEq : ((s0.branchRuns.filter fun x => !x.phase.isTerminal).flatMap fun b =>
                    (if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b).changes.map (·.changeId)) =
                    ((s0.branchRuns.filter fun x => !x.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId)) := by
                  apply list_flatMap_congr; intro b hb
                  have hbIn := (List.mem_filter.mp hb).1
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.2.2.2.1]
                exact hFmEq ▸ hInv.core.nonTerminalChangesNodup
              changeAuthorKeysNodup := hInv.core.changeAuthorKeysNodup
              sm1SourcesNodup := hSm1Nd2
              defectIdsNodup := by
                have hDidNotS0 : did ∉ (s0.ledger.ejectedDefects ++ s0.branchRuns.flatMap (·.defects)).map (·.defectId) := by
                  intro hm
                  rw [List.map_append, List.mem_append] at hm
                  rcases hm with hEj | hBr
                  · exact hDidNotEjS (by change did ∈ ledger.ejectedDefects.map (·.defectId) at hEj; rw [← hEjEq] at hEj; exact hEj)
                  · rw [List.map_flatMap, List.mem_flatMap] at hBr
                    obtain ⟨b, hbIn, hdIn⟩ := hBr
                    obtain ⟨b0, hb0, hb0b, _⟩ := hInv.brInSib
                    change b ∈ upsertBranchRun acc.sibRuns brCur at hbIn
                    rcases (mem_upsertBranchRun_replace_iff hb0 hSibNd (show brCur.branch.branch = b0.branch.branch from hb0b.symm) b).mp hbIn with rfl | ⟨hbSib, _⟩
                    · exact hDidNotCur hdIn
                    · have hMemTri : (b.branch.branch, b.runId, b.defects) ∈ s.branchRuns.map (fun x => (x.branch.branch, x.runId, x.defects)) := by
                        rw [← hInv.sibMap]; exact List.mem_map.mpr ⟨b, hbSib, rfl⟩
                      obtain ⟨bS, hbSIn, hEqTri⟩ := List.mem_map.mp hMemTri
                      injection hEqTri with _ h2; injection h2 with _ hDefEq
                      exact hDidNotBrS bS hbSIn (hDefEq ▸ hdIn)
                have hOldNd := hInv.core.defectIdsNodup
                rw [hUpNew]
                have hPerm : ∀ (xs : List BranchRunState),
                    (xs.map (fun b => if b.branch.branch == br.branch.branch then brNext else pruneSingleSib br.runId f.source fAuthors b)).flatMap (·.defects) =
                    xs.flatMap (fun b => if b.branch.branch == br.branch.branch then brNext.defects else b.defects) := by
                  intro xs
                  rw [List.flatMap_map]
                  apply list_flatMap_congr; intro b _
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · simp [h]
                  · simp [h, (pruneSingleSib_fields _ _ _ b).2.2.2.2.2.2.2.1]
                change ((s0.ledger.ejectedDefects ++ _).map (·.defectId)).Nodup
                rw [hPerm]
                have hSplit : ∀ (xs : List BranchRunState),
                    (xs.map (·.branch.branch)).Nodup →
                    ((s0.ledger.ejectedDefects ++ xs.flatMap (·.defects)).map (·.defectId)).Nodup →
                    did ∉ (s0.ledger.ejectedDefects ++ xs.flatMap (·.defects)).map (·.defectId) →
                    ((s0.ledger.ejectedDefects ++ xs.flatMap (fun b => if b.branch.branch == br.branch.branch then b.defects ++ [newDef] else b.defects)).map (·.defectId)).Nodup := by
                  intro xs
                  induction xs with
                  | nil => intro _ h _; exact h
                  | cons x rest ih =>
                    intro hndX hOldX hDidX
                    by_cases hx : (x.branch.branch == br.branch.branch) = true
                    · have hNotRest : ∀ y ∈ rest, (y.branch.branch == br.branch.branch) = false := by
                        intro y hy
                        cases h : (y.branch.branch == br.branch.branch)
                        · rfl
                        · exfalso
                          have hndCons := List.nodup_cons.mp hndX
                          exact hndCons.1 (List.mem_map.mpr ⟨y, hy, (beq_iff_eq.mp h).trans (beq_iff_eq.mp hx).symm⟩)
                      have hRestEq : rest.flatMap (fun b => if b.branch.branch == br.branch.branch then b.defects ++ [newDef] else b.defects) =
                          rest.flatMap (·.defects) := by
                        apply list_flatMap_congr; intro y hy; simp [hNotRest y hy]
                      simp only [List.flatMap_cons, hx, ↓reduceIte, hRestEq]
                      rw [List.map_append, List.map_append, List.map_append, List.map_singleton]
                      simp only [List.flatMap_cons, List.map_append] at hOldX hDidX
                      have hOldFlat : ((s0.ledger.ejectedDefects.map (·.defectId) ++ x.defects.map (·.defectId)) ++ (rest.flatMap (·.defects)).map (·.defectId)).Nodup := by
                        simpa [List.append_assoc] using hOldX
                      have hDisj : ∀ a ∈ (s0.ledger.ejectedDefects.map (·.defectId) ++ x.defects.map (·.defectId)),
                          a ∉ (rest.flatMap (·.defects)).map (·.defectId) :=
                        fun a ha hb => (List.nodup_append.mp hOldFlat).2.2 a ha a hb rfl
                      have hDidNotL : did ∉ s0.ledger.ejectedDefects.map (·.defectId) ++ x.defects.map (·.defectId) := fun hm =>
                        hDidX (by rw [List.mem_append, List.mem_append]; rcases List.mem_append.mp hm with h1 | h2; exact .inl h1; exact .inr (.inl h2))
                      have hDidNotR : did ∉ (rest.flatMap (·.defects)).map (·.defectId) := fun hm =>
                        hDidX (by rw [List.mem_append, List.mem_append]; exact .inr (.inr hm))
                      have hStep1 : ((s0.ledger.ejectedDefects.map (·.defectId) ++ (x.defects.map (·.defectId) ++ [did])) ++ (rest.flatMap (·.defects)).map (·.defectId)).Nodup := by
                        refine List.nodup_append.mpr ⟨?_, (List.nodup_append.mp hOldFlat).2.1, ?_⟩
                        · rw [← List.append_assoc]
                          refine List.nodup_append.mpr ⟨(List.nodup_append.mp hOldFlat).1, by simp, ?_⟩
                          intro a ha b hb hab; simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hDidNotL ha
                        · intro a ha b hb hab; subst hab
                          rw [← List.append_assoc, List.mem_append] at ha
                          rcases ha with hInL | hEqD
                          · exact hDisj a hInL hb
                          · simp only [List.mem_singleton] at hEqD; subst hEqD; exact hDidNotR hb
                      simpa [newDef, List.append_assoc] using hStep1
                    · simp only [List.flatMap_cons, hx, Bool.false_eq_true, ↓reduceIte]
                      have hndR := (List.nodup_cons.mp hndX).2
                      simp only [List.flatMap_cons] at hOldX hDidX
                      have hShift : ∀ (A B C : List DefectId), (A ++ (B ++ C)).Nodup ↔ ((A ++ B) ++ C).Nodup := by
                        intro A B C; rw [List.append_assoc]
                      have hI : ((s0.ledger.ejectedDefects ++ rest.flatMap (fun b => if b.branch.branch == br.branch.branch then b.defects ++ [newDef] else b.defects)).map (·.defectId)).Nodup := by
                        apply ih hndR
                        · rw [List.map_append] at hOldX ⊢
                          rw [List.map_append] at hOldX
                          have h1 := List.nodup_append.mp hOldX
                          have h2 := List.nodup_append.mp h1.2.1
                          refine List.nodup_append.mpr ⟨h1.1, h2.2.1, fun a ha b hb hab => h1.2.2 a ha b (List.mem_append_right _ hb) hab⟩
                        · intro hm
                          rw [List.map_append, List.mem_append] at hm
                          apply hDidX
                          rw [List.map_append, List.map_append, List.mem_append, List.mem_append]
                          rcases hm with h1 | h2
                          · exact .inl h1
                          · exact .inr (.inr h2)
                      rw [List.map_append] at hI
                      rw [List.map_append, List.map_append] at hOldX ⊢
                      have hOldP := List.nodup_append.mp hOldX
                      have hOldR := List.nodup_append.mp hOldP.2.1
                      have hIP := List.nodup_append.mp hI
                      have hMemNew : ∀ d0 ∈ (rest.flatMap (fun b => if b.branch.branch == br.branch.branch then b.defects ++ [newDef] else b.defects)).map (·.defectId),
                          d0 = did ∨ d0 ∈ (rest.flatMap (·.defects)).map (·.defectId) := by
                        intro d0 hd0
                        obtain ⟨df, hdf, rfl⟩ := List.mem_map.mp hd0
                        obtain ⟨b, hbR, hdfB⟩ := List.mem_flatMap.mp hdf
                        split at hdfB
                        · rcases List.mem_append.mp hdfB with hO | hN
                          · exact .inr (List.mem_map.mpr ⟨df, List.mem_flatMap.mpr ⟨b, hbR, hO⟩, rfl⟩)
                          · simp only [List.mem_singleton] at hN; subst hN; exact .inl rfl
                        · exact .inr (List.mem_map.mpr ⟨df, List.mem_flatMap.mpr ⟨b, hbR, hdfB⟩, rfl⟩)
                      refine List.nodup_append.mpr ⟨hOldP.1, List.nodup_append.mpr ⟨hOldR.1, hIP.2.1, ?_⟩, ?_⟩
                      · intro a ha b hb hab; subst hab
                        rcases hMemNew a hb with rfl | hInR
                        · exact hDidX (by rw [List.map_append, List.map_append]; exact List.mem_append_right _ (List.mem_append_left _ ha))
                        · exact hOldR.2.2 a ha a hInR rfl
                      · intro a ha b hb hab; subst hab
                        rcases List.mem_append.mp hb with hInX | hInRest
                        · exact hOldP.2.2 a ha a (List.mem_append_left _ hInX) rfl
                        · exact hIP.2.2 a ha a hInRest rfl
                have hEqDef : s0.branchRuns.flatMap (fun b => if b.branch.branch == br.branch.branch then brNext.defects else b.defects) =
                    s0.branchRuns.flatMap (fun b => if b.branch.branch == br.branch.branch then b.defects ++ [newDef] else b.defects) := by
                  apply list_flatMap_congr; intro b hb
                  by_cases h : (b.branch.branch == br.branch.branch) = true
                  · have heq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hb hBrCurIn (beq_iff_eq.mp h)
                    subst heq; simp [brNext, brCur]
                  · simp [h]
                rw [hEqDef]
                exact hSplit s0.branchRuns hInv.core.branchNamesNodup hOldNd hDidNotS0
              sm1Valid := by
                intro r hr
                have hCasesR : r ∈ acc.sm1s ∨
                    (r.source = f.source ∧
                      (∀ o ∈ r.seenOccurrences.toList, o = f.attributedChanges ∨ ∃ r0 ∈ acc.sm1s, r0.source = f.source ∧ o ∈ r0.seenOccurrences.toList) ∧
                      ((findSM1? acc.sm1s f.source = none ∧ r.state = .defectDetected ∧ r.watermark = none) ∨
                       (∃ r0 ∈ acc.sm1s, r0.source = f.source ∧ r.watermark = r0.watermark ∧
                         r.totalDistinctOccurrences ≥ r0.totalDistinctOccurrences ∧
                         (r.state = r0.state ∨
                          (∃ b trig, r.state = .deferredExpired b trig ∧
                            match trig with
                            | .recurrenceOnDistinctChange o0 => o0 = f.attributedChanges
                            | .repairIntroducedDefect o0 => o0 = f.attributedChanges
                            | .chronicChurnBreach _ _ => True) ∨
                          (∃ forms, r.state = .eliminationFalsified forms f.attributedChanges)) ∧
                         (∀ fm c l, r.state = .eliminatedUpstream fm c l → False) ∧
                         (∀ b c o, r.state = .deferredActive b c o → False)))) := by
                  have hIn1OrFals : r ∈ sm1s1 ∨ ∃ sm ∈ sm1s1, sm.source = f.source ∧
                      ∃ fm cert sha, sm.state = .eliminatedUpstream fm cert sha ∧
                        r = { sm with state := .eliminationFalsified fm f.attributedChanges } := by
                    change r ∈ sm1s2 at hr
                    dsimp only [sm1s2] at hr
                    cases hf1 : findSM1? sm1s1 f.source with
                    | none => rw [hf1] at hr; exact .inl hr
                    | some sm =>
                      rw [hf1] at hr; dsimp only at hr
                      have hsmIn := List.mem_of_find?_eq_some hf1
                      have hsmSrc : sm.source = f.source := beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == f.source) hf1)
                      cases hstSm : sm.state with
                      | eliminatedUpstream fm cert sha =>
                        rw [hstSm] at hr; dsimp only at hr
                        split at hr
                        · rcases mem_upsertSM1_iff _ hr with rfl | ⟨hIn1, _⟩
                          · exact .inr ⟨sm, hsmIn, hsmSrc, fm, cert, sha, hstSm, rfl⟩
                          · exact .inl hIn1
                        · exact .inl hr
                      | defectDetected => rw [hstSm] at hr; exact .inl hr
                      | eliminationFalsified _ _ => rw [hstSm] at hr; exact .inl hr
                      | deferredActive _ _ _ => rw [hstSm] at hr; exact .inl hr
                      | deferredExpired _ _ => rw [hstSm] at hr; exact .inl hr
                      | ownerAcceptedRisk _ _ => rw [hstSm] at hr; exact .inl hr
                      | reopenedByOwner _ _ _ => rw [hstSm] at hr; exact .inl hr
                  rcases hIn1OrFals with hIn1 | ⟨sm, hsmIn, hsmSrc, fm, cert, sha, hstSm, rfl⟩
                  · exact hSm1Cases1 r hIn1
                  · rcases hSm1Cases1 sm hsmIn with hIn0 | ⟨_, _, ⟨_, hd0, _⟩ | ⟨_, _, _, _, _, _, hnoE, _⟩⟩
                    · right
                      refine ⟨hsmSrc, fun o ho => .inr ⟨sm, hIn0, hsmSrc, ho⟩,
                        .inr ⟨sm, hIn0, hsmSrc, rfl, Nat.le_refl _, .inr (.inr ⟨fm, rfl⟩),
                          fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
                    · rw [hd0] at hstSm; cases hstSm
                    · exact absurd hstSm (hnoE fm cert sha)
                have hElimNoConfSelf : ∀ fm cert sha, r.state = .eliminatedUpstream fm cert sha →
                    r.source = f.source → ∀ a ∈ fAuthors, authorityConflictsWithAuthor cert true a = false := by
                  intro fm cert sha hstR hsrcR a ha
                  have hfind2 : sm1s2.find? (fun x => x.source == f.source) = some r := by
                    rw [← hsrcR]; exact find?_eq_some_of_mem_nodup hSm1Nd2 hr
                  dsimp only [sm1s2] at hfind2
                  cases hf1 : findSM1? sm1s1 f.source with
                  | none =>
                    obtain ⟨rx, hrx, hsrx, _⟩ := hSm1HasSrc
                    have hbad := List.find?_eq_none.mp hf1 rx hrx
                    simp [hsrx] at hbad
                  | some sm =>
                    rw [hf1] at hfind2; dsimp only at hfind2
                    cases hstSm : sm.state with
                    | eliminatedUpstream fm0 cert0 sha0 =>
                      rw [hstSm] at hfind2; dsimp only at hfind2
                      cases hAnyC : fAuthors.any (authorityConflictsWithAuthor cert0 true) with
                      | true =>
                        simp only [hAnyC, ↓reduceIte] at hfind2
                        have hsmIn := List.mem_of_find?_eq_some hf1
                        have hsmSrc : sm.source = f.source := beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == f.source) hf1)
                        have hFalsIn : { sm with state := .eliminationFalsified fm0 f.attributedChanges } ∈
                            upsertSM1 sm1s1 { sm with state := .eliminationFalsified fm0 f.attributedChanges } := self_mem_upsertSM1 _ _
                        have hNdF := nodup_map_source_upsertSM1_replace hsmIn hSm1Nd1 (r' := { sm with state := .eliminationFalsified fm0 f.attributedChanges }) rfl
                        have hFindF := find?_eq_some_of_mem_nodup hNdF hFalsIn
                        have hFindF' : (upsertSM1 sm1s1 { sm with state := .eliminationFalsified fm0 f.attributedChanges }).find? (fun x => x.source == f.source) =
                            some { sm with state := .eliminationFalsified fm0 f.attributedChanges } := by
                          rw [← hsmSrc]; exact hFindF
                        rw [hFindF'] at hfind2
                        injection hfind2 with hrEq; subst hrEq
                        cases hstR
                      | false =>
                        simp only [hAnyC, Bool.false_eq_true, ↓reduceIte] at hfind2
                        change findSM1? sm1s1 f.source = some r at hfind2
                        rw [hf1] at hfind2; injection hfind2 with hrEq; subst hrEq
                        rw [hstSm] at hstR; injection hstR with _ hcertEq _
                        subst hcertEq
                        exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hAnyC a ha)
                    | defectDetected =>
                      rw [hstSm] at hfind2; change findSM1? sm1s1 f.source = some r at hfind2
                      rw [hf1] at hfind2; injection hfind2 with hrEq; subst hrEq; rw [hstSm] at hstR; cases hstR
                    | eliminationFalsified _ _ =>
                      rw [hstSm] at hfind2; change findSM1? sm1s1 f.source = some r at hfind2
                      rw [hf1] at hfind2; injection hfind2 with hrEq; subst hrEq; rw [hstSm] at hstR; cases hstR
                    | deferredActive _ _ _ =>
                      rw [hstSm] at hfind2; change findSM1? sm1s1 f.source = some r at hfind2
                      rw [hf1] at hfind2; injection hfind2 with hrEq; subst hrEq; rw [hstSm] at hstR; cases hstR
                    | deferredExpired _ _ =>
                      rw [hstSm] at hfind2; change findSM1? sm1s1 f.source = some r at hfind2
                      rw [hf1] at hfind2; injection hfind2 with hrEq; subst hrEq; rw [hstSm] at hstR; cases hstR
                    | ownerAcceptedRisk _ _ =>
                      rw [hstSm] at hfind2; change findSM1? sm1s1 f.source = some r at hfind2
                      rw [hf1] at hfind2; injection hfind2 with hrEq; subst hrEq; rw [hstSm] at hstR; cases hstR
                    | reopenedByOwner _ _ _ =>
                      rw [hstSm] at hfind2; change findSM1? sm1s1 f.source = some r at hfind2
                      rw [hf1] at hfind2; injection hfind2 with hrEq; subst hrEq; rw [hstSm] at hstR; cases hstR
                rcases hCasesR with hIn0 | ⟨hsrF, hoccB, ⟨_, hDefSt, hWmNone⟩ | ⟨r0, hr0, hsr0, hwmEq, htotGe, hstRel, hnoE, hnoD⟩⟩
                · obtain ⟨r1, r2, r3, r4⟩ := hInv.core.sm1Valid r hIn0
                  have hf2 : some r = sm1s2.find? (fun x => x.source == r.source) :=
                    (find?_eq_some_of_mem_nodup hSm1Nd2 hr).symm
                  have hf0 : some r = acc.sm1s.find? (fun x => x.source == r.source) :=
                    (find?_eq_some_of_mem_nodup hInv.core.sm1SourcesNodup hIn0).symm
                  refine ⟨r1, r2, ?_, ?_⟩
                  · cases hst : r.state with
                    | defectDetected => trivial
                    | deferredExpired _ _ => rw [hst] at r3; exact r3
                    | eliminationFalsified _ _ => rw [hst] at r3; exact r3
                    | deferredActive b cert originOcc =>
                      rw [hst] at r3
                      refine ⟨r3.1, r3.2.1, r3.2.2.1, ?_⟩
                      change validateSnapshotAuthority sNew.ledger.ownership cert false
                        (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r)) false _ = .ok ()
                      rw [hf2]
                      apply vsa_of_sub (authors1 := eliminationAuthorsForSourceInSnapshot (takeSnapshot s0) s0.ledger r.source (some r)) r3.2.2.2
                      intro a ha
                      rcases hElimBound r.source a ha with hOld | ⟨hSrcF, hInF⟩
                      · rw [← hf0] at hOld; exact hOld
                      · have hrIn1 : r ∈ sm1s1 := by
                          rcases hExp2.2.2 r hr with h1 | ⟨_, _, _, _, _, _, _, (⟨_, _, hE, _⟩ | ⟨_, _, hE, _⟩)⟩
                          · exact h1
                          · rw [hE] at hst; cases hst
                          · rw [hE] at hst; cases hst
                        have hCovF := hSm1DefCov1 r hIn0 b cert originOcc hSrcF hst hrIn1
                        have hCovOrig : occurrenceCoveredBy originOcc f.attributedChanges = true := by
                          unfold sm1CoversOccurrence at hCovF
                          obtain ⟨seen, hSeenM, hC⟩ := (nel_any_iff _ _).mp hCovF
                          rw [r3.1] at hSeenM
                          rw [List.mem_singleton.mp hSeenM] at hC; exact hC
                        have hInEmpty : a ∈ lookupLedgerAuthors s0.ledger f.attributedChanges [] :=
                          lookupLedgerAuthors_extra_sub_empty hInv.core hBrCurIn a hInF
                        have hInOrig : a ∈ lookupLedgerAuthors s0.ledger originOcc [] := by
                          rw [mem_lookupLedgerAuthors_iff] at hInEmpty ⊢
                          rcases hInEmpty with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
                          · left
                            refine ⟨p, hpIn, ?_, haP⟩
                            unfold occurrenceCoveredBy at hCovOrig
                            exact (nel_all_iff _ _).mp hCovOrig p.1 ((nel_contains_iff_mem _ _).mp hpOcc)
                          · cases h
                        unfold eliminationAuthorsForSourceInSnapshot
                        rw [mem_eraseDups_iff, List.mem_append]; right
                        exact List.mem_flatMap.mpr ⟨originOcc, by rw [r3.1]; exact List.mem_cons_self, hInOrig⟩
                    | eliminatedUpstream fm cert sha =>
                      rw [hst] at r3
                      change validateSnapshotAuthority sNew.ledger.ownership cert false
                        (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r)) true _ = .ok ()
                      rw [hf2]
                      apply vsa_extend_compat (authors1 := eliminationAuthorsForSourceInSnapshot (takeSnapshot s0) s0.ledger r.source (some r)) r3
                      intro a ha
                      rcases hElimBound r.source a ha with hOld | ⟨hSrcF, hInF⟩
                      · rw [← hf0] at hOld; exact .inl hOld
                      · exact .inr (hElimNoConfSelf fm cert sha hst hSrcF a hInF)
                    | ownerAcceptedRisk acc0 rat0 =>
                      rw [hst] at r3
                      change validateSnapshotAuthority sNew.ledger.ownership acc0 true
                        (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r) ++
                          defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source _).eraseDups false _ = .ok ()
                      apply vsa_extend_compat r3
                      intro a ha
                      rw [mem_eraseDups_iff, List.mem_append] at ha
                      rcases ha with haE | haD
                      · rw [hf2] at haE
                        rcases hElimBound r.source a haE with hOld | ⟨hSrcF, hInF⟩
                        · rw [← hf0] at hOld
                          exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                        · have hFindF : findSM1? acc.sm1s f.source = some r := by
                            unfold findSM1?; rw [← hSrcF]; exact hf0.symm
                          exact .inr ((hCoordNoConf r hFindF).1 acc0 rat0 hst a hInF)
                      · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _
                          (hDefAuthorsSub r.source _ (fun d hn => by simp [hn]) a haD)))
                    | reopenedByOwner priorAcc reop rat0 =>
                      rw [hst] at r3
                      constructor
                      · change validateSnapshotAuthority sNew.ledger.ownership priorAcc true
                          (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r) ++
                            defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source _).eraseDups false _ = .ok ()
                        apply vsa_extend_compat r3.1
                        intro a ha
                        rw [mem_eraseDups_iff, List.mem_append] at ha
                        rcases ha with haE | haD
                        · rw [hf2] at haE
                          rcases hElimBound r.source a haE with hOld | ⟨hSrcF, hInF⟩
                          · rw [← hf0] at hOld
                            exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                          · have hFindF : findSM1? acc.sm1s f.source = some r := by
                              unfold findSM1?; rw [← hSrcF]; exact hf0.symm
                            exact .inr (((hCoordNoConf r hFindF).2.1 priorAcc reop rat0 hst).1 a hInF)
                        · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _
                            (hDefAuthorsSub r.source _ (fun d hn => by simp [hn]) a haD)))
                      · change validateSnapshotAuthority sNew.ledger.ownership reop true
                          (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r) ++
                            defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source _).eraseDups false _ = .ok ()
                        apply vsa_extend_compat r3.2
                        intro a ha
                        rw [mem_eraseDups_iff, List.mem_append] at ha
                        rcases ha with haE | haD
                        · rw [hf2] at haE
                          rcases hElimBound r.source a haE with hOld | ⟨hSrcF, hInF⟩
                          · rw [← hf0] at hOld
                            exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                          · have hFindF : findSM1? acc.sm1s f.source = some r := by
                              unfold findSM1?; rw [← hSrcF]; exact hf0.symm
                            exact .inr (((hCoordNoConf r hFindF).2.1 priorAcc reop rat0 hst).2 a hInF)
                        · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _
                            (hDefAuthorsSub r.source _ (fun d hn => by simp [hn]) a haD)))
                  · intro wm hwm
                    obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                    refine ⟨w1, w2, ?_⟩
                    change validateSnapshotAuthority sNew.ledger.ownership wm.acknowledgedBy true
                      (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r) ++
                        defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source _).eraseDups false _ = .ok ()
                    apply vsa_extend_compat w3
                    intro a ha
                    rw [mem_eraseDups_iff, List.mem_append] at ha
                    rcases ha with haE | haD
                    · rw [hf2] at haE
                      rcases hElimBound r.source a haE with hOld | ⟨hSrcF, hInF⟩
                      · rw [← hf0] at hOld
                        exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                      · have hFindF : findSM1? acc.sm1s f.source = some r := by
                          unfold findSM1?; rw [← hSrcF]; exact hf0.symm
                        exact .inr ((hCoordNoConf r hFindF).2.2 wm hwm a hInF)
                    · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _
                        (hDefAuthorsSub r.source _ (fun d hn => by simp [hn]) a haD)))
                · refine ⟨hsrF.symm ▸ hfRepoEq, fun o ho => ?_, ?_, fun wm hwm => by rw [hWmNone] at hwm; cases hwm⟩
                  · rcases hoccB o ho with rfl | ⟨r0, hr0, _, ho0⟩
                    · exact hOccInLed
                    · exact (hInv.core.sm1Valid r0 hr0).2.1 o ho0
                  · rw [hDefSt]; trivial
                · obtain ⟨_, _, r3, r4⟩ := hInv.core.sm1Valid r0 hr0
                  have hf2 : some r = sm1s2.find? (fun x => x.source == r.source) :=
                    (find?_eq_some_of_mem_nodup hSm1Nd2 hr).symm
                  have hf0 : some r0 = acc.sm1s.find? (fun x => x.source == r0.source) :=
                    (find?_eq_some_of_mem_nodup hInv.core.sm1SourcesNodup hr0).symm
                  have hFindF0 : findSM1? acc.sm1s f.source = some r0 := by
                    unfold findSM1?; rw [← hsr0]; exact hf0.symm
                  refine ⟨hsrF.symm ▸ hfRepoEq, fun o ho => ?_, ?_, ?_⟩
                  · rcases hoccB o ho with rfl | ⟨rx, hrx, _, hox⟩
                    · exact hOccInLed
                    · exact (hInv.core.sm1Valid rx hrx).2.1 o hox
                  · cases hst : r.state with
                    | defectDetected => trivial
                    | deferredExpired b trig =>
                      rcases hstRel with hEqS | ⟨_, trig0, hE, hT⟩ | ⟨_, hE⟩
                      · rw [← hEqS, hst] at r3; exact r3
                      · rw [hE] at hst; injection hst with _ htrigEq; subst htrigEq
                        cases trig0 with
                        | recurrenceOnDistinctChange o0 => dsimp only at hT; subst hT; exact hOccInLed
                        | repairIntroducedDefect o0 => dsimp only at hT; subst hT; exact hOccInLed
                        | chronicChurnBreach _ _ => trivial
                      · rw [hE] at hst; cases hst
                    | eliminatedUpstream fm c l => exact absurd hst (hnoE fm c l)
                    | deferredActive b c o => exact absurd hst (hnoD b c o)
                    | eliminationFalsified fm occF =>
                      rcases hstRel with hEqS | ⟨_, _, hE, _⟩ | ⟨_, hE⟩
                      · rw [← hEqS, hst] at r3; exact r3
                      · rw [hE] at hst; cases hst
                      · rw [hE] at hst; injection hst with _ hoccEq; subst hoccEq; exact hOccInLed
                    | ownerAcceptedRisk acc0 rat0 =>
                      rcases hstRel with hEqS | ⟨_, _, hE, _⟩ | ⟨_, hE⟩
                      · have hst0 : r0.state = .ownerAcceptedRisk acc0 rat0 := hEqS.symm.trans hst
                        rw [hst0] at r3
                        change validateSnapshotAuthority sNew.ledger.ownership acc0 true
                          (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r) ++
                            defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source _).eraseDups false _ = .ok ()
                        apply vsa_extend_compat r3
                        intro a ha
                        rw [mem_eraseDups_iff, List.mem_append] at ha
                        rcases ha with haE | haD
                        · rw [hf2] at haE
                          rcases hElimBound r.source a haE with hOld | ⟨_, hInF⟩
                          · rw [hsrF, ← hsr0, ← hf0] at hOld
                            exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                          · exact .inr ((hCoordNoConf r0 hFindF0).1 acc0 rat0 hst0 a hInF)
                        · rw [hsrF, ← hsr0] at haD
                          exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _
                            (hDefAuthorsSub r0.source _ (fun d hn => by rw [hn]) a haD)))
                      · rw [hE] at hst; cases hst
                      · rw [hE] at hst; cases hst
                    | reopenedByOwner priorAcc reop rat0 =>
                      rcases hstRel with hEqS | ⟨_, _, hE, _⟩ | ⟨_, hE⟩
                      · have hst0 : r0.state = .reopenedByOwner priorAcc reop rat0 := hEqS.symm.trans hst
                        rw [hst0] at r3
                        constructor
                        · change validateSnapshotAuthority sNew.ledger.ownership priorAcc true
                            (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r) ++
                              defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source _).eraseDups false _ = .ok ()
                          apply vsa_extend_compat r3.1
                          intro a ha
                          rw [mem_eraseDups_iff, List.mem_append] at ha
                          rcases ha with haE | haD
                          · rw [hf2] at haE
                            rcases hElimBound r.source a haE with hOld | ⟨_, hInF⟩
                            · rw [hsrF, ← hsr0, ← hf0] at hOld
                              exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                            · exact .inr (((hCoordNoConf r0 hFindF0).2.1 priorAcc reop rat0 hst0).1 a hInF)
                          · rw [hsrF, ← hsr0] at haD
                            exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _
                              (hDefAuthorsSub r0.source _ (fun d hn => by rw [hn]) a haD)))
                        · change validateSnapshotAuthority sNew.ledger.ownership reop true
                            (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r) ++
                              defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source _).eraseDups false _ = .ok ()
                          apply vsa_extend_compat r3.2
                          intro a ha
                          rw [mem_eraseDups_iff, List.mem_append] at ha
                          rcases ha with haE | haD
                          · rw [hf2] at haE
                            rcases hElimBound r.source a haE with hOld | ⟨_, hInF⟩
                            · rw [hsrF, ← hsr0, ← hf0] at hOld
                              exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                            · exact .inr (((hCoordNoConf r0 hFindF0).2.1 priorAcc reop rat0 hst0).2 a hInF)
                          · rw [hsrF, ← hsr0] at haD
                            exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _
                              (hDefAuthorsSub r0.source _ (fun d hn => by rw [hn]) a haD)))
                      · rw [hE] at hst; cases hst
                      · rw [hE] at hst; cases hst
                  · intro wm hwm
                    rw [hwmEq] at hwm
                    obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                    refine ⟨w1.trans (hsr0.trans hsrF.symm), Nat.le_trans w2 htotGe, ?_⟩
                    change validateSnapshotAuthority sNew.ledger.ownership wm.acknowledgedBy true
                      (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger r.source (some r) ++
                        defectsAuthorsForSource (takeSnapshot sNew) sNew.ledger r.source _).eraseDups false _ = .ok ()
                    apply vsa_extend_compat w3
                    intro a ha
                    rw [mem_eraseDups_iff, List.mem_append] at ha
                    rcases ha with haE | haD
                    · rw [hf2] at haE
                      rcases hElimBound r.source a haE with hOld | ⟨_, hInF⟩
                      · rw [hsrF, ← hsr0, ← hf0] at hOld
                        exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                      · exact .inr ((hCoordNoConf r0 hFindF0).2.2 wm hwm a hInF)
                    · rw [hsrF, ← hsr0] at haD
                      exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _
                        (hDefAuthorsSub r0.source _ (fun d hn => by rw [hn]) a haD)))
              ejectedDefectsValid := by
                intro d hd
                obtain ⟨v1, v2, v3, v4, v5⟩ := hInv.core.ejectedDefectsValid d hd
                refine ⟨v1, hSm1AnyMono d.source v2, v3, v4, fun sc hsc => ?_⟩
                obtain ⟨s1, s2, s3⟩ := v5 sc hsc
                exact ⟨s1, hSm1NotDetPres d.source v2 s2, s3⟩
              branchRunsValid := by
                intro b' hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]
                  obtain ⟨b1, b2, b3, b4, b5, b6, _, b8, _, _, _⟩ := hInv.core.branchRunsValid brCur hBrCurIn
                  refine ⟨b1, b2, b3, b4, ?_, b6, ?_, ?_, rfl, ?_, ?_⟩
                  · intro d' hd'
                    rcases List.mem_append.mp hd' with hOld | hNew
                    · obtain ⟨hs1, ⟨v1, v2, v3, v4, v5⟩⟩ := b5 d' hOld
                      refine ⟨hs1, v1, hSm1AnyMono d'.source v2, v3, v4, fun sc hsc => ?_⟩
                      obtain ⟨s1, s2, s3⟩ := v5 sc hsc
                      exact ⟨s1, hSm1NotDetPres d'.source v2 s2, s3⟩
                    · simp only [List.mem_singleton] at hNew; subst hNew
                      exact ⟨hAttrSwept, hNewDefValid⟩
                  · intro p tgt hph
                    obtain ⟨st, rem, h, hsw⟩ := hphase
                    change br.phase = _ at hph; rw [hsw] at hph; cases hph
                  · intro hne
                    have hneOld : acc.staged ≠ [] := fun h => hne (by
                      apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                      have := hStagedSub p hp; rw [h] at this; cases this)
                    obtain ⟨s1, s2, s3⟩ := b8 hneOld
                    refine ⟨s1, nodup_map_filter s2, fun p hp => ?_⟩
                    have hpOld := hStagedSub p hp
                    obtain ⟨d, hfd, hauth⟩ := s3 p hpOld
                    have hdIn := List.mem_of_find?_eq_some hfd
                    have hdId : d.defectId = p.defectId := beq_iff_eq.mp (List.find?_some (p := fun x : ChangeDefect => x.defectId == p.defectId) hfd)
                    have hdSrcNeq : d.source ≠ f.source := by
                      have hpf := (List.mem_filter.mp hp).2
                      rw [hfd] at hpf
                      intro heq; simp [heq] at hpf
                    have hAccNd : (acc.defects.map (·.defectId)).Nodup := by
                      have hAll := hInv.core.defectIdsNodup
                      rw [List.map_append] at hAll
                      have hBrAll := (List.nodup_append.mp hAll).2.1
                      rw [List.map_flatMap] at hBrAll
                      exact nodup_of_mem_flatMap (f := fun b => b.defects.map (·.defectId)) hBrAll hBrCurIn
                    have hNewNd : ((acc.defects ++ [newDef]).map (·.defectId)).Nodup := by
                      rw [List.map_append, List.map_singleton]
                      refine List.nodup_append.mpr ⟨hAccNd, by simp, fun x hx y hy hxy => ?_⟩
                      simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hDidNotCur hx
                    have hfd' : (acc.defects ++ [newDef]).find? (fun x => x.defectId == p.defectId) = some d := by
                      rw [← hdId]
                      exact find?_eq_some_of_mem_nodup (f := ChangeDefect.defectId) hNewNd (List.mem_append_left _ hdIn)
                    refine ⟨d, hfd', ?_⟩
                    apply vsa_of_sub hauth
                    exact stagedProposalAuthors_sub (s1 := s0) (s2 := sNew) (br1 := brCur) (br2 := brNext)
                      (fun a ha => by
                        rcases hElimBound d.source a ha with hOld | ⟨hEqS, _⟩
                        · exact hOld
                        · exact absurd hEqS hdSrcNeq)
                      (fun _ ha => ha)
                  · intro hreq
                    obtain ⟨st, rem, h, hsw⟩ := hphase
                    change requiresClosedDefectsForPhase br.phase = true at hreq
                    rw [hsw] at hreq; cases hreq
                  · obtain ⟨st, rem, h, hsw⟩ := hphase
                    unfold branchRunPhaseConsistency
                    change (∀ rs h0 rem0, br.phase = _ → _) ∧ (match br.phase with | _ => _)
                    rw [hsw]; exact ⟨fun _ _ _ h0 => (by cases h0), trivial⟩
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.core.branchRunsValid b hbIn
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  have hbInSib : b ∈ acc.sibRuns := by
                    obtain ⟨b0, hb0, hb0b, _⟩ := hInv.brInSib
                    change b ∈ upsertBranchRun acc.sibRuns brCur at hbIn
                    rcases (mem_upsertBranchRun_replace_iff hb0 hSibNd (show brCur.branch.branch = b0.branch.branch from hb0b.symm) b).mp hbIn with rfl | ⟨hbSib, _⟩
                    · exfalso; exact hxb (by simp [brCur])
                    · exact hbSib
                  have hbRunNeq : b.runId ≠ br.runId := hRunIdNeqOfBranchNeq b hbInSib (fun h => hxb (beq_iff_eq.mpr h))
                  refine ⟨by rw [hpf.2.2.2.2.1]; exact b1,
                          by rw [hpf.2.2.2.2.2.2.1]; exact b2,
                          by rw [hpf.2.2.2.1, hpf.1]; exact b3,
                          by rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact b4,
                          fun d hd => by
                            rw [hpf.2.2.2.2.2.2.2.1] at hd
                            obtain ⟨hs1, ⟨v1, v2, v3, v4, v5⟩⟩ := b5 d hd
                            rw [hpf.2.2.2.2.2.2.1, hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]
                            refine ⟨hs1, v1, hSm1AnyMono d.source v2, v3, v4, fun sc hsc => ?_⟩
                            obtain ⟨s1, s2, s3⟩ := v5 sc hsc
                            exact ⟨s1, hSm1NotDetPres d.source v2 s2, s3⟩,
                          by rw [hpf.2.2.2.2.2.2.2.2.1, hpf.2.1]; exact b6,
                          ?_, ?_,
                          by rw [hpf.2.2.2.2.2.2.2.2.2.1]; unfold hasBranchRunOverride; rw [hpf.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.2.2.1]; exact b9,
                          ?_,
                          by unfold branchRunPhaseConsistency hasBranchRunOverride at b11 ⊢
                             rw [hpf.2.2.1, hpf.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.2.2.1]
                             refine ⟨b11.1, ?_⟩
                             cases hbp : b.phase with
                             | awaitingEffect _ tgt =>
                               cases tgt with
                               | afterCleanup out => cases out <;> (rw [hbp] at b11; exact b11.2)
                               | _ => rw [hbp] at b11; exact b11.2
                             | parkedForOwner rs tgt =>
                               cases tgt with
                               | resumeWorktreePrepare sh =>
                                 rw [hbp] at b11
                                 apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                                 have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [b11.2] at this; cases this
                               | resumeCleanup out => cases out <;> (rw [hbp] at b11; exact b11.2)
                               | _ => rw [hbp] at b11; exact b11.2
                             | _ => rw [hbp] at b11; exact b11.2⟩
                  · intro p tgt hph
                    rw [hpf.2.2.1] at hph
                    obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                    refine ⟨p1, by rw [hpf.2.1]; exact p2, fun src forms ls cert ca hs rem ht => ?_⟩
                    apply vsa_extend_compat (p3 src forms ls cert ca hs rem ht)
                    intro a ha
                    rcases hElimBound src a ha with hOld | ⟨rfl, hInF⟩
                    · exact .inl hOld
                    · right
                      have hbNt : b.phase.isTerminal = false := by rw [hph]; rfl
                      exact hSibNoConf b hbInSib hbNt hbRunNeq p forms ls cert ca hs rem (ht ▸ hph) a hInF
                  · intro hne
                    have hneOld : b.stagedClosures ≠ [] := fun h => hne (by
                      apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                      have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [h] at this; cases this)
                    obtain ⟨s1, s2, s3⟩ := b8 hneOld
                    refine ⟨by rw [hpf.2.2.1]; exact s1, pruneSingleSib_staged_nodup _ _ _ b s2, fun p hp => ?_⟩
                    obtain ⟨d, hfd, hauth⟩ := s3 p (hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp)
                    refine ⟨d, by rw [hpf.2.2.2.2.2.2.2.1]; exact hfd, ?_⟩
                    apply vsa_extend_compat hauth
                    intro a ha
                    have hBase : ∀ a0,
                        a0 ∈ (if stagedProposalSourceWide p then
                          (eliminationAuthorsForSourceInSnapshot (takeSnapshot sNew) sNew.ledger d.source ++
                            lookupLedgerAuthors sNew.ledger d.attributedChanges
                              ((pruneSingleSib br.runId f.source fAuthors b).changes ++
                               (pruneSingleSib br.runId f.source fAuthors b).ejectedChanges)).eraseDups
                        else lookupLedgerAuthors sNew.ledger d.attributedChanges
                          ((pruneSingleSib br.runId f.source fAuthors b).changes ++
                           (pruneSingleSib br.runId f.source fAuthors b).ejectedChanges)) →
                        a0 ∈ (if stagedProposalSourceWide p then
                          (eliminationAuthorsForSourceInSnapshot (takeSnapshot s0) s0.ledger d.source ++
                            lookupLedgerAuthors s0.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)).eraseDups
                        else lookupLedgerAuthors s0.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)) ∨
                        authorityConflictsWithAuthor p.certifierRecord (stagedProposalForElim p) a0 = false := by
                      intro a0 ha0
                      rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1] at ha0
                      cases hsw : stagedProposalSourceWide p with
                      | false =>
                        simp only [hsw, Bool.false_eq_true, ↓reduceIte] at ha0 ⊢
                        exact .inl ha0
                      | true =>
                        simp only [hsw, ↓reduceIte] at ha0 ⊢
                        rw [mem_eraseDups_iff, List.mem_append] at ha0
                        rcases ha0 with haE | haL
                        · rcases hElimBound d.source a0 haE with hOld | ⟨hSrcF, hInF⟩
                          · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_left _ hOld))
                          · right
                            have hbNt : b.phase.isTerminal = false := by
                              cases hph : b.phase <;> simp [hph, allowStagedClosuresInPhase] at s1 <;> rfl
                            exact pruneSingleSib_sourceWide_noConflict br.runId f.source fAuthors b hbNt hbRunNeq p hp hsw d hfd hSrcF a0 hInF
                        · exact .inl ((mem_eraseDups_iff _ _).mpr (List.mem_append_right _ haL))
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
                  · intro hreq
                    rw [hpf.2.2.1] at hreq
                    obtain ⟨sn, ha⟩ := b10 hreq
                    refine ⟨?_, fun d hd => by
                      rw [hpf.2.2.2.2.2.2.2.1] at hd
                      exact ⟨(ha d hd).1, hSm1AnyMono d.source (ha d hd).2⟩⟩
                    apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                    have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp; rw [sn] at this; cases this
              escapesValid := hInv.core.escapesValid
              pendingAgentSafe := by
                intro b' hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.pendingAgentSafe brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  unfold isSafePhase isSafePending isSafeAgentCmd
                  rw [hpf.2.2.1, hpf.2.1, hpf.2.2.2.1]
                  exact hInv.core.pendingAgentSafe b hbIn
              prePushSafe := by
                intro b' hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.prePushSafe brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  have hp := hInv.core.prePushSafe b hbIn
                  unfold prePushPhaseInv at hp ⊢
                  rw [hpf.2.2.1, hpf.2.1, hpf.2.2.2.2.2.2.2.2.2.2.2.1, hpf.2.2.2.2.2.2.2.2.1]
                  exact hp
              recheckWF := by
                intro b' hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.recheckWF brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.1]
                  exact hInv.core.recheckWF b hbIn
              defectChangesInSeen := by
                intro d' hd'
                rcases List.mem_append.mp hd' with hEj | hBr
                · obtain ⟨r0, hr0, hsr0, hcov0⟩ := hInv.core.defectChangesInSeen d' (List.mem_append_left _ hEj)
                  obtain ⟨r', hr', hsr', hsub'⟩ := hSm1PresAll r0 hr0
                  exact ⟨r', hr', hsr'.trans hsr0, fun cid hcid => by
                    obtain ⟨occ, hocc, hhas⟩ := hcov0 cid hcid
                    exact ⟨occ, hsub' occ hocc, hhas⟩⟩
                · obtain ⟨b', hb'In, hdIn⟩ := List.mem_flatMap.mp hBr
                  rw [hUpNew] at hb'In
                  obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'In
                  by_cases hxb : (b.branch.branch == br.branch.branch) = true
                  · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                    subst hEq; simp only [hxb, ↓reduceIte] at hdIn
                    rcases List.mem_append.mp hdIn with hOld | hNew
                    · obtain ⟨r0, hr0, hsr0, hcov0⟩ := hInv.core.defectChangesInSeen d'
                        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨brCur, hBrCurIn, hOld⟩))
                      obtain ⟨r', hr', hsr', hsub'⟩ := hSm1PresAll r0 hr0
                      exact ⟨r', hr', hsr'.trans hsr0, fun cid hcid => by
                        obtain ⟨occ, hocc, hhas⟩ := hcov0 cid hcid
                        exact ⟨occ, hsub' occ hocc, hhas⟩⟩
                    · simp only [List.mem_singleton] at hNew; subst hNew
                      obtain ⟨r', hr', hsr', hcovF⟩ := hSm1HasF
                      exact ⟨r', hr', hsr', sm1CoversOccurrence_mem_changes hcovF⟩
                  · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hdIn
                    rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.1] at hdIn
                    obtain ⟨r0, hr0, hsr0, hcov0⟩ := hInv.core.defectChangesInSeen d'
                      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbIn, hdIn⟩))
                    obtain ⟨r', hr', hsr', hsub'⟩ := hSm1PresAll r0 hr0
                    exact ⟨r', hr', hsr'.trans hsr0, fun cid hcid => by
                      obtain ⟨occ, hocc, hhas⟩ := hcov0 cid hcid
                      exact ⟨occ, hsub' occ hocc, hhas⟩⟩
              sm1SeenNodup := by
                intro r' hr'
                rcases hExp2.2.2 r' hr' with hIn1 | ⟨r1, hr1, _, hso1, _, _, _, _⟩
                · exact hSm1SeenNd1 r' hIn1
                · rw [hso1]; exact hSm1SeenNd1 r1 hr1
              branchChangesNodup := by
                intro b' hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.branchChangesNodup brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.2.2.1, hpf.2.2.2.2.2.1]; exact hInv.core.branchChangesNodup b hbIn
              settledSeqLe := by
                intro b' hb' k hk
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte] at hk; exact hInv.core.settledSeqLe brCur hBrCurIn k hk
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hk
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.2.1] at hk
                  exact hInv.core.settledSeqLe b hbIn k hk
              pendingMetaValid := by
                intro b' hb' p tgt hph
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte] at hph ⊢
                  obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.core.pendingMetaValid brCur hBrCurIn p tgt hph
                  exact ⟨pm1, pm2, pm3, pm4, fun src forms ls cert ca hs rem ht =>
                    ⟨(pm5 src forms ls cert ca hs rem ht).1, hSm1AnyMono src (pm5 src forms ls cert ca hs rem ht).2⟩⟩
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hph ⊢
                  have hpf := pruneSingleSib_fields br.runId f.source fAuthors b
                  rw [hpf.2.2.1] at hph
                  obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.core.pendingMetaValid b hbIn p tgt hph
                  refine ⟨pm1, by rw [hpf.2.2.2.2.2.2.2.2.1]; exact pm2, ?_, pm4, fun src forms ls cert ca hs rem ht =>
                    ⟨(pm5 src forms ls cert ca hs rem ht).1, hSm1AnyMono src (pm5 src forms ls cert ca hs rem ht).2⟩⟩
                  generalize p.command = cmd at pm3 ⊢
                  cases cmd <;> simp only [validatePendingEffectCommand, hpf.2.1] at pm3 ⊢ <;> exact pm3
              custodyValid := by
                intro b' hb'
                rw [hUpNew] at hb'
                obtain ⟨b, hbIn, rfl⟩ := List.mem_map.mp hb'
                by_cases hxb : (b.branch.branch == br.branch.branch) = true
                · have hEq := mem_eq_of_map_nodup hInv.core.branchNamesNodup hbIn hBrCurIn (beq_iff_eq.mp hxb)
                  subst hEq; simp only [hxb, ↓reduceIte]; exact hInv.core.custodyValid brCur hBrCurIn
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  rw [(pruneSingleSib_fields br.runId f.source fAuthors b).2.2.2.2.2.2.2.2.2.2.2.1]
                  exact hInv.core.custodyValid b hbIn
              escapesOccInLedger := hInv.core.escapesOccInLedger }

theorem ingestConfirmedDefectsLoop_preserves
    {ownership : RepoOwnership} {s : KernelState} {ledger : RepoLedger} {br : BranchRunState}
    {detectedAtHead : CommitSha} {thresh : Nat} {hThresh : thresh >= 2}
    {acc acc' : IngestAcc} {findings : List ConfirmedDefectFinding}
    (hEjEq : s.ledger.ejectedDefects = ledger.ejectedDefects)
    (hphase : ∃ st rem h, br.phase = .sweeping st rem h)
    (hInv : IngestLoopInv ownership s ledger br acc)
    (hloop : ingestConfirmedDefectsLoop s ledger br detectedAtHead thresh hThresh acc findings = .ok acc') :
    IngestLoopInv ownership s ledger br acc' := by
  induction findings generalizing acc with
  | nil =>
    unfold ingestConfirmedDefectsLoop at hloop
    injection hloop with heq; subst heq; exact hInv
  | cons f rest ih =>
    unfold ingestConfirmedDefectsLoop at hloop
    cases h1 : ingestSingleConfirmedDefect s ledger br detectedAtHead thresh hThresh acc f with
    | error e => rw [h1] at hloop; cases hloop
    | ok acc1 =>
      rw [h1] at hloop
      exact ih (ingestSingleConfirmedDefect_preserves hEjEq hphase hInv h1) hloop

theorem ingestConfirmedDefects_preserves
    {ownership : RepoOwnership} {s : KernelState} {ledger : RepoLedger} {br : BranchRunState}
    {detectedAtHead : CommitSha} {findings : List ConfirmedDefectFinding}
    {sIng : KernelState} {br1 : BranchRunState} {openIds : List DefectId}
    (hEjEq : s.ledger.ejectedDefects = ledger.ejectedDefects)
    (hbr0 : ∃ b0 ∈ s.branchRuns, b0.branch.branch = br.branch.branch ∧ b0.runId = br.runId)
    (hphase : ∃ st rem h, br.phase = .sweeping st rem h)
    (hInv : CoreInv ownership { s with ledger := ledger, branchRuns := upsertBranchRun s.branchRuns br })
    (hing : ingestConfirmedDefects s ledger br detectedAtHead findings = .ok (sIng, br1, openIds)) :
    CoreInv ownership { sIng with branchRuns := upsertBranchRun sIng.branchRuns br1 } ∧
    sm1StepMono ledger.sm1 sIng.ledger.sm1 ∧
    sIng.seqNo = s.seqNo ∧
    sIng.lastTimestampMs = s.lastTimestampMs ∧
    br1.branch = br.branch ∧
    br1.runId = br.runId ∧
    br1.phase = br.phase ∧
    br1.policy = br.policy ∧
    br1.changes = br.changes ∧
    br1.ejectedChanges = br.ejectedChanges ∧
    br1.sweptChanges = br.sweptChanges ∧
    br1.custody = br.custody ∧
    br1.settledEffects = br.settledEffects ∧
    br1.verifiedUpstreamCommits = br.verifiedUpstreamCommits ∧
    br1.lastObservedChangedPaths = br.lastObservedChangedPaths ∧
    (∃ b0 ∈ sIng.branchRuns, b0.branch.branch = br.branch.branch ∧ b0.runId = br.runId) := by
  unfold ingestConfirmedDefects at hing
  dsimp only at hing
  let th := effectiveChurnThreshold br
  let initAcc : IngestAcc :=
    { defects := br.defects
      sm1s := ledger.sm1
      staged := br.stagedClosures
      sibRuns := s.branchRuns
      totalObs := ledger.totalConfirmedDefectsObserved
      openIds := [] }
  have hBrCurIn : br ∈ upsertBranchRun s.branchRuns br := self_mem_upsertBranchRun s.branchRuns br
  have hOvEq : br.passedWithOverride = (hasActiveShippedException br.defects || br.ciOverrideRationale.isSome) :=
    (hInv.branchRunsValid br hBrCurIn).2.2.2.2.2.2.2.2.1
  have hInitEq : stateOfIngestAcc s ledger br initAcc =
      { s with ledger := ledger, branchRuns := upsertBranchRun s.branchRuns br } := by
    unfold stateOfIngestAcc
    dsimp only [initAcc]
    have hBrEq : ({ br with
        defects := br.defects
        stagedClosures := br.stagedClosures
        passedWithOverride := hasActiveShippedException br.defects || br.ciOverrideRationale.isSome } : BranchRunState) = br := by
      cases br; simp only [← hOvEq]
    have hLedEq : ({ ledger with sm1 := ledger.sm1, totalConfirmedDefectsObserved := ledger.totalConfirmedDefectsObserved } : RepoLedger) = ledger := by
      cases ledger; rfl
    rw [hBrEq, hLedEq]
  have hInitInv : IngestLoopInv ownership s ledger br initAcc :=
    { core := hInitEq ▸ hInv
      mono := sm1StepMono_refl ledger.sm1 hInv.sm1SourcesNodup
      sibMap := rfl
      brInSib := hbr0 }
  cases hloop : ingestConfirmedDefectsLoop s ledger br detectedAtHead th.1 th.2 initAcc findings with
  | error e => rw [hloop] at hing; cases hing
  | ok res =>
    rw [hloop] at hing
    injection hing with hp
    injection hp with hS h2
    injection h2 with hB _
    subst hS; subst hB
    have hRes := ingestConfirmedDefectsLoop_preserves hEjEq hphase hInitInv hloop
    exact ⟨hRes.core, hRes.mono, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRes.brInSib⟩

end

end VandVCore.Proofs
