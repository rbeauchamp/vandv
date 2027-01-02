module

public import VandVCore.Proofs.CoreInvRecovery

namespace VandVCore.Proofs

@[expose] public section

open VandVCore

theorem vsa_union
    {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {reqOwner forElim : Bool} {a1 a2 a3 : List ActorId} {field : String}
    (h1 : validateSnapshotAuthority ownership rec reqOwner a1 forElim field = .ok ())
    (h2 : validateSnapshotAuthority ownership rec reqOwner a2 forElim field = .ok ())
    (hSub : ∀ a ∈ a3, a ∈ a1 ∨ a ∈ a2) :
    validateSnapshotAuthority ownership rec reqOwner a3 forElim field = .ok () := by
  by_cases hc : a3.contains rec.actor = true
  · rcases hSub rec.actor ((list_contains_eq_true_iff _ _).mp hc) with hIn1 | hIn2
    · unfold validateSnapshotAuthority at h1 ⊢
      have hc1 : a1.contains rec.actor = true := (list_contains_eq_true_iff _ _).mpr hIn1
      rw [hc1] at h1; rw [hc]; exact h1
    · unfold validateSnapshotAuthority at h2 ⊢
      have hc2 : a2.contains rec.actor = true := (list_contains_eq_true_iff _ _).mpr hIn2
      rw [hc2] at h2; rw [hc]; exact h2
  · have hcf : a3.contains rec.actor = false := Bool.eq_false_iff.mpr hc
    unfold validateSnapshotAuthority at h1 ⊢
    by_cases hRepo : rec.repo != ownership.repo
    · simp only [hRepo, ↓reduceIte] at h1; cases h1
    · simp only [hRepo, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases hP : rec.principal <;> cases hO : rec.origin <;> cases hW : rec.wasOwnerAuthority <;>
        simp only [hP, hO, hW] at h1 ⊢
      all_goals
        first
        | cases h1
        | exact h1
        | (rw [hcf]
           cases hReq : reqOwner with
           | false => simp only [Bool.false_eq_true, ↓reduceIte]
           | true => simp only [hReq, ↓reduceIte] at h1 ⊢; exact h1)
        | (rw [hcf]
           cases hOwn : ownership.hasOwner rec.actor with
           | false => simp only [hOwn, Bool.not_false, ↓reduceIte] at h1 ⊢; exact h1
           | true =>
             simp only [hOwn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
             first
             | simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
             | (cases hHum : ownership.humanOnlyGovernance with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]
                | true => simp only [hHum, ↓reduceIte] at h1 ⊢; exact h1))

theorem vsa_ctx_irrel
    {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {reqOwner forElim : Bool} {authors : List ActorId} {c1 c2 : String}
    (h : validateSnapshotAuthority ownership rec reqOwner authors forElim c1 = .ok ()) :
    validateSnapshotAuthority ownership rec reqOwner authors forElim c2 = .ok () := by
  unfold validateSnapshotAuthority at h ⊢
  by_cases hRepo : rec.repo != ownership.repo
  · simp only [hRepo, ↓reduceIte] at h; cases h
  · simp only [hRepo, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hP : rec.principal <;> cases hO : rec.origin <;> cases hW : rec.wasOwnerAuthority <;>
      simp only [hP, hO, hW] at h ⊢
    all_goals
      first
      | cases h
      | (cases hReq : reqOwner with
         | true => simp only [hReq, ↓reduceIte] at h; cases h
         | false =>
           simp only [hReq, Bool.false_eq_true, ↓reduceIte] at h ⊢
           cases hIn : authors.contains rec.actor with
           | true => simp only [hIn, ↓reduceIte] at h; cases h
           | false => simp only [Bool.false_eq_true, ↓reduceIte])
      | (cases hOwn : ownership.hasOwner rec.actor with
         | false => simp only [hOwn, Bool.not_false, ↓reduceIte] at h; cases h
         | true =>
           simp only [hOwn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
           first
           | (cases hFE : (forElim && authors.contains rec.actor) with
              | true => simp only [hFE, ↓reduceIte] at h; cases h
              | false => simp only [Bool.false_eq_true, ↓reduceIte])
           | (cases hHum : ownership.humanOnlyGovernance with
              | true => simp only [hHum, ↓reduceIte] at h; cases h
              | false =>
                simp only [hHum, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hIn : authors.contains rec.actor with
                | true => simp only [hIn, ↓reduceIte] at h; cases h
                | false => simp only [Bool.false_eq_true, ↓reduceIte]))

theorem checkCertifierAgainstActors_singleton_of_vpar
    {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {reqOwner forElim : Bool} {authors : List ActorId} {a : ActorId}
    (hV : validatePersistedAuthorityRecord ownership rec reqOwner authors forElim = .ok ())
    (ha : a ∈ authors) :
    checkCertifierAgainstActors [a] rec forElim = .ok () := by
  unfold checkCertifierAgainstActors allExcept
  have hConf : authorityConflictsWithAuthor rec forElim a = false := by
    unfold authorityConflictsWithAuthor
    cases heq : (rec.actor == a) with
    | false => rfl
    | true =>
      have haEq : rec.actor = a := beq_iff_eq.mp heq
      have hIn : authors.contains rec.actor = true := (list_contains_eq_true_iff _ _).mpr (haEq ▸ ha)
      unfold validatePersistedAuthorityRecord at hV
      by_cases hRepo : rec.repo != ownership.repo
      · simp only [hRepo, ↓reduceIte] at hV; cases hV
      · simp only [hRepo, Bool.false_eq_true, ↓reduceIte] at hV
        cases hP : rec.principal <;> cases hO : rec.origin <;> cases hW : rec.wasOwnerAuthority <;>
          simp only [hP, hO, hW] at hV ⊢
        all_goals
          first
          | cases hV
          | (cases hReq : reqOwner <;> simp only [hReq, hIn, Bool.false_eq_true, ↓reduceIte] at hV <;> cases hV)
          | (cases hOwn : ownership.hasOwner rec.actor with
            | false => simp only [hOwn, Bool.not_false, ↓reduceIte] at hV; cases hV
            | true =>
              simp only [hOwn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hV
              first
              | (cases hFE : forElim <;>
                  simp only [hFE, hIn, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hV ⊢ <;> cases hV)
              | (cases hHum : ownership.humanOnlyGovernance <;>
                  simp only [hHum, hIn, Bool.false_eq_true, ↓reduceIte] at hV <;> cases hV))
  simp only [hConf, Bool.false_eq_true, ↓reduceIte]; rfl

theorem defectValid_of_sm1_any
    {led led' : RepoLedger} {extra : List ChangeRecord} {d : ChangeDefect}
    (hRepo : led'.repo = led.repo) (hOwn : led'.ownership = led.ownership)
    (hCA : led'.changeAuthors = led.changeAuthors)
    (hSm1 : led.sm1.any (fun r => r.source == d.source) = true →
      led'.sm1.any (fun r => r.source == d.source) = true)
    (hSm1St : ∀ sm2, led'.sm1.find? (fun r => r.source == d.source) = some sm2 →
      sm2.state ≠ .defectDetected ∨
      ∃ sm1, led.sm1.find? (fun r => r.source == d.source) = some sm1 ∧ sm1.state = sm2.state)
    (hVal : defectValid led extra d) :
    defectValid led' extra d := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := hVal
  refine ⟨by rw [hRepo]; exact d1, hSm1 d2, ?_, ?_, ?_⟩
  · intro cid hcid; rw [hCA]; exact d3 cid hcid
  · intro r app rat attr hic
    obtain ⟨a1, a2, a3, a4⟩ := d4 r app rat attr hic
    refine ⟨by rw [hRepo]; exact a1, a2, fun cid hcid => by rw [hCA]; exact a3 cid hcid, ?_⟩
    rw [hOwn]; unfold lookupLedgerAuthors at a4 ⊢; rw [hCA]; exact a4
  · intro sc hsc
    obtain ⟨s1, s2, s3⟩ := d5 sc hsc
    refine ⟨s1, ?_, ?_⟩
    · intro sm2 hfind2
      rcases hSm1St sm2 hfind2 with hNe | ⟨sm1, hfind1, hst⟩
      · exact hNe
      · rw [← hst]; exact s2 sm1 hfind1
    · cases sc with
      | eliminatedUpstream _ _ _ _ | deferredWithinBounds _ _ _ | ownerAcceptedRisk _ _ _ =>
        rw [hOwn]; unfold lookupLedgerAuthors at s3 ⊢; rw [hCA]; exact s3

theorem sm1StepMono_of_map_same_core
    {sm1s : List SM1Record} {f : SM1Record → SM1Record}
    (hNd : (sm1s.map (·.source)).Nodup)
    (hSrc : ∀ r ∈ sm1s, (f r).source = r.source)
    (hSt : ∀ r ∈ sm1s, (f r).state = r.state) :
    sm1StepMono sm1s (sm1s.map f) := by
  refine ⟨?_, ?_⟩
  · intro r hr p b hst r' hr' hsr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
    have hEq := mem_eq_of_map_nodup hNd hr0 hr ((hSrc r0 hr0).symm.trans hsr)
    subst hEq
    intro b0 c0 o0 hbad
    rw [hSt r0 hr0, hst] at hbad; cases hbad
  · intro r hr pf fl hst r' hr' hsr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
    have hEq := mem_eq_of_map_nodup hNd hr0 hr ((hSrc r0 hr0).symm.trans hsr)
    subst hEq
    intro b0 c0 o0 hbad
    rw [hSt r0 hr0, hst] at hbad; cases hbad

theorem findSM1?_map_same_src
    {sm1s : List SM1Record} {f : SM1Record → SM1Record} {src : DefectSource}
    (hSrc : ∀ r ∈ sm1s, (f r).source = r.source) :
    findSM1? (sm1s.map f) src = (findSM1? sm1s src).map f := by
  unfold findSM1?
  induction sm1s with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.map_cons, List.find?_cons, hSrc r List.mem_cons_self]
    cases (r.source == src) with
    | true => rfl
    | false => exact ih (fun x hx => hSrc x (List.mem_cons_of_mem _ hx))

theorem elimAuthors_sm1_map_same_seen
    {s : KernelState} {f : SM1Record → SM1Record} {src : DefectSource}
    (hSrc : ∀ r ∈ s.ledger.sm1, (f r).source = r.source)
    (hSeen : ∀ r ∈ s.ledger.sm1, (f r).seenOccurrences = r.seenOccurrences) :
    let led' := { s.ledger with sm1 := s.ledger.sm1.map f }
    eliminationAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := led' }) led' src =
    eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
  intro led'
  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
  dsimp only [led']
  have hFindMap : (s.ledger.sm1.map f).find? (fun r => r.source == src) =
      (s.ledger.sm1.find? (fun r => r.source == src)).map f :=
    findSM1?_map_same_src hSrc
  rw [hFindMap]
  cases hf : s.ledger.sm1.find? (fun r => r.source == src) with
  | none => simp only [Option.map_none, lookupLedgerAuthors]
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    simp only [Option.map_some, hSeen r hr, lookupLedgerAuthors]

theorem advanceChronicWatermarks_preserves
    {ownership : RepoOwnership} {s : KernelState} {br : BranchRunState}
    {reasons : NonEmptyList ParkingReason} {ownerRec : PersistedAuthorityRecord}
    {churnAck : Option NonVacuousRationale} {missingMsg : String} {sm1' : List SM1Record}
    (hInv : CoreInv ownership s)
    (hAdv : advanceChronicWatermarks s br reasons ownerRec churnAck missingMsg = .ok sm1') :
    let led' : RepoLedger := { s.ledger with sm1 := sm1' }
    CoreInv ownership { s with ledger := led' } ∧
    sm1StepMono s.ledger.sm1 sm1' ∧
    (∀ r ∈ s.ledger.sm1, ∃ r' ∈ sm1', r'.source = r.source ∧ r'.state = r.state) ∧
    (∀ (cids : List ChangeId) (fixer : ActorId),
      validateActorsCompatibleWithExistingCertifiers s cids [fixer] none = .ok () →
      checkCertifierAgainstActors [fixer] ownerRec false = .ok () →
      validateActorsCompatibleWithExistingCertifiers { s with ledger := led' } cids [fixer] none = .ok ()) := by
  unfold advanceChronicWatermarks at hAdv
  cases churnAck with
  | none =>
    dsimp only at hAdv
    split at hAdv
    · cases hAdv
    · injection hAdv with hEq; subst hEq
      exact ⟨hInv, sm1StepMono_refl _ hInv.sm1SourcesNodup, fun r hr => ⟨r, hr, rfl, rfl⟩, fun _ _ h _ => h⟩
  | some why =>
    dsimp only at hAdv
    let chronicSources :=
      (reasons.toList.filterMap fun | .chronicChurn src => some src | _ => none) ++
      (br.defects.map (·.source))
    change (match validateChurnWatermarkCrossBranch s.branchRuns s.ledger chronicSources ownerRec with
      | .error err => Except.error err
      | .ok () => Except.ok _) = _ at hAdv
    cases hVal : validateChurnWatermarkCrossBranch s.branchRuns s.ledger chronicSources ownerRec with
    | error _ => rw [hVal] at hAdv; cases hAdv
    | ok uVal =>
      cases uVal; rw [hVal] at hAdv; injection hAdv with hEq; subst hEq
      let upd : SM1Record → SM1Record := fun r =>
        if r.isChronicChurnActive && chronicSources.contains r.source then
          let wm : ChurnWatermark :=
            { source := r.source, acknowledgedCount := r.totalDistinctOccurrences,
              acknowledgedBy := ownerRec, rationale := why }
          { r with watermark := some wm }
        else r
      have hUpdCore : ∀ r : SM1Record, (upd r).source = r.source ∧ (upd r).state = r.state ∧
          (upd r).seenOccurrences = r.seenOccurrences ∧ (upd r).repairIntroducedCount = r.repairIntroducedCount := by
        intro r; dsimp only [upd]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      let led' : RepoLedger := { s.ledger with sm1 := s.ledger.sm1.map upd }
      let s' : KernelState := { s with ledger := led' }
      have hMapSrc : (s.ledger.sm1.map upd).map (·.source) = s.ledger.sm1.map (·.source) := by
        rw [List.map_map]
        apply List.map_congr_left; intro r _; exact (hUpdCore r).1
      have hElimEq : ∀ src, eliminationAuthorsForSourceInSnapshot (takeSnapshot s') s'.ledger src =
          eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src :=
        fun src => elimAuthors_sm1_map_same_seen (fun r _ => (hUpdCore r).1) (fun r _ => (hUpdCore r).2.2.1)
      have hSm1AnyLift : ∀ src, s.ledger.sm1.any (fun r => r.source == src) = true →
          led'.sm1.any (fun r => r.source == src) = true := by
        intro src h
        obtain ⟨r, hr, hrs⟩ := List.any_eq_true.mp h
        exact List.any_eq_true.mpr ⟨upd r, List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [(hUpdCore r).1]; exact hrs⟩
      have hSm1FindLift : ∀ src sm2, led'.sm1.find? (fun r => r.source == src) = some sm2 →
          sm2.state ≠ .defectDetected ∨
          ∃ sm1, s.ledger.sm1.find? (fun r => r.source == src) = some sm1 ∧ sm1.state = sm2.state := by
        intro src sm2 hf2
        have hFM := findSM1?_map_same_src (sm1s := s.ledger.sm1) (f := upd) (src := src) (fun r _ => (hUpdCore r).1)
        unfold findSM1? at hFM
        dsimp only [led'] at hf2; rw [hFM] at hf2
        cases hf1 : s.ledger.sm1.find? (fun r => r.source == src) with
        | none => rw [hf1] at hf2; cases hf2
        | some r1 =>
          rw [hf1] at hf2; injection hf2 with hEq; subst hEq
          exact .inr ⟨r1, rfl, (hUpdCore r1).2.1.symm⟩
      have hCore' : CoreInv ownership s' :=
        { repoEq := hInv.repoEq, ownershipEq := hInv.ownershipEq,
          branchNamesNodup := hInv.branchNamesNodup, runIdsNodup := hInv.runIdsNodup,
          nonTerminalChangesNodup := hInv.nonTerminalChangesNodup,
          changeAuthorKeysNodup := hInv.changeAuthorKeysNodup,
          sm1SourcesNodup := by dsimp only [s', led']; rw [hMapSrc]; exact hInv.sm1SourcesNodup,
          defectIdsNodup := hInv.defectIdsNodup,
          sm1Valid := by
            intro r' hr'
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
            have hCoreR := hUpdCore r
            have hElimR : eliminationAuthorsForSourceInSnapshot (takeSnapshot s') s'.ledger r.source (some (upd r)) =
                eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) := by
              unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
              dsimp only [s', led']; simp only [hCoreR.2.2.1, lookupLedgerAuthors]
            refine ⟨by rw [hCoreR.1]; exact r1, by rw [hCoreR.2.2.1]; exact r2, ?_, ?_⟩
            · rw [hCoreR.2.1, hCoreR.1]
              cases hst : r.state with
              | defectDetected | deferredExpired _ _ | eliminationFalsified _ _ =>
                rw [hst] at r3; exact r3
              | deferredActive _ _ _ =>
                rw [hst] at r3
                refine ⟨by rw [hCoreR.2.2.1]; exact r3.1, by rw [hCoreR.2.2.2]; exact r3.2.1,
                  ?_, by rw [hElimR]; exact r3.2.2.2⟩
                dsimp only [upd]
                by_cases hcond : (r.isChronicChurnActive && chronicSources.contains r.source) = true
                · rw [r3.2.2.1, Bool.false_and] at hcond; cases hcond
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact r3.2.2.1
              | eliminatedUpstream _ _ _ =>
                rw [hst] at r3; rw [hElimR]; exact r3
              | ownerAcceptedRisk _ _ => rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR]; exact r3
              | reopenedByOwner _ _ _ => rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR]; exact r3
            · intro wm hwm
              dsimp only [upd] at hwm
              by_cases hcond : (r.isChronicChurnActive && chronicSources.contains r.source) = true
              · simp only [hcond, ↓reduceIte] at hwm
                injection hwm with hwmEq; subst hwmEq
                refine ⟨by rw [hCoreR.1], ?_, ?_⟩
                · unfold SM1Record.totalDistinctOccurrences
                  rw [hCoreR.2.2.1, hCoreR.2.2.2]; exact Nat.le_refl _
                · unfold validateChurnWatermarkCrossBranch at hVal
                  have hVsa := vsa_of_vpar (ctx := "sm1.watermark.acknowledgedBy") hVal
                  rw [hCoreR.1, hElimR]
                  refine vsa_sub (fun a ha => ?_) hVsa
                  rw [mem_eraseDups_iff, List.mem_append] at ha
                  rw [mem_eraseDups_iff]
                  refine List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, hcond⟩, List.mem_append.mpr ?_⟩
                  rcases ha with hE | hD
                  · left
                    unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at hE
                    unfold sourceWideAuthorsInRuns
                    rw [mem_eraseDups_iff, List.mem_append] at hE
                    rw [mem_eraseDups_iff, List.mem_append, List.mem_append]
                    rcases hE with hAE | hS
                    · rw [mem_eraseDups_iff, List.mem_append] at hAE
                      exact .inl hAE
                    · exact .inr hS
                  · exact .inr hD
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hwm
                obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                refine ⟨by rw [hCoreR.1]; exact w1, ?_, by rw [hCoreR.1, hElimR]; exact w3⟩
                unfold SM1Record.totalDistinctOccurrences at w2 ⊢
                rw [hCoreR.2.2.1, hCoreR.2.2.2]; exact w2,
          ejectedDefectsValid := fun d hd =>
            defectValid_of_sm1_any (led := s.ledger) rfl rfl rfl (hSm1AnyLift d.source) (hSm1FindLift d.source) (hInv.ejectedDefectsValid d hd),
          branchRunsValid := by
            intro b hb
            obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hb
            refine ⟨b1, b2, b3, b4,
              (fun d hd => ⟨(b5 d hd).1, defectValid_of_sm1_any (led := s.ledger) rfl rfl rfl (hSm1AnyLift d.source) (hSm1FindLift d.source) (b5 d hd).2⟩),
              b6, ?_, ?_, b9, ?_, b11⟩
            · intro p tgt hph
              obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
              exact ⟨p1, p2, fun src forms ls cert ca hs rem ht => by rw [hElimEq src]; exact p3 src forms ls cert ca hs rem ht⟩
            · intro hne
              obtain ⟨s1, s2, s3⟩ := b8 hne
              refine ⟨s1, s2, fun p hp => ?_⟩
              obtain ⟨d, hfd, hauth⟩ := s3 p hp
              refine ⟨d, hfd, vsa_sub (stagedProposalAuthors_sub (s1 := s) (s2 := s')
                (fun _ h => by rw [hElimEq d.source] at h; exact h) (fun _ h => h)) hauth⟩
            · intro hreq
              obtain ⟨hstNil, hallD⟩ := b10 hreq
              refine ⟨hstNil, fun d hd => ⟨(hallD d hd).1, ?_⟩⟩
              obtain ⟨r, hr, hrs⟩ := List.any_eq_true.mp (hallD d hd).2
              exact List.any_eq_true.mpr ⟨upd r, List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [(hUpdCore r).1]; exact hrs⟩,
          escapesValid := hInv.escapesValid,
          pendingAgentSafe := hInv.pendingAgentSafe, prePushSafe := hInv.prePushSafe,
          recheckWF := hInv.recheckWF,
          defectChangesInSeen := by
            intro d hd
            obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d hd
            exact ⟨upd r, List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [(hUpdCore r).1]; exact hsr,
              by rw [(hUpdCore r).2.2.1]; exact hcov⟩,
          sm1SeenNodup := by
            intro r' hr'
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            rw [(hUpdCore r).2.2.1]; exact hInv.sm1SeenNodup r hr,
          branchChangesNodup := hInv.branchChangesNodup,
          settledSeqLe := hInv.settledSeqLe,
          pendingMetaValid := by
            intro b hb p tgt hph
            obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid b hb p tgt hph
            refine ⟨pm1, pm2, ?_, pm4, fun src forms ls cert ca hs rem ht => ⟨(pm5 src forms ls cert ca hs rem ht).1, hSm1AnyLift src (pm5 src forms ls cert ca hs rem ht).2⟩⟩
            cases hcmd : p.command <;> rw [hcmd] at pm3 <;> exact pm3,
          custodyValid := hInv.custodyValid,
          escapesOccInLedger := hInv.escapesOccInLedger }
      intro led0
      refine ⟨hCore', sm1StepMono_of_map_same_core hInv.sm1SourcesNodup
        (fun r _ => (hUpdCore r).1) (fun r _ => (hUpdCore r).2.1),
        (fun r hr => ⟨upd r, List.mem_map.mpr ⟨r, hr, rfl⟩, (hUpdCore r).1, (hUpdCore r).2.1⟩), ?_⟩
      intro cids fixer hComp hFixOk
      unfold validateActorsCompatibleWithExistingCertifiers at hComp ⊢
      dsimp only at hComp ⊢
      have hLed0Sm1 : led0.sm1 = s.ledger.sm1.map upd := rfl
      have hSeenHits : (fun src : DefectSource => led0.sm1.any fun r =>
          r.source == src && r.seenOccurrences.toList.any (fun occ => occ.changes.toList.any (fun cid => cids.contains cid))) =
          (fun src : DefectSource => s.ledger.sm1.any fun r =>
          r.source == src && r.seenOccurrences.toList.any (fun occ => occ.changes.toList.any (fun cid => cids.contains cid))) := by
        rw [hLed0Sm1]; funext src
        rw [List.any_map]
        congr 1; funext r
        simp only [Function.comp_def, (hUpdCore r).1, (hUpdCore r).2.2.1]
      rw [hSeenHits]
      dsimp only [led0] at hComp ⊢
      cases h1 : allExcept (checkDefectCertifiersCompatibility (fun occ => occ.changes.toList.any (fun cid => cids.contains cid)) [fixer])
          (s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)) with
      | error _ => rw [h1] at hComp; cases hComp
      | ok _ =>
        rw [h1] at hComp; dsimp only at hComp ⊢
        cases h2 : allExcept (checkBranchRunCertifiersCompatibility
            (fun occ => occ.changes.toList.any (fun cid => cids.contains cid))
            (s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects))
            (fun src => s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any (fun occ => occ.changes.toList.any (fun cid => cids.contains cid)))
            [fixer]) s.branchRuns with
        | error _ => rw [h2] at hComp; cases hComp
        | ok _ =>
          rw [h2] at hComp; dsimp only at hComp ⊢
          apply (allExcept_ok_iff _ _).mpr
          intro r' hr'
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
          have hOld := (allExcept_ok_iff _ _).mp hComp r hr
          split
          · unfold checkSM1CertifiersCompatibility at hOld ⊢
            dsimp only at hOld ⊢
            split at hOld
            · cases hOld
            · rename_i hSt
              rw [hSt]; dsimp only
              split
              · exact hFixOk
              · rfl
          · exact hOld

theorem handleReopenAcceptedRisk_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {ownerRec : PersistedAuthorityRecord} {src : DefectSource}
    {rat : NonVacuousRationale} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleReopenAcceptedRisk s nowMs (s.seqNo + 1) ownerRec src rat = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleReopenAcceptedRisk at hStep
  dsimp only at hStep
  let activeOnSrc := s.branchRuns.filter fun br => !br.phase.isTerminal && br.defects.any (fun d => d.source == src)
  let inFlightCheck : Except DomainRejection Unit :=
    allExcept (fun br => match br.phase with
      | .awaitingEffect _ _ | .awaitingCI _ _ =>
        .error (.invalidPhase "non-in-flight phase for reopenAcceptedRisk" (reprStr br.phase))
      | _ => .ok ()) activeOnSrc
  change (match inFlightCheck with | .error err => Except.error err | .ok () => _) = _ at hStep
  cases hIF : inFlightCheck with
  | error _ => rw [hIF] at hStep; cases hStep
  | ok uIF =>
    cases uIF; rw [hIF] at hStep; dsimp only at hStep
    cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (reopenScopedAuthors s src) false with
    | error _ => rw [hAuth] at hStep; cases hStep
    | ok uAuth =>
      cases uAuth; rw [hAuth] at hStep; dsimp only at hStep
      cases hFind : findSM1? s.ledger.sm1 src with
      | none => rw [hFind] at hStep; cases hStep
      | some sm =>
        rw [hFind] at hStep; dsimp only at hStep
        cases hReop : sm1ReopenByOwner sm ownerRec rat with
        | error _ => rw [hReop] at hStep; cases hStep
        | ok sm' =>
          rw [hReop] at hStep; injection hStep with hEq; injection hEq with hS hC; subst hS; subst hC
          have hsmMem := List.mem_of_find?_eq_some hFind
          have hsmSrc : sm.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hFind)
          have hReopSpec : ∃ priorAcc priorRat, sm.state = .ownerAcceptedRisk priorAcc priorRat ∧
              sm' = { sm with state := .reopenedByOwner priorAcc ownerRec rat } := by
            unfold sm1ReopenByOwner at hReop
            split at hReop
            · cases hReop
            · cases hst : sm.state with
              | ownerAcceptedRisk pa pr =>
                rw [hst] at hReop; injection hReop with hEq; exact ⟨pa, pr, rfl, hEq.symm⟩
              | _ => rw [hst] at hReop; cases hReop
          obtain ⟨priorAcc, priorRat, hSmSt, hSm'Eq⟩ := hReopSpec
          have hSm'Src : sm'.source = sm.source := by rw [hSm'Eq]
          have hSm'Seen : sm'.seenOccurrences = sm.seenOccurrences := by rw [hSm'Eq]
          have hSm'St : sm'.state = .reopenedByOwner priorAcc ownerRec rat := by rw [hSm'Eq]
          have hSm'Rep : sm'.repairIntroducedCount = sm.repairIntroducedCount := by rw [hSm'Eq]
          have hSm'Wm : sm'.watermark = sm.watermark := by rw [hSm'Eq]
          let led1 : RepoLedger := { s.ledger with sm1 := upsertSM1 s.ledger.sm1 sm' }
          let updBr : BranchRunState → BranchRunState := fun br =>
            if !br.phase.isTerminal && br.defects.any (fun d => d.source == src) then
              { br with stagedClosures := pruneStagedForSource br.defects br.stagedClosures src, lastActivityAtMs := nowMs }
            else br
          let s1 : KernelState := { ledger := led1, seqNo := s.seqNo + 1, lastTimestampMs := nowMs, branchRuns := s.branchRuns.map updBr }
          have hUpdBrCore : ∀ b : BranchRunState,
              (updBr b).branch = b.branch ∧ (updBr b).runId = b.runId ∧ (updBr b).phase = b.phase ∧
              (updBr b).policy = b.policy ∧ (updBr b).changes = b.changes ∧ (updBr b).ejectedChanges = b.ejectedChanges ∧
              (updBr b).sweptChanges = b.sweptChanges ∧ (updBr b).defects = b.defects ∧
              (updBr b).settledEffects = b.settledEffects ∧ (updBr b).custody = b.custody ∧
              (updBr b).passedWithOverride = b.passedWithOverride ∧ (updBr b).ciOverrideRationale = b.ciOverrideRationale := by
            intro b; dsimp only [updBr]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hUpSM1Map : upsertSM1 s.ledger.sm1 sm' = s.ledger.sm1.map (fun r => if r.source == sm'.source then sm' else r) := by
            unfold upsertSM1
            have hany : s.ledger.sm1.any (fun r => r.source == sm'.source) = true :=
              List.any_eq_true.mpr ⟨sm, hsmMem, by rw [hSm'Eq]; exact beq_self_eq_true _⟩
            simp only [hany, ↓reduceIte]
          have hSM1MapCore : ∀ r ∈ s.ledger.sm1,
              (if r.source == sm'.source then sm' else r).source = r.source ∧
              (if r.source == sm'.source then sm' else r).seenOccurrences = r.seenOccurrences := by
            intro r hr
            by_cases h : (r.source == sm'.source) = true
            · have hrEq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr hsmMem (by rw [hSm'Eq] at h; exact beq_iff_eq.mp h)
              subst hrEq; simp only [h, ↓reduceIte]; rw [hSm'Eq]; exact ⟨rfl, rfl⟩
            · simp only [h, Bool.false_eq_true, ↓reduceIte, and_self]
          have hDefAuthEq : ∀ src0 pred,
              defectsAuthorsForSource (takeSnapshot s1) s1.ledger src0 pred =
              defectsAuthorsForSource (takeSnapshot s) s.ledger src0 pred := by
            intro src0 pred
            unfold defectsAuthorsForSource takeSnapshot
            dsimp only [s1, led1]
            apply congrArg List.eraseDups; refine congr (congrArg List.append ?_) ?_
            · simp only [lookupLedgerAuthors]
            · rw [List.flatMap_map]
              congr 1; funext b
              have hc := hUpdBrCore b
              simp only [hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, lookupLedgerAuthors]
          have hElimOptEq : ∀ src0 opt,
              eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src0 opt =
              eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src0 opt := by
            intro src0 opt
            unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
            dsimp only [s1, led1]
            have hActEq : ((s.branchRuns.map updBr).filter fun b => !b.phase.isTerminal).flatMap
                (fun b => (b.defects.filter fun d => d.source == src0).flatMap fun d =>
                  lookupLedgerAuthors { s.ledger with sm1 := upsertSM1 s.ledger.sm1 sm' }
                    d.attributedChanges (b.changes ++ b.ejectedChanges)) =
                (s.branchRuns.filter fun b => !b.phase.isTerminal).flatMap
                (fun b => (b.defects.filter fun d => d.source == src0).flatMap fun d =>
                  lookupLedgerAuthors s.ledger d.attributedChanges (b.changes ++ b.ejectedChanges)) := by
              rw [List.filter_map, List.flatMap_map]
              simp only [Function.comp_def]
              have hFilt : (fun b : BranchRunState => !((updBr b).phase.isTerminal)) = (fun b => !b.phase.isTerminal) := by
                funext b; rw [(hUpdBrCore b).2.2.1]
              rw [hFilt]
              congr 1; funext b
              have hc := hUpdBrCore b
              simp only [hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, lookupLedgerAuthors]
            rw [hActEq]
            cases opt with
            | none => simp only [lookupLedgerAuthors]
            | some r => simp only [lookupLedgerAuthors]
          have hElimEq : ∀ src0,
              eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src0 =
              eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src0 := by
            intro src0
            have hFindMap : s1.ledger.sm1.find? (fun r => r.source == src0) =
                (s.ledger.sm1.find? (fun r => r.source == src0)).map (fun r => if r.source == sm'.source then sm' else r) := by
              dsimp only [s1, led1]; rw [hUpSM1Map]
              exact findSM1?_map_same_src (fun r hr => (hSM1MapCore r hr).1)
            rw [hElimOptEq]
            unfold eliminationAuthorsForSourceInSnapshot
            rw [hFindMap]
            cases hf : s.ledger.sm1.find? (fun r => r.source == src0) with
            | none => rfl
            | some r =>
              have hr := List.mem_of_find?_eq_some hf
              simp only [Option.map_some, (hSM1MapCore r hr).2]
          have hSm1AnyLift : ∀ src0, s.ledger.sm1.any (fun r => r.source == src0) = true →
              led1.sm1.any (fun r => r.source == src0) = true := by
            intro src0 h
            obtain ⟨r, hr, hrs⟩ := List.any_eq_true.mp h
            dsimp only [led1]; rw [hUpSM1Map]
            exact List.any_eq_true.mpr ⟨if r.source == sm'.source then sm' else r,
              List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [(hSM1MapCore r hr).1]; exact hrs⟩
          have hDefSubReopen : ∀ pred a, a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred →
              a ∈ reopenScopedAuthors s src := by
            intro pred a ha
            unfold defectsAuthorsForSource takeSnapshot at ha
            unfold reopenScopedAuthors
            rw [mem_eraseDups_iff, List.mem_append] at ha
            rw [mem_eraseDups_iff, List.mem_append, List.mem_append]
            rcases ha with hEj | hBr
            · left; right
              obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hEj
              rw [List.mem_filter, Bool.and_eq_true] at hdF
              exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdF.1, hdF.2.1⟩, haD⟩
            · left; left
              obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
              obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hdB
              rw [List.mem_filter, Bool.and_eq_true] at hdF
              exact List.mem_flatMap.mpr ⟨b, hbIn, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdF.1, hdF.2.1⟩, haD⟩⟩
          have hElimSubReopen : ∀ a, a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src (some sm) →
              a ∈ reopenScopedAuthors s src := by
            intro a ha
            unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
            unfold reopenScopedAuthors
            rw [mem_eraseDups_iff, List.mem_append] at ha
            rw [mem_eraseDups_iff, List.mem_append, List.mem_append]
            rcases ha with hAE | hS
            · rw [mem_eraseDups_iff, List.mem_append] at hAE
              rcases hAE with hAct | hEj
              · left; left
                obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
                exact List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp hbF).1, hdB⟩
              · exact .inl (.inr hEj)
            · right
              exact List.mem_flatMap.mpr ⟨sm, List.mem_filter.mpr ⟨hsmMem, beq_iff_eq.mpr hsmSrc⟩, hS⟩
          have hSm1FindLift : ∀ src0 sm2, led1.sm1.find? (fun r => r.source == src0) = some sm2 →
              sm2.state ≠ .defectDetected ∨
              ∃ sm1, s.ledger.sm1.find? (fun r => r.source == src0) = some sm1 ∧ sm1.state = sm2.state := by
            intro src0 sm2 hf2
            dsimp only [led1] at hf2; rw [hUpSM1Map] at hf2
            have hFM := findSM1?_map_same_src (sm1s := s.ledger.sm1) (f := fun r => if r.source == sm'.source then sm' else r) (src := src0) (fun r hr => (hSM1MapCore r hr).1)
            unfold findSM1? at hFM; rw [hFM] at hf2
            cases hf1 : s.ledger.sm1.find? (fun r => r.source == src0) with
            | none => rw [hf1] at hf2; cases hf2
            | some r1 =>
              rw [hf1] at hf2; injection hf2 with hEq; subst hEq
              by_cases hEqS : (r1.source == sm'.source) = true
              · simp only [hEqS, ↓reduceIte]; left; rw [hSm'Eq]; intro h; cases h
              · simp only [hEqS, Bool.false_eq_true, ↓reduceIte]; exact .inr ⟨r1, rfl, rfl⟩
          have hCore1 : CoreInv ownership s1 :=
            { repoEq := hInv.repoEq, ownershipEq := hInv.ownershipEq,
              branchNamesNodup := by
                dsimp only [s1]; rw [List.map_map]
                have hEq : s.branchRuns.map ((·.branch.branch) ∘ updBr) = s.branchRuns.map (·.branch.branch) := by
                  apply List.map_congr_left; intro b _; simp only [Function.comp_def, (hUpdBrCore b).1]
                rw [hEq]; exact hInv.branchNamesNodup,
              runIdsNodup := by
                dsimp only [s1]; rw [List.map_map]
                have hEq : s.branchRuns.map ((·.runId) ∘ updBr) = s.branchRuns.map (·.runId) := by
                  apply List.map_congr_left; intro b _; simp only [Function.comp_def, (hUpdBrCore b).2.1]
                rw [hEq]; exact hInv.runIdsNodup,
              nonTerminalChangesNodup := by
                dsimp only [s1]; rw [List.filter_map, List.flatMap_map]
                simp only [Function.comp_def]
                have hF : (fun b : BranchRunState => !((updBr b).phase.isTerminal)) = (fun b => !b.phase.isTerminal) := by
                  funext b; rw [(hUpdBrCore b).2.2.1]
                rw [hF]
                have hEq : (s.branchRuns.filter fun b => !b.phase.isTerminal).flatMap
                    (fun b : BranchRunState => (updBr b).changes.map (·.changeId)) =
                    (s.branchRuns.filter fun b => !b.phase.isTerminal).flatMap (fun b => b.changes.map (·.changeId)) := by
                  congr 1; funext b; rw [(hUpdBrCore b).2.2.2.2.1]
                rw [hEq]; exact hInv.nonTerminalChangesNodup,
              changeAuthorKeysNodup := hInv.changeAuthorKeysNodup,
              sm1SourcesNodup := by
                dsimp only [s1, led1]; rw [hUpSM1Map, List.map_map]
                have hEq : s.ledger.sm1.map ((·.source) ∘ fun r => if r.source == sm'.source then sm' else r) = s.ledger.sm1.map (·.source) := by
                  apply List.map_congr_left; intro r hr; exact (hSM1MapCore r hr).1
                rw [hEq]; exact hInv.sm1SourcesNodup,
              defectIdsNodup := by
                dsimp only [s1, led1]; rw [List.flatMap_map]
                have hEq : s.branchRuns.flatMap (fun a => (updBr a).defects) = s.branchRuns.flatMap (·.defects) := by
                  congr 1; funext b; exact (hUpdBrCore b).2.2.2.2.2.2.2.1
                rw [hEq]; exact hInv.defectIdsNodup,
              sm1Valid := by
                intro r' hr'
                dsimp only [s1, led1] at hr'
                rw [hUpSM1Map] at hr'
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                by_cases hEqSrc : (r.source == sm'.source) = true
                · simp only [hEqSrc, ↓reduceIte]
                  obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid sm hsmMem
                  rw [hSmSt] at r3; dsimp only at r3
                  have hElimSm : eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger sm.source (some sm') =
                      eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger sm.source (some sm) := by
                    rw [hElimOptEq]; unfold eliminationAuthorsForSourceInSnapshot; dsimp only; rw [hSm'Seen]
                  refine ⟨by rw [hSm'Src]; exact r1, by rw [hSm'Seen]; exact r2, ?_, ?_⟩
                  · rw [hSm'St]; dsimp only; rw [hSm'Src, hElimSm, hDefAuthEq sm.source, hDefAuthEq sm.source]
                    refine ⟨vsa_ctx_irrel r3, ?_⟩
                    have hVsa := vsa_of_vpar (ctx := "sm1.reopenedByOwner.reopenedBy") hAuth
                    rw [hsmSrc]
                    refine vsa_sub (fun a ha => ?_) hVsa
                    rw [mem_eraseDups_iff, List.mem_append] at ha
                    rcases ha with hE | hD
                    · exact hElimSubReopen a (hsmSrc ▸ hE)
                    · exact hDefSubReopen _ a hD
                  · intro wm hwm
                    rw [hSm'Wm] at hwm
                    obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                    rw [hSm'Src, hElimSm, hDefAuthEq sm.source]
                    refine ⟨w1, ?_, w3⟩
                    unfold SM1Record.totalDistinctOccurrences at w2 ⊢
                    rw [hSm'Seen, hSm'Rep]; exact w2
                · simp only [hEqSrc, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
                  have hElimR : eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger r.source (some r) =
                      eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) :=
                    hElimOptEq r.source (some r)
                  refine ⟨r1, r2, ?_, ?_⟩
                  · cases hst : r.state with
                    | defectDetected | deferredExpired _ _ | eliminationFalsified _ _ =>
                      rw [hst] at r3; exact r3
                    | deferredActive _ _ _ =>
                      rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR]; exact r3
                    | eliminatedUpstream _ _ _ =>
                      rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR]; exact r3
                    | ownerAcceptedRisk _ _ => rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR, hDefAuthEq r.source]; exact r3
                    | reopenedByOwner _ _ _ => rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR, hDefAuthEq r.source, hDefAuthEq r.source]; exact r3
                  · intro wm hwm
                    obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                    rw [hElimR, hDefAuthEq r.source]; exact ⟨w1, w2, w3⟩,
              ejectedDefectsValid := fun d hd =>
                defectValid_of_sm1_any (led := s.ledger) rfl rfl rfl (hSm1AnyLift d.source) (hSm1FindLift d.source) (hInv.ejectedDefectsValid d hd),
              branchRunsValid := by
                intro b' hb'
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
                obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hb
                have hc := hUpdBrCore b
                have hStagedSub : ∀ p ∈ (updBr b).stagedClosures, p ∈ b.stagedClosures := by
                  intro p hp; dsimp only [updBr] at hp; split at hp
                  · exact (List.mem_filter.mp hp).1
                  · exact hp
                refine ⟨by rw [hc.2.2.2.2.1]; exact b1, by rw [hc.2.2.2.2.2.2.1]; exact b2,
                  by rw [hc.2.2.2.1, hc.1]; exact b3, by rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1]; exact b4,
                  by
                    rw [hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1]
                    exact fun d hd => ⟨(b5 d hd).1, defectValid_of_sm1_any (led := s.ledger) rfl rfl rfl (hSm1AnyLift d.source) (hSm1FindLift d.source) (b5 d hd).2⟩,
                  by rw [hc.2.2.2.2.2.2.2.2.1, hc.2.1]; exact b6, ?_, ?_,
                  by simp only [hasBranchRunOverride, hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2]; exact b9,
                  ?_, by
                    unfold branchRunPhaseConsistency hasBranchRunOverride at b11 ⊢
                    rw [hc.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2]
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
                        dsimp only [updBr]; split
                        · simp only [pruneStagedForSource, b11.2, List.filter_nil]
                        · exact b11.2
                      | resumeCleanup out => cases out <;> (rw [hbp] at b11; exact b11.2)
                      | _ => rw [hbp] at b11; exact b11.2
                    | _ => rw [hbp] at b11; exact b11.2⟩
                · intro p tgt hph
                  rw [hc.2.2.1] at hph
                  obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                  exact ⟨p1, by rw [hc.2.1]; exact p2, fun src0 forms ls cert ca hs rem ht => by
                    rw [hElimEq src0]; exact p3 src0 forms ls cert ca hs rem ht⟩
                · intro hne
                  have hne0 : b.stagedClosures ≠ [] := by
                    intro h0; apply hne
                    dsimp only [updBr]; split
                    · simp only [pruneStagedForSource, h0, List.filter_nil]
                    · exact h0
                  obtain ⟨s1', s2', s3'⟩ := b8 hne0
                  refine ⟨by rw [hc.2.2.1]; exact s1', ?_, fun p hp => ?_⟩
                  · dsimp only [updBr]; split
                    · exact nodup_map_filter_of_nodup s2'
                    · exact s2'
                  · obtain ⟨d, hfd, hauth⟩ := s3' p (hStagedSub p hp)
                    refine ⟨d, by rw [hc.2.2.2.2.2.2.2.1]; exact hfd,
                      vsa_sub (stagedProposalAuthors_sub (by rw [hElimEq d.source]; exact fun _ h => h)
                        (by rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1]; exact fun _ h => h)) hauth⟩
                · intro hreq
                  rw [hc.2.2.1] at hreq
                  obtain ⟨hstNil, hallD⟩ := b10 hreq
                  refine ⟨?_, fun d hd => ?_⟩
                  · dsimp only [updBr]; split
                    · simp only [pruneStagedForSource, hstNil, List.filter_nil]
                    · exact hstNil
                  · rw [hc.2.2.2.2.2.2.2.1] at hd
                    refine ⟨(hallD d hd).1, hSm1AnyLift d.source (hallD d hd).2⟩,
              escapesValid := hInv.escapesValid,
              pendingAgentSafe := by
                intro b' hb'; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
                intro p tgt hph; rw [(hUpdBrCore b).2.2.1] at hph
                obtain ⟨a1, a2, a3⟩ := hInv.pendingAgentSafe b hb p tgt hph
                exact ⟨fun spec h => by
                    obtain ⟨hrid, hfx⟩ := a1 spec h
                    exact ⟨by rw [(hUpdBrCore b).2.1]; exact hrid,
                      fun st fx ht => by rw [(hUpdBrCore b).2.2.2.1]; exact hfx st fx ht⟩,
                  fun rid h => by rw [(hUpdBrCore b).2.1]; exact a2 rid h, a3⟩,
              prePushSafe := by
                intro b' hb'; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
                have hc := hUpdBrCore b
                refine ⟨fun p pl pr bs hph => ?_, fun p hs bs pr hph => ?_⟩
                · rw [hc.2.2.1] at hph
                  have h := (hInv.prePushSafe b hb).1 p pl pr bs hph
                  rw [hc.2.1]; exact h
                · rw [hc.2.2.1] at hph
                  have h := (hInv.prePushSafe b hb).2 p hs bs pr hph
                  rw [hc.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1]; exact h,
              recheckWF := by
                intro b' hb'; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
                have hc := hUpdBrCore b
                have hrw := hInv.recheckWF b hb
                unfold sweepRecheckWF at hrw ⊢
                rw [hc.2.2.1]; exact hrw,
              defectChangesInSeen := by
                intro d hd
                dsimp only [s1, led1] at hd ⊢
                have hFlat : (s.branchRuns.map updBr).flatMap (·.defects) = s.branchRuns.flatMap (·.defects) := by
                  rw [List.flatMap_map]; congr 1; funext b; exact (hUpdBrCore b).2.2.2.2.2.2.2.1
                rw [hFlat] at hd
                obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d hd
                rw [hUpSM1Map]
                exact ⟨if r.source == sm'.source then sm' else r, List.mem_map.mpr ⟨r, hr, rfl⟩,
                  by rw [(hSM1MapCore r hr).1]; exact hsr, by rw [(hSM1MapCore r hr).2]; exact hcov⟩,
              sm1SeenNodup := by
                intro r' hr'
                dsimp only [s1, led1] at hr'; rw [hUpSM1Map] at hr'
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                rw [(hSM1MapCore r hr).2]; exact hInv.sm1SeenNodup r hr,
              branchChangesNodup := by
                intro b' hb'; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
                rw [(hUpdBrCore b).2.2.2.2.1, (hUpdBrCore b).2.2.2.2.2.1]
                exact hInv.branchChangesNodup b hb,
              settledSeqLe := by
                intro b' hb' k hk; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
                rw [(hUpdBrCore b).2.2.2.2.2.2.2.2.1] at hk
                exact Nat.le_trans (hInv.settledSeqLe b hb k hk) (Nat.le_succ _),
              pendingMetaValid := by
                intro b' hb' p tgt hph; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
                have hc := hUpdBrCore b
                rw [hc.2.2.1] at hph
                obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid b hb p tgt hph
                refine ⟨Nat.le_trans pm1 (Nat.le_succ _), by rw [hc.2.2.2.2.2.2.2.2.1]; exact pm2,
                  ?_, pm4, fun src0 forms ls cert ca hs rem ht =>
                    ⟨(pm5 src0 forms ls cert ca hs rem ht).1, hSm1AnyLift src0 (pm5 src0 forms ls cert ca hs rem ht).2⟩⟩
                cases hcmd : p.command <;> rw [hcmd] at pm3 <;>
                  simp only [validatePendingEffectCommand, hc.2.1] at pm3 ⊢ <;>
                  exact pm3,
              custodyValid := by
                intro b' hb'; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
                rw [(hUpdBrCore b).2.2.2.2.2.2.2.2.2.1]; exact hInv.custodyValid b hb,
              escapesOccInLedger := hInv.escapesOccInLedger }
          have hMono : sm1StepMono s.ledger.sm1 led1.sm1 := by
            dsimp only [led1]; rw [hUpSM1Map]
            refine ⟨?_, ?_⟩
            · intro r hr p b hst r' hr' hsr
              obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
              have hEq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr0 hr ((hSM1MapCore r0 hr0).1.symm.trans hsr)
              subst hEq; intro b0 c0 o0 hbad
              by_cases hEqS : (r0.source == sm'.source) = true
              · simp only [hEqS, ↓reduceIte] at hbad; rw [hSm'Eq] at hbad; cases hbad
              · simp only [hEqS, Bool.false_eq_true, ↓reduceIte] at hbad; rw [hst] at hbad; cases hbad
            · intro r hr pf fl hst r' hr' hsr
              obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
              have hEq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr0 hr ((hSM1MapCore r0 hr0).1.symm.trans hsr)
              subst hEq; intro b0 c0 o0 hbad
              by_cases hEqS : (r0.source == sm'.source) = true
              · simp only [hEqS, ↓reduceIte] at hbad; rw [hSm'Eq] at hbad; cases hbad
              · simp only [hEqS, Bool.false_eq_true, ↓reduceIte] at hbad; rw [hst] at hbad; cases hbad
          exact StepPost.mk hCore1 rfl hMono (cmdsAgentSafe_nil _) (cmdsPublishSafe_nil _) (cmdsPushSafe_nil _)

theorem handleApproveCleanNoSurface_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {allAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleApproveCleanNoSurface s nowMs (s.seqNo + 1) br allAuthors ownerRec = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleApproveCleanNoSurface at hStep
  cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | error _ => rw [hAuth] at hStep; cases hStep
  | ok _ =>
    rw [hAuth] at hStep; dsimp only at hStep
    cases hPh : br.phase with
    | parkedForOwner rs tgt =>
      cases tgt with
      | clearVerifyNoSurface headSha pendingRecheck =>
        rw [hPh] at hStep; dsimp only at hStep
        cases hAdv : advanceAfterCleanStep s.branchRuns s.ledger (s.seqNo + 1) br .verify pendingRecheck headSha nowMs with
        | error _ => rw [hAdv] at hStep; cases hStep
        | ok res =>
          rcases res with ⟨led', br', cmds0⟩
          rw [hAdv] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          have hRwf := (hInv.recheckWF br hbr).1
          rw [hPh] at hRwf
          obtain ⟨hCore, _, hMono, hAg, hPub, hPush⟩ :=
            advanceAfterCleanStep_preserves_self hInv hbr (by rw [hPh]; rfl) (Nat.lt_succ_self s.seqNo) hRwf
              (fun h => by cases h) (fun h => by cases h) hAdv
          exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMono hAg hPub hPush
      | _ => rw [hPh] at hStep; cases hStep
    | _ => rw [hPh] at hStep; cases hStep

theorem handleApproveScopedShippedException_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {ownerRec : PersistedAuthorityRecord} {did : DefectId}
    {rat : NonVacuousRationale} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleApproveScopedShippedException s nowMs (s.seqNo + 1) br ownerRec did rat = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleApproveScopedShippedException at hStep
  have hBrVal := hInv.branchRunsValid br hbr
  cases hPh : br.phase with
  | parkedForOwner rs tgt =>
    cases tgt with
    | resumeTwoPartClosure headSha rem =>
      rw [hPh] at hStep; dsimp only at hStep
      cases hFind : br.defects.find? (fun x => x.defectId == did) with
      | none => rw [hFind] at hStep; cases hStep
      | some d =>
        rw [hFind] at hStep; dsimp only at hStep
        cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true
            (activeAuthorsForOccurrence s.ledger br d.attributedChanges) false with
        | error _ => rw [hAuth] at hStep; cases hStep
        | ok uAuth =>
          cases uAuth; rw [hAuth] at hStep; dsimp only at hStep
          let ic := InstanceClosure.scopedShippedException s.ledger.repo ownerRec rat d.attributedChanges
          let updD : ChangeDefect → ChangeDefect := fun x =>
            if x.defectId == did then { x with instanceClosure := some ic, detectedAtHead := headSha } else x
          let defects' := br.defects.map updD
          let staged' := br.stagedClosures.filter fun p => p.defectId != did
          let br1 : BranchRunState := { br with defects := defects', stagedClosures := staged', passedWithOverride := true }
          let s1 : KernelState := { s with branchRuns := upsertBranchRun s.branchRuns br1 }
          have hUpdCore : ∀ x : ChangeDefect,
              (updD x).defectId = x.defectId ∧ (updD x).source = x.source ∧
              (updD x).attributedChanges = x.attributedChanges ∧ (updD x).systemicClosure = x.systemicClosure := by
            intro x; dsimp only [updD]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
          have hdMem := List.mem_of_find?_eq_some hFind
          have hdId : d.defectId = did := beq_iff_eq.mp (List.find?_some (p := fun x : ChangeDefect => x.defectId == did) hFind)
          have hDefEq : defects'.map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
              br.defects.map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) := by
            dsimp only [defects']; rw [List.map_map]
            apply List.map_congr_left; intro x _; simp only [Function.comp_def, (hUpdCore x).2.1, (hUpdCore x).2.2.1, (hUpdCore x).2.2.2]
          have hDefIdEq : defects'.map (·.defectId) = br.defects.map (·.defectId) := by
            dsimp only [defects']; rw [List.map_map]
            apply List.map_congr_left; intro x _; exact (hUpdCore x).1
          have hHasShip : hasActiveShippedException defects' = true := by
            unfold hasActiveShippedException
            apply List.any_eq_true.mpr
            refine ⟨updD d, List.mem_map.mpr ⟨d, hdMem, rfl⟩, ?_⟩
            dsimp only [updD]; simp only [hdId, beq_self_eq_true, ↓reduceIte, ic]
          have hDefAuthEq : ∀ src0 pred,
              (∀ d1 d2, d1.systemicClosure = d2.systemicClosure → pred d1 = pred d2) →
              defectsAuthorsForSource (takeSnapshot s1) s1.ledger src0 pred =
              defectsAuthorsForSource (takeSnapshot s) s.ledger src0 pred := by
            intro src0 pred hPred
            unfold defectsAuthorsForSource takeSnapshot; dsimp only [s1]
            rw [upsertBranchRun_replace_map hbr (br' := br1) rfl]
            congr 1; congr 1
            rw [List.flatMap_map]
            apply congrArg List.flatten
            apply List.map_congr_left; intro x hx
            by_cases hxb : (x.branch.branch == br.branch.branch) = true
            · have hxEq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp hxb); subst hxEq
              simp only [beq_self_eq_true, ↓reduceIte, br1, defects']
              rw [List.filter_map, List.flatMap_map]
              simp only [Function.comp_def]
              have hF : (fun x : ChangeDefect => (updD x).source == src0 && pred (updD x)) =
                  (fun x : ChangeDefect => x.source == src0 && pred x) := by
                funext x; rw [(hUpdCore x).2.1, hPred (updD x) x (hUpdCore x).2.2.2]
              rw [hF]
              congr 1; funext x; rw [(hUpdCore x).2.2.1]
            · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
          have hElimEq : ∀ src0,
              eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src0 =
              eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src0 := by
            intro src0
            unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
            dsimp only [s1]
            rw [upsertBranchRun_replace_map hbr (br' := br1) rfl, List.filter_map, List.flatMap_map]
            simp only [Function.comp_def]
            congr 1; congr 1; congr 1; congr 1
            have hBr1Nt : (!br1.phase.isTerminal) = true := by dsimp only [br1]; rw [hPh]; rfl
            have hBrNt : (!br.phase.isTerminal) = true := by rw [hPh]; rfl
            have hGo : ∀ (xs : List BranchRunState),
                (∀ x ∈ xs, (x.branch.branch == br.branch.branch) = true → x = br) →
                (xs.filter fun x => !(if x.branch.branch == br.branch.branch then br1 else x).phase.isTerminal).flatMap
                  (fun x => ((if x.branch.branch == br.branch.branch then br1 else x).defects.filter fun d => d.source == src0).flatMap fun d =>
                    lookupLedgerAuthors s.ledger d.attributedChanges ((if x.branch.branch == br.branch.branch then br1 else x).changes ++
                      (if x.branch.branch == br.branch.branch then br1 else x).ejectedChanges)) =
                (xs.filter fun x => !x.phase.isTerminal).flatMap
                  (fun x => (x.defects.filter fun d => d.source == src0).flatMap fun d =>
                    lookupLedgerAuthors s.ledger d.attributedChanges (x.changes ++ x.ejectedChanges)) := by
              intro xs
              induction xs with
              | nil => intro _; rfl
              | cons x tl ih =>
                intro hu
                simp only [List.filter_cons]
                by_cases hxb : (x.branch.branch == br.branch.branch) = true
                · have hx := hu x List.mem_cons_self hxb; subst hx
                  simp only [beq_self_eq_true, ↓reduceIte, hBr1Nt, hBrNt, List.flatMap_cons]
                  congr 1
                  · dsimp only [br1, defects']; rw [List.filter_map, List.flatMap_map]
                    simp only [Function.comp_def]
                    have hFD : (fun x : ChangeDefect => (updD x).source == src0) = (fun x => x.source == src0) := by
                      funext y; rw [(hUpdCore y).2.1]
                    rw [hFD]; congr 1; funext y; rw [(hUpdCore y).2.2.1]
                  · exact ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
                · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                  cases ht : (!x.phase.isTerminal) with
                  | true =>
                    simp only [↓reduceIte, List.flatMap_cons, hxb, Bool.false_eq_true]
                    rw [ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))]
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
            exact hGo s.branchRuns (fun x hx hxb => mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp hxb))
          have hCore1 : CoreInv ownership s1 :=
            { repoEq := hInv.repoEq, ownershipEq := hInv.ownershipEq,
              branchNamesNodup := by
                dsimp only [s1]; rw [upsertBranchRun_replace_map hbr (br' := br1) rfl, List.map_map]
                have hEq : s.branchRuns.map ((·.branch.branch) ∘ fun x => if x.branch.branch == br.branch.branch then br1 else x) =
                    s.branchRuns.map (·.branch.branch) := by
                  apply List.map_congr_left; intro x _; dsimp only [Function.comp_def]
                  by_cases h : (x.branch.branch == br.branch.branch) = true
                  · simp only [h, ↓reduceIte, br1]; exact (beq_iff_eq.mp h).symm
                  · simp only [h, Bool.false_eq_true, ↓reduceIte]
                rw [hEq]; exact hInv.branchNamesNodup,
              runIdsNodup := by
                dsimp only [s1]; rw [upsertBranchRun_replace_map hbr (br' := br1) rfl, List.map_map]
                have hEq : s.branchRuns.map ((·.runId) ∘ fun x => if x.branch.branch == br.branch.branch then br1 else x) =
                    s.branchRuns.map (·.runId) := by
                  apply List.map_congr_left; intro x hx; dsimp only [Function.comp_def]
                  by_cases h : (x.branch.branch == br.branch.branch) = true
                  · have hxEq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp h); subst hxEq
                    simp only [beq_self_eq_true, ↓reduceIte, br1]
                  · simp only [h, Bool.false_eq_true, ↓reduceIte]
                rw [hEq]; exact hInv.runIdsNodup,
              nonTerminalChangesNodup :=
                nonTerminalChanges_nodup_upsertBranchRun hbr hInv.branchNamesNodup hInv.nonTerminalChangesNodup
                  rfl (fun h => h) (fun _ h => h) (fun _ => by
                    have h := hInv.nonTerminalChangesNodup
                    exact nodup_of_mem_flatMap (f := fun b : BranchRunState => b.changes.map (·.changeId)) h
                      (List.mem_filter.mpr ⟨hbr, by rw [hPh]; rfl⟩)),
              changeAuthorKeysNodup := hInv.changeAuthorKeysNodup,
              sm1SourcesNodup := hInv.sm1SourcesNodup,
              defectIdsNodup := by
                dsimp only [s1]; rw [upsertBranchRun_replace_map hbr (br' := br1) rfl]
                have hFlatMap2 : ((s.branchRuns.map fun x => if x.branch.branch == br.branch.branch then br1 else x).flatMap (·.defects)).map (·.defectId) =
                    (s.branchRuns.flatMap (·.defects)).map (·.defectId) := by
                  rw [List.map_flatMap, List.map_flatMap, List.flatMap_map]
                  apply congrArg List.flatten
                  apply List.map_congr_left; intro x hx
                  by_cases h : (x.branch.branch == br.branch.branch) = true
                  · have hxEq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp h); subst hxEq
                    simp only [beq_self_eq_true, ↓reduceIte, br1]; exact hDefIdEq
                  · simp only [h, Bool.false_eq_true, ↓reduceIte]
                have h := hInv.defectIdsNodup
                rw [List.map_append] at h ⊢; rw [hFlatMap2]; exact h,
              sm1Valid := by
                intro r hr
                obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
                have hf0 : s.ledger.sm1.find? (fun x => x.source == r.source) = some r :=
                  find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hr
                have hElimR : eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger r.source (some r) =
                    eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) := by
                  calc eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger r.source (some r)
                    _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger r.source := by rw [hf0]
                    _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source := hElimEq r.source
                    _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) := by rw [hf0]
                refine ⟨r1, r2, ?_, ?_⟩
                · cases hst : r.state with
                  | defectDetected | deferredExpired _ _ | eliminationFalsified _ _ =>
                    rw [hst] at r3; exact r3
                  | deferredActive _ _ _ =>
                    rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR]; exact r3
                  | eliminatedUpstream _ _ _ =>
                    rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR]; exact r3
                  | ownerAcceptedRisk _ _ =>
                    rw [hst] at r3; dsimp only at r3 ⊢
                    rw [hElimR, hDefAuthEq r.source _ (fun _ _ h => by simp [h])]; exact r3
                  | reopenedByOwner _ _ _ =>
                    rw [hst] at r3; dsimp only at r3 ⊢
                    rw [hElimR, hDefAuthEq r.source _ (fun _ _ h => by simp [h]),
                        hDefAuthEq r.source _ (fun _ _ h => by simp [h])]; exact r3
                · intro wm hwm
                  obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                  rw [hElimR, hDefAuthEq r.source _ (fun _ _ h => by simp [h])]; exact ⟨w1, w2, w3⟩,
              ejectedDefectsValid := hInv.ejectedDefectsValid,
              branchRunsValid := by
                intro b hb
                rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                · refine ⟨hBrVal.1, hBrVal.2.1, hBrVal.2.2.1, hBrVal.2.2.2.1, ?_, hBrVal.2.2.2.2.2.1, ?_, ?_,
                    by simp only [br1, hasBranchRunOverride, hHasShip, Bool.true_or], (fun h => by rw [hPh] at h; cases h),
                    ⟨(fun _ _ _ h => by rw [hPh] at h; cases h), by dsimp only [br1]; rw [hPh]; trivial⟩⟩
                  · intro x' hx'
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
                    obtain ⟨hSw, hd1, hd2, hd3, hd4, hd5⟩ := hBrVal.2.2.2.2.1 x hx
                    refine ⟨by rw [(hUpdCore x).2.2.1]; exact hSw,
                      by rw [(hUpdCore x).2.1]; exact hd1, by rw [(hUpdCore x).2.1]; exact hd2,
                      by rw [(hUpdCore x).2.2.1]; exact hd3, ?_, by rw [(hUpdCore x).2.1, (hUpdCore x).2.2.1, (hUpdCore x).2.2.2]; exact hd5⟩
                    intro r app rat0 attr hic
                    dsimp only [updD] at hic
                    by_cases hxd : (x.defectId == did) = true
                    · simp only [hxd, ↓reduceIte] at hic
                      injection hic with hIcEq
                      dsimp only [ic] at hIcEq
                      injection hIcEq with hR hA hRt hAt; subst hR; subst hA; subst hRt; subst hAt
                      have hxEq : x = d := by
                        have hNdD : (br.defects.map (·.defectId)).Nodup := by
                          have h := hInv.defectIdsNodup; rw [List.map_append] at h
                          have h2 := (List.nodup_append.mp h).2.1; rw [List.map_flatMap] at h2
                          exact nodup_of_mem_flatMap (f := fun b : BranchRunState => b.defects.map (·.defectId)) h2 hbr
                        exact mem_eq_of_map_nodup hNdD hx hdMem ((beq_iff_eq.mp hxd).trans hdId.symm)
                      subst hxEq
                      refine ⟨rfl, ?_, hd3, ?_⟩
                      · rw [(hUpdCore x).2.2.1]
                        unfold NonEmptyList.all OccurrenceKey.contains
                        simp only [Bool.and_eq_true]
                        exact ⟨(nel_contains_iff_mem _ _).mpr List.mem_cons_self,
                          List.all_eq_true.mpr (fun c hc => (nel_contains_iff_mem _ _).mpr (List.mem_cons_of_mem _ hc))⟩
                      · rw [(hUpdCore x).2.2.1]
                        unfold activeAuthorsForOccurrence at hAuth
                        refine vsa_sub (fun a ha => ?_) (vsa_of_vpar hAuth)
                        rw [mem_eraseDups_iff, List.mem_append] at ha
                        rcases ha with h | h <;> exact h
                    · simp only [hxd, Bool.false_eq_true, ↓reduceIte] at hic
                      have hOld := hd4 r app rat0 attr hic
                      rw [(hUpdCore x).2.2.1]; exact hOld
                  · intro p tgt hph; rw [hPh] at hph; cases hph
                  · intro hne
                    have hne0 : br.stagedClosures ≠ [] := fun h0 => hne (by simp [br1, staged', h0])
                    obtain ⟨_, hnd0, hall0⟩ := hBrVal.2.2.2.2.2.2.2.1 hne0
                    refine ⟨by rw [hPh]; rfl, nodup_map_filter_of_nodup hnd0, fun p hp => ?_⟩
                    have hpF := List.mem_filter.mp hp
                    obtain ⟨d0, hfd0, hauth0⟩ := hall0 p hpF.1
                    have hfd' : defects'.find? (fun x => x.defectId == p.defectId) = some (updD d0) := by
                      dsimp only [defects']
                      have hgo : ∀ xs : List ChangeDefect, xs.find? (fun x => x.defectId == p.defectId) = some d0 →
                          (xs.map updD).find? (fun x => x.defectId == p.defectId) = some (updD d0) := by
                        intro xs
                        induction xs with
                        | nil => intro h; cases h
                        | cons y yt ih =>
                          intro h; simp only [List.find?_cons, List.map_cons, (hUpdCore y).1] at h ⊢
                          cases hy : (y.defectId == p.defectId) with
                          | true => rw [hy] at h; injection h with heq; subst heq; rfl
                          | false => rw [hy] at h; exact ih h
                      exact hgo br.defects hfd0
                    refine ⟨updD d0, hfd', vsa_sub (stagedProposalAuthors_sub
                      (by rw [(hUpdCore d0).2.1, hElimEq d0.source]; exact fun _ h => h)
                      (by rw [(hUpdCore d0).2.2.1]; exact fun _ h => h)) hauth0⟩
                · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hbOld
                  refine ⟨b1, b2, b3, b4, b5, b6, ?_, ?_, b9, b10, b11⟩
                  · intro p tgt hph
                    obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                    exact ⟨p1, p2, fun src0 forms ls cert ca hs rem0 ht => by rw [hElimEq src0]; exact p3 src0 forms ls cert ca hs rem0 ht⟩
                  · intro hne
                    obtain ⟨s1', s2', s3'⟩ := b8 hne
                    refine ⟨s1', s2', fun p hp => ?_⟩
                    obtain ⟨d0, hfd, hauth⟩ := s3' p hp
                    refine ⟨d0, hfd, vsa_sub (stagedProposalAuthors_sub (s1 := s) (s2 := s1)
                      (fun _ h => by rw [hElimEq d0.source] at h; exact h) (fun _ h => h)) hauth⟩,
              escapesValid := hInv.escapesValid,
              pendingAgentSafe := by
                intro b hb
                rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                · exact hInv.pendingAgentSafe br hbr
                · exact hInv.pendingAgentSafe b hbOld,
              prePushSafe := by
                intro b hb
                rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                · exact hInv.prePushSafe br hbr
                · exact hInv.prePushSafe b hbOld,
              recheckWF := by
                intro b hb
                rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                · exact hInv.recheckWF br hbr
                · exact hInv.recheckWF b hbOld,
              defectChangesInSeen := by
                intro d' hd'
                rcases List.mem_append.mp hd' with hEj | hBr
                · exact hInv.defectChangesInSeen d' (List.mem_append_left _ hEj)
                · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
                  rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
                  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdB
                    rw [(hUpdCore x).2.1, (hUpdCore x).2.2.1]
                    exact hInv.defectChangesInSeen x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨br, hbr, hx⟩))
                  · exact hInv.defectChangesInSeen d' (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdB⟩)),
              sm1SeenNodup := hInv.sm1SeenNodup,
              branchChangesNodup := by
                intro b hb
                rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                · exact hInv.branchChangesNodup br hbr
                · exact hInv.branchChangesNodup b hbOld,
              settledSeqLe := by
                intro b hb
                rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                · exact hInv.settledSeqLe br hbr
                · exact hInv.settledSeqLe b hbOld,
              pendingMetaValid := by
                intro b hb p tgt hph
                rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                · dsimp only [br1] at hph; rw [hPh] at hph; cases hph
                · exact hInv.pendingMetaValid b hbOld p tgt hph,
              custodyValid := by
                intro b hb
                rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                · exact hInv.custodyValid br hbr
                · exact hInv.custodyValid b hbOld,
              escapesOccInLedger := hInv.escapesOccInLedger }
          have hBr1Eq : { br with
              phase := .parkedForOwner rs (.resumeTwoPartClosure headSha rem),
              defects := defects', stagedClosures := staged', passedWithOverride := true } = br1 := by
            simp only [br1, ← hPh]
          rw [hBr1Eq] at hStep
          rw [resumeAfterTwoPartUpdate_upsert_self_eq hbr hInv.branchNamesNodup (br := br1) rfl rfl rfl hDefEq (fun _ => rfl)] at hStep
          cases hRes : resumeAfterTwoPartUpdate s1 s.ledger (s.seqNo + 1) br1 headSha rem nowMs [] true with
          | error _ => rw [hRes] at hStep; cases hStep
          | ok res =>
            rcases res with ⟨led', br', cmds0⟩
            rw [hRes] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
            injection hEq with hS hC; subst hS; subst hC
            have hBr1In : br1 ∈ s1.branchRuns := self_mem_upsertBranchRun s.branchRuns br1
            have hRwf1 := (hCore1.recheckWF br1 hBr1In).1
            rw [show br1.phase = .parkedForOwner rs (.resumeTwoPartClosure headSha rem) from hPh] at hRwf1
            obtain ⟨hCore, hbb', hMono, hAg, hPub, hPush⟩ :=
              resumeAfterTwoPartUpdate_preserves_self hCore1 hBr1In (by dsimp only [br1]; rw [hPh]; rfl) (Nat.lt_succ_self s.seqNo) hRwf1 hRes
            have hUp : upsertBranchRun s1.branchRuns br' = upsertBranchRun s.branchRuns br' :=
              upsertBranchRun_idem s.branchRuns br1 br' hbb'.symm
            dsimp only [s1] at hCore hAg hPub hPush; rw [hUp] at hCore hAg hPub hPush
            exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMono hAg hPub hPush
    | _ => rw [hPh] at hStep; cases hStep
  | _ => rw [hPh] at hStep; cases hStep

theorem enterSweepStep_empty_staged_runs_irrel
    {runs1 runs2 : List BranchRunState} {led : RepoLedger} {br : BranchRunState}
    {nextSeq nowMs : Nat} {rem : List CheckStep} {head : CommitSha}
    (hEmpty : br.stagedClosures = []) :
    enterSweepStep runs1 led nextSeq br rem head nowMs =
    enterSweepStep runs2 led nextSeq br rem head nowMs := by
  unfold enterSweepStep; dsimp only
  cases nextSweepStep? (normalizeCheckSteps rem) with
  | some st => cases st <;> rfl
  | none =>
    unfold commitStagedClosures
    simp only [hEmpty, List.isEmpty_nil, ↓reduceIte]

theorem enterSweepStep_upsert_self_eq_for_src
    {runs : List BranchRunState} {led : RepoLedger} {br0 br : BranchRunState}
    {nextSeq nowMs : Nat} {rem : List CheckStep} {head : CommitSha}
    (hbr0 : br0 ∈ runs) (hNd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefNd : (br.defects.map (·.defectId)).Nodup)
    (hDefEqForPs : ∀ p ∈ br.stagedClosures, ∀ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d →
      (br.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
      (br0.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)))
    (hAuthEq : ∀ occ, lookupLedgerAuthors led occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors led occ (br0.changes ++ br0.ejectedChanges)) :
    enterSweepStep runs led nextSeq br rem head nowMs =
    enterSweepStep (upsertBranchRun runs br) led nextSeq br rem head nowMs := by
  unfold enterSweepStep; dsimp only
  cases nextSweepStep? (normalizeCheckSteps rem) with
  | some st => cases st <;> rfl
  | none =>
    unfold commitStagedClosures; dsimp only
    cases br.stagedClosures.isEmpty with
    | true => rfl
    | false =>
      rw [foldStagedProposals_upsert_self_eq_for_src (acc := initStagedFoldAcc led br) hbr0 hNd hbb hrid hTerm hDefNd rfl
        (fun p hp => hDefEqForPs p ((orderProposalsForEval_mem_iff _ _).mp hp)) hAuthEq]

theorem mem_upsertSM1_of_ne_src {xs : List SM1Record} {rec r' : SM1Record}
    (hMem : r' ∈ upsertSM1 xs rec) (hNe : rec.source ≠ r'.source) : r' ∈ xs := by
  unfold upsertSM1 at hMem
  split at hMem
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hMem
    by_cases heq : (x.source == rec.source) = true
    · simp only [heq, ↓reduceIte] at hNe; exact absurd rfl hNe
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]; exact hx
  · rcases List.mem_append.mp hMem with hx | hrec
    · exact hx
    · rcases List.mem_cons.mp hrec with rfl | hnil
      · exact absurd rfl hNe
      · cases hnil

theorem recordFixerOnChanges_sm1 (led : RepoLedger) (f : ActorId) (cs : List ChangeRecord) :
    (recordFixerOnChanges led f cs).1.sm1 = led.sm1 := by
  induction cs generalizing led with
  | nil => rfl
  | cons c tl ih =>
    unfold recordFixerOnChanges; dsimp only
    rw [ih _]
    unfold recordChangeAuthorsInLedger; dsimp only
    split <;> rfl

theorem sm1ApplyEliminatedUpstream_src
    {r sm' : SM1Record} {occ : OccurrenceKey} {rep : Bool} {forms : NonEmptyList EliminationForm}
    {sha : CommitSha} {cert : PersistedAuthorityRecord} {ack : Option NonVacuousRationale}
    {sc : SystemicClosure}
    (hApp : sm1ApplyEliminatedUpstream r occ rep forms sha cert ack = .ok (sm', sc)) :
    sm'.source = r.source := by
  unfold sm1ApplyEliminatedUpstream at hApp
  cases hst : r.state with
  | ownerAcceptedRisk _ _ => rw [hst] at hApp; cases hApp
  | eliminatedUpstream _ _ _ =>
    rw [hst] at hApp; dsimp only at hApp
    split at hApp
    · injection hApp with hp; injection hp with h1 _; rw [← h1]
    · split at hApp
      · injection hApp with hp; injection hp with h1 _; rw [← h1]
      · cases hApp
  | defectDetected | deferredActive _ _ _ | deferredExpired _ _ | eliminationFalsified _ _ | reopenedByOwner _ _ _ =>
    rw [hst] at hApp; dsimp only at hApp
    by_cases hR : (r.requiresOwnerResolution && !(cert.wasOwnerAuthority && cert.origin == .explicitInteractive)) = true
    · simp only [hR, ↓reduceIte] at hApp; cases hApp
    · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hApp
      cases hIE : (cert.wasOwnerAuthority && cert.origin == .explicitInteractive) with
      | false => rw [hIE] at hApp; injection hApp with hp; injection hp with h1 _; rw [← h1]
      | true =>
        rw [hIE] at hApp; cases ack with
        | some _ => injection hApp with hp; injection hp with h1 _; rw [← h1]
        | none =>
          dsimp only at hApp; split at hApp
          · cases hApp
          · injection hApp with hp; injection hp with h1 _; rw [← h1]

theorem sm1ApplyDeferredWithinBounds_src
    {r sm' : SM1Record} {occ : OccurrenceKey} {rep : Bool} {bounds : NonEmptyList DeferralBound}
    {cert : PersistedAuthorityRecord} {sc : SystemicClosure}
    (hApp : sm1ApplyDeferredWithinBounds r occ rep bounds cert = .ok (sm', sc)) :
    sm'.source = r.source := by
  unfold sm1ApplyDeferredWithinBounds at hApp
  cases hst : r.state with
  | deferredExpired _ _ | eliminationFalsified _ _ | reopenedByOwner _ _ _ | eliminatedUpstream _ _ _ | ownerAcceptedRisk _ _ =>
    rw [hst] at hApp; cases hApp
  | defectDetected =>
    rw [hst] at hApp; dsimp only at hApp
    split at hApp
    · cases hApp
    · split at hApp
      · cases hApp
      · injection hApp with hp; injection hp with h1 _; rw [← h1]
  | deferredActive _ _ _ =>
    rw [hst] at hApp; dsimp only at hApp
    split at hApp
    · injection hApp with hp; injection hp with h1 _; rw [← h1]
    · cases hApp

theorem sm1ApplyOwnerAcceptedRisk_src
    {r sm' : SM1Record} {ownerRec : PersistedAuthorityRecord} {rat : NonVacuousRationale}
    {sc : SystemicClosure}
    (hApp : sm1ApplyOwnerAcceptedRisk r ownerRec rat = .ok (sm', sc)) :
    sm'.source = r.source := by
  unfold sm1ApplyOwnerAcceptedRisk at hApp
  by_cases hOwn : (!ownerRec.wasOwnerAuthority || ownerRec.origin != .explicitInteractive) = true
  · simp only [hOwn, ↓reduceIte] at hApp; cases hApp
  · simp only [hOwn, Bool.false_eq_true, ↓reduceIte] at hApp
    cases hst : r.state with
    | eliminatedUpstream _ _ _ => rw [hst] at hApp; cases hApp
    | ownerAcceptedRisk _ _ => rw [hst] at hApp; injection hApp with hp; injection hp with h1 _; rw [← h1]
    | defectDetected | deferredActive _ _ _ | deferredExpired _ _ | eliminationFalsified _ _ | reopenedByOwner _ _ _ =>
      rw [hst] at hApp; injection hApp with hp; injection hp with h1 _; rw [← h1]

theorem evalSystemicProposal_mem_of_ne_src
    {runs : List BranchRunState} {led : RepoLedger} {br : BranchRunState} {head : CommitSha}
    {d : ChangeDefect} {sm : SM1Record} {authors elimAuthors : List ActorId}
    {sm1s expSm1s : List SM1Record} {prop : PersistedClosureProposal} {isExp : Bool}
    {inst? : Option InstanceClosure} {res : SystemicEvalResult} {src : DefectSource}
    (hSrcNe : d.source ≠ src) (hSmSrc : sm.source = d.source)
    (hEval : evalSystemicProposal runs led br head d sm authors elimAuthors sm1s expSm1s prop isExp inst? = .ok res) :
    (∀ r' ∈ res.sm1s, r'.source = src → r' ∈ sm1s) ∧
    (∀ r' ∈ res.expirySm1s, r'.source = src → r' ∈ expSm1s) := by
  have hNe : ∀ r' : SM1Record, r'.source = src → sm.source ≠ r'.source :=
    fun r' hr heq => hSrcNe (hSmSrc.symm.trans (heq.trans hr))
  unfold evalSystemicProposal at hEval
  split at hEval
  · injection hEval with hEq; subst hEq; exact ⟨fun _ h _ => h, fun _ h _ => h⟩
  · cases hact : prop.systemicAction with
    | keepStanding =>
      rw [hact] at hEval; dsimp only at hEval; injection hEval with hEq; subst hEq
      unfold evalKeepStandingSystemic
      cases hst : sm.state with
      | ownerAcceptedRisk acc rat =>
        dsimp only
        cases validatePersistedAuthorityRecord led.ownership acc true (elimAuthors ++ authors).eraseDups false with
        | error _ => exact ⟨fun _ h _ => h, fun _ h _ => h⟩
        | ok _ =>
          cases sm.watermark with
          | none => exact ⟨fun _ h _ => h, fun _ h _ => h⟩
          | some wm =>
            by_cases hA : (wm.acknowledgedBy.actor == acc.actor) = true
            · simp only [hA, ↓reduceIte]
              cases validatePersistedAuthorityRecord led.ownership wm.acknowledgedBy true (elimAuthors ++ authors).eraseDups false <;>
                exact ⟨fun _ h _ => h, fun _ h _ => h⟩
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]; exact ⟨fun _ h _ => h, fun _ h _ => h⟩
      | eliminatedUpstream forms cert sha =>
        dsimp only
        have hExpLift : ∀ {b : Bool} {rec : SM1Record} (r' : SM1Record),
            r' ∈ (if b = true then upsertSM1 expSm1s rec else expSm1s) → rec.source = sm.source → r'.source = src → r' ∈ expSm1s := by
          intro b rec r' hm hrc hr
          cases b with
          | true => exact mem_upsertSM1_of_ne_src hm (hrc ▸ hNe r' hr)
          | false => exact hm
        cases validatePersistedAuthorityRecord led.ownership cert false elimAuthors true with
        | error _ =>
          exact ⟨fun r' hm hr => mem_upsertSM1_of_ne_src hm (hNe r' hr),
                 fun r' hm hr => hExpLift r' hm rfl hr⟩
        | ok _ =>
          dsimp only
          by_cases h1 : (!d.repairIntroduced && !sm.isChronicChurnActive && sm1CoversOccurrence sm d.attributedChanges) = true
          · simp only [h1, ↓reduceIte]; exact ⟨fun _ h _ => h, fun _ h _ => h⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (d.repairIntroduced || !sm1CoversOccurrence sm d.attributedChanges) = true
            · simp only [h2, ↓reduceIte]
              exact ⟨fun r' hm hr => mem_upsertSM1_of_ne_src hm (hNe r' hr),
                     fun r' hm hr => hExpLift r' hm rfl hr⟩
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ⟨fun _ h _ => h, fun _ h _ => h⟩
      | deferredActive bounds cert originOcc =>
        dsimp only
        by_cases h1 : (!d.repairIntroduced && occurrenceCoveredBy originOcc d.attributedChanges && !sm.hasRecurred && !sm.isChronicChurnActive) = true
        · simp only [h1, ↓reduceIte]
          cases validatePersistedAuthorityRecord led.ownership cert false (elimAuthors ++ authors).eraseDups false with
          | ok _ => exact ⟨fun _ h _ => h, fun _ h _ => h⟩
          | error _ => exact ⟨fun _ h _ => h, fun _ h _ => h⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun r' hm hr => mem_upsertSM1_of_ne_src hm (hNe r' hr),
                 fun r' hm hr => by
                   have hExpLift : ∀ {b : Bool} {rec : SM1Record},
                       r' ∈ (if b = true then upsertSM1 expSm1s rec else expSm1s) → rec.source = sm.source → r' ∈ expSm1s := by
                     intro b rec hm' hrc
                     cases b with
                     | true => exact mem_upsertSM1_of_ne_src hm' (hrc ▸ hNe r' hr)
                     | false => exact hm'
                   exact hExpLift hm rfl⟩
      | deferredExpired _ _ | eliminationFalsified _ _ | reopenedByOwner _ _ _ | defectDetected =>
        exact ⟨fun _ h _ => h, fun _ h _ => h⟩
    | proposeEliminatedUpstream forms sha =>
      rw [hact] at hEval; dsimp only at hEval; unfold evalProposeEliminatedSystemic at hEval
      by_cases hReq : (sm.requiresOwnerResolution && !isExp) = true
      · simp only [hReq, ↓reduceIte] at hEval; injection hEval with hEq; subst hEq; exact ⟨fun _ h _ => h, fun _ h _ => h⟩
      · simp only [hReq, Bool.false_eq_true, ↓reduceIte] at hEval
        cases hApp : sm1ApplyEliminatedUpstream sm d.attributedChanges d.repairIntroduced forms sha prop.certifierRecord prop.churnAck with
        | error _ => rw [hApp] at hEval; cases hEval
        | ok pair =>
          rcases pair with ⟨sm', sc⟩; rw [hApp] at hEval
          have hSm'Src := sm1ApplyEliminatedUpstream_src hApp
          dsimp only at hEval
          split at hEval
          · cases hEval
          · injection hEval with hEq; subst hEq
            exact ⟨fun r' hm hr => mem_upsertSM1_of_ne_src hm (fun heq => hNe r' hr (hSm'Src.symm.trans heq)), fun _ h _ => h⟩
    | proposeDeferredWithinBounds bounds =>
      rw [hact] at hEval; dsimp only at hEval; unfold evalProposeDeferredSystemic at hEval
      cases hApp : sm1ApplyDeferredWithinBounds sm d.attributedChanges d.repairIntroduced bounds prop.certifierRecord with
      | error err =>
        rw [hApp] at hEval
        cases err with
        | irreversibleDeferralExpiry _ | falsifiedEliminationCannotDefer _ | reopenedRiskCannotDefer _ | chronicChurnCannotDefer _ | recurrenceCannotDefer _ =>
          injection hEval with hEq; subst hEq; exact ⟨fun _ h _ => h, fun _ h _ => h⟩
        | _ => cases hEval
      | ok pair =>
        rcases pair with ⟨sm', sc⟩; rw [hApp] at hEval
        have hSm'Src := sm1ApplyDeferredWithinBounds_src hApp
        dsimp only at hEval
        split at hEval
        · cases hEval
        · injection hEval with hEq; subst hEq
          exact ⟨fun r' hm hr => mem_upsertSM1_of_ne_src hm (fun heq => hNe r' hr (hSm'Src.symm.trans heq)), fun _ h _ => h⟩
    | requestOwnerAcceptedRisk rat =>
      rw [hact] at hEval; dsimp only at hEval
      split at hEval
      · split at hEval
        · cases hEval
        · split at hEval
          · cases hEval
          · cases hApp : sm1ApplyOwnerAcceptedRisk sm prop.certifierRecord rat with
            | error _ => rw [hApp] at hEval; cases hEval
            | ok pair =>
              rcases pair with ⟨sm', sc⟩; rw [hApp] at hEval; injection hEval with hEq; subst hEq
              have hSm'Src := sm1ApplyOwnerAcceptedRisk_src hApp
              exact ⟨fun r' hm hr => mem_upsertSM1_of_ne_src hm (fun heq => hNe r' hr (hSm'Src.symm.trans heq)), fun _ h _ => h⟩
      · injection hEval with hEq; subst hEq; exact ⟨fun _ h _ => h, fun _ h _ => h⟩

theorem foldStagedProposals_mem_of_ne_src
    {runs : List BranchRunState} {led : RepoLedger} {br : BranchRunState} {head : CommitSha}
    {allowStale : Bool} {newIds : List DefectId}
    {ps : List PersistedClosureProposal} {acc acc' : StagedFoldAcc} {src : DefectSource}
    (hNoSrc : ∀ p ∈ ps, ∀ d ∈ acc.defs, d.defectId = p.defectId → d.source ≠ src)
    (hFold : foldStagedProposals runs led br head allowStale newIds acc ps = .ok acc') :
    (∀ r' ∈ acc'.sm1s, r'.source = src → r' ∈ acc.sm1s) ∧
    (∀ r' ∈ acc'.expSm1s, r'.source = src → r' ∈ acc.expSm1s) := by
  induction ps generalizing acc with
  | nil => injection hFold with hEq; subst hEq; exact ⟨fun _ h _ => h, fun _ h _ => h⟩
  | cons p rest ih =>
    unfold foldStagedProposals at hFold
    cases hEv : evaluateSingleProposal runs led br head acc.defs acc.sm1s acc.expSm1s p with
    | error e =>
      rw [hEv] at hFold
      cases allowStale with
      | false => cases hFold
      | true =>
        simp only [↓reduceIte] at hFold
        cases hSt : stagedEvalStaleReason? e with
        | none => rw [hSt] at hFold; cases hFold
        | some pr =>
          rw [hSt] at hFold; dsimp only at hFold
          exact ih (acc := { acc with parkReasons := acc.parkReasons ++ [pr], conflictingIds := acc.conflictingIds ++ [p.defectId] })
            (fun q hq => hNoSrc q (List.mem_cons_of_mem _ hq)) hFold
    | ok res =>
      rw [hEv] at hFold
      have hStep : (∀ r' ∈ res.sm1s, r'.source = src → r' ∈ acc.sm1s) ∧
          (∀ r' ∈ res.expirySm1s, r'.source = src → r' ∈ acc.expSm1s) ∧
          (∀ d' ∈ res.defects, ∃ d0 ∈ acc.defs, d'.defectId = d0.defectId ∧ d'.source = d0.source) := by
        unfold evaluateSingleProposal at hEv
        cases hfd : acc.defs.find? (fun x => x.defectId == p.defectId) with
        | none => rw [hfd] at hEv; cases hEv
        | some d =>
          rw [hfd] at hEv; dsimp only at hEv
          have hdMem := List.mem_of_find?_eq_some hfd
          have hdId : d.defectId = p.defectId := beq_iff_eq.mp (List.find?_some (p := fun x : ChangeDefect => x.defectId == p.defectId) hfd)
          have hNoD : d.source ≠ src := hNoSrc p List.mem_cons_self d hdMem hdId
          split at hEv
          · cases hEv
          · cases hfsm : findSM1? acc.sm1s d.source with
            | none => rw [hfsm] at hEv; cases hEv
            | some sm =>
              rw [hfsm] at hEv; dsimp only at hEv
              have hSmSrc : sm.source = d.source :=
                beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == d.source) hfsm)
              cases hInst : evalInstanceProposal led head d (activeAuthorsForOccurrence led br d.attributedChanges) p
                  (p.certifierRecord.wasOwnerAuthority && p.certifierRecord.origin == .explicitInteractive) with
              | error _ => rw [hInst] at hEv; cases hEv
              | ok instRes =>
                rw [hInst] at hEv; dsimp only at hEv
                cases hSys : evalSystemicProposal runs led br head d sm
                    (activeAuthorsForOccurrence led br d.attributedChanges)
                    (activeAuthorsForSourceAcrossRuns runs led br acc.defs d.source)
                    acc.sm1s acc.expSm1s p
                    (p.certifierRecord.wasOwnerAuthority && p.certifierRecord.origin == .explicitInteractive)
                    instRes.instClosure? with
                | error _ => rw [hSys] at hEv; cases hEv
                | ok sysRes =>
                  rw [hSys] at hEv; injection hEv with hEq; subst hEq
                  obtain ⟨hs1, hs2⟩ := evalSystemicProposal_mem_of_ne_src hNoD hSmSrc hSys
                  refine ⟨hs1, hs2, fun d' hd' => ?_⟩
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd'
                  by_cases hxd : (x.defectId == d.defectId) = true
                  · simp only [hxd, ↓reduceIte]; exact ⟨d, hdMem, rfl, rfl⟩
                  · simp only [hxd, Bool.false_eq_true, ↓reduceIte]; exact ⟨x, hx, rfl, rfl⟩
      have hNoRest : ∀ q ∈ rest, ∀ d' ∈ res.defects, d'.defectId = q.defectId → d'.source ≠ src := by
        intro q hq d' hd' hqid
        obtain ⟨d0, hd0, hid0, hsrc0⟩ := hStep.2.2 d' hd'
        rw [hsrc0]; exact hNoSrc q (List.mem_cons_of_mem _ hq) d0 hd0 (hid0.symm.trans hqid)
      obtain ⟨h1, h2⟩ := ih hNoRest hFold
      exact ⟨fun r' hm hr => hStep.1 r' (h1 r' hm hr) hr, fun r' hm hr => hStep.2.1 r' (h2 r' hm hr) hr⟩

theorem enterSweepStep_sm1_mem_of_ne_src
    {runs : List BranchRunState} {led led' : RepoLedger} {br br' : BranchRunState}
    {nextSeq nowMs : Nat} {rem : List CheckStep} {head : CommitSha}
    {cmds : List EffectCommand} {src : DefectSource}
    (hNoSrc : ∀ p ∈ br.stagedClosures, ∀ d ∈ br.defects, d.defectId = p.defectId → d.source ≠ src)
    (hEnt : enterSweepStep runs led nextSeq br rem head nowMs = .ok (led', br', cmds)) :
    ∀ r' ∈ led'.sm1, r'.source = src → r' ∈ led.sm1 := by
  unfold enterSweepStep at hEnt; dsimp only at hEnt
  cases hNx : nextSweepStep? (normalizeCheckSteps rem) with
  | some st =>
    rw [hNx] at hEnt
    cases st with
    | rebase =>
      dsimp only at hEnt
      cases hPol : br.policy with
      | none => rw [hPol] at hEnt; cases hEnt
      | some pol => rw [hPol] at hEnt; injection hEnt with h; injection h with h1 _; rw [← h1]; exact fun _ hm _ => hm
    | review | document | verify | lint =>
      dsimp only at hEnt
      cases hCmd : checkStepCommands br _ head with
      | error _ => rw [hCmd] at hEnt; cases hEnt
      | ok _ => rw [hCmd] at hEnt; injection hEnt with h; injection h with h1 _; rw [← h1]; exact fun _ hm _ => hm
  | none =>
    rw [hNx] at hEnt; dsimp only at hEnt
    cases hCom : commitStagedClosures runs led br head with
    | error _ => rw [hCom] at hEnt; cases hEnt
    | ok out =>
      rw [hCom] at hEnt
      cases out with
      | needsRepair _ | needsVerifyUpstream _ _ _ _ _ =>
        injection hEnt with h; injection h with h1 _; rw [← h1]; exact fun _ hm _ => hm
      | committed ledC brC prs =>
        have hLedEq : led' = ledC := by
          dsimp only at hEnt
          cases hUnr : NonEmptyList.ofList? (prs ++ collectUnresolvedParkingReasons ledC.sm1 brC.defects).eraseDups with
          | some _ => rw [hUnr] at hEnt; injection hEnt with h; injection h with h1 _; exact h1.symm
          | none => rw [hUnr] at hEnt; injection hEnt with h; injection h with h1 _; exact h1.symm
        rw [hLedEq]
        unfold commitStagedClosures at hCom
        cases hEmp : br.stagedClosures.isEmpty with
        | true => simp only [hEmp, ↓reduceIte] at hCom; injection hCom with h; injection h with h1 _; rw [← h1]; exact fun _ hm _ => hm
        | false =>
          simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hCom
          cases hFold : foldStagedProposals runs led br head true [] (initStagedFoldAcc led br) (orderProposalsForEval br.stagedClosures) with
          | error _ => rw [hFold] at hCom; cases hCom
          | ok acc =>
            rw [hFold] at hCom; dsimp only at hCom
            obtain ⟨hSm1, hExp⟩ := foldStagedProposals_mem_of_ne_src
              (fun p hp => hNoSrc p ((orderProposalsForEval_mem_iff _ _).mp hp)) hFold
            by_cases hPk : (!acc.parkReasons.isEmpty) = true
            · simp only [hPk, ↓reduceIte] at hCom; injection hCom with h; injection h with h1 _; rw [← h1]; exact hExp
            · simp only [hPk, Bool.false_eq_true, ↓reduceIte] at hCom
              cases hRep : NonEmptyList.ofList? (acc.repairDefectIds.map ParkingReason.missingTwoPartClosure).eraseDups with
              | some _ => rw [hRep] at hCom; cases hCom
              | none =>
                rw [hRep] at hCom
                cases hUnv : acc.firstUnverified? with
                | some _ => rw [hUnv] at hCom; cases hCom
                | none =>
                  rw [hUnv] at hCom; dsimp only at hCom
                  by_cases hPU : (!(collectUnresolvedParkingReasons acc.sm1s acc.defs).isEmpty) = true
                  · simp only [hPU, ↓reduceIte] at hCom; injection hCom with h; injection h with h1 _; rw [← h1]; exact hExp
                  · simp only [hPU, Bool.false_eq_true, ↓reduceIte] at hCom; injection hCom with h; injection h with h1 _; rw [← h1]; exact hSm1

theorem dispatchResumeRepair_sm1_eq
    {s : KernelState} {led led' : RepoLedger} {br br' : BranchRunState}
    {nextSeq nowMs : Nat} {headSha : CommitSha} {normRem : List CheckStep}
    {enf : Bool} {acc : StagedFoldAcc} {cmds : List EffectCommand}
    (hDisp : dispatchResumeRepair s led nextSeq br headSha normRem nowMs enf acc = .ok (led', br', cmds)) :
    led'.sm1 = led.sm1 := by
  have hEmitSm1 : ∀ brB st fx, emitRepairCommitEffect led nextSeq brB st fx headSha CheckStep.allCore nowMs = .ok (led', br', cmds) →
      led'.sm1 = led.sm1 := by
    intro brB st fx hEm
    unfold emitRepairCommitEffect at hEm; dsimp only at hEm
    cases hPolE : brB.policy with
    | none => rw [hPolE] at hEm; cases hEm
    | some polE =>
      rw [hPolE] at hEm; dsimp only at hEm
      cases hCust : requireCleanPipelineCustody brB with
      | error _ => rw [hCust] at hEm; cases hEm
      | ok wtId =>
        rw [hCust] at hEm; dsimp only at hEm
        cases hNeut : resolveStepNeutralization polE (.fixerRepair st fx) wtId with
        | error _ => rw [hNeut] at hEm; cases hEm
        | ok _ =>
          rw [hNeut] at hEm; injection hEm with h; injection h with h1 _; rw [← h1]
          unfold recordFixerOnRun; dsimp only; exact recordFixerOnChanges_sm1 led fx brB.changes
  unfold dispatchResumeRepair at hDisp
  cases hPol : br.policy with
  | none => rw [hPol] at hDisp; cases hDisp
  | some pol =>
    rw [hPol] at hDisp; dsimp only at hDisp
    cases hRS : inferRepairStep normRem <;> rw [hRS] at hDisp <;> dsimp only at hDisp
    all_goals
      split at hDisp
      · injection hDisp with h; injection h with h1 _; rw [← h1]
      · split at hDisp
        · injection hDisp with h; injection h with h1 _; rw [← h1]
        · split at hDisp
          · injection hDisp with h; injection h with h1 _; rw [← h1]
          · cases hFx : acc.firstFixer? with
            | none => rw [hFx] at hDisp; injection hDisp with h; injection h with h1 _; rw [← h1]
            | some fx =>
              rw [hFx] at hDisp; dsimp only at hDisp
              cases hComp : validateActorsCompatibleWithExistingCertifiers
                  { s with ledger := led, branchRuns := upsertBranchRun s.branchRuns br }
                  (br.changes.map (·.changeId)) [fx] (some (br, br.stagedClosures)) with
              | error err =>
                rw [hComp] at hDisp
                cases err with
                | authorityRejected de =>
                  cases de with
                  | authorFixerConflict _ => injection hDisp with h; injection h with h1 _; rw [← h1]
                  | _ => cases hDisp
                | _ => cases hDisp
              | ok _ => rw [hComp] at hDisp; exact hEmitSm1 _ _ fx hDisp

theorem resumeAfterTwoPartUpdate_sm1_mem_of_ne_src
    {s : KernelState} {led led' : RepoLedger} {br br' : BranchRunState}
    {nextSeq nowMs : Nat} {headSha : CommitSha} {rem : List CheckStep}
    {pres : List ParkingReason} {enf swept : Bool} {cmds : List EffectCommand} {src : DefectSource}
    (hNoSrc : ∀ p ∈ br.stagedClosures, ∀ d ∈ br.defects, d.defectId = p.defectId → d.source ≠ src)
    (hRes : resumeAfterTwoPartUpdate s led nextSeq br headSha rem nowMs pres enf swept = .ok (led', br', cmds)) :
    ∀ r' ∈ led'.sm1, r'.source = src → r' ∈ led.sm1 := by
  unfold resumeAfterTwoPartUpdate at hRes
  cases hEmp : br.stagedClosures.isEmpty with
  | true =>
    simp only [hEmp, ↓reduceIte] at hRes
    cases hUnr : NonEmptyList.ofList? (pres ++ collectUnresolvedParkingReasons led.sm1 br.defects).eraseDups with
    | some rs => rw [hUnr] at hRes; injection hRes with h; injection h with h1 _; rw [← h1]; exact fun _ hm _ => hm
    | none => rw [hUnr] at hRes; exact enterSweepStep_sm1_mem_of_ne_src hNoSrc hRes
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hRes
    cases hFold : foldStagedProposals s.branchRuns led br headSha true [] (initStagedFoldAcc led br) (orderProposalsForEval br.stagedClosures) with
    | error _ => rw [hFold] at hRes; cases hRes
    | ok acc =>
      rw [hFold] at hRes; dsimp only at hRes
      obtain ⟨_, hExp⟩ := foldStagedProposals_mem_of_ne_src
        (fun p hp => hNoSrc p ((orderProposalsForEval_mem_iff _ _).mp hp)) hFold
      cases hUnr : NonEmptyList.ofList? (pres ++ acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups with
      | some _ => rw [hUnr] at hRes; injection hRes with h; injection h with h1 _; rw [← h1]; exact hExp
      | none =>
        rw [hUnr] at hRes
        cases hUnv : acc.firstUnverified? with
        | some _ => rw [hUnv] at hRes; injection hRes with h; injection h with h1 _; rw [← h1]; exact fun _ hm _ => hm
        | none =>
          rw [hUnv] at hRes; dsimp only at hRes
          by_cases hRep : (!acc.repairDefectIds.isEmpty) = true
          · simp only [hRep, ↓reduceIte] at hRes
            have hEq := dispatchResumeRepair_sm1_eq hRes
            rw [hEq]; exact fun _ hm _ => hm
          · simp only [hRep, Bool.false_eq_true, ↓reduceIte] at hRes
            exact enterSweepStep_sm1_mem_of_ne_src hNoSrc hRes

private theorem dispatchResumeRepair_upsert_self
    (s : KernelState) (led : RepoLedger) (nextSeq : Nat) (br : BranchRunState)
    (headSha : CommitSha) (normRem : List CheckStep) (nowMs : Nat)
    (enf : Bool) (acc : StagedFoldAcc) :
    dispatchResumeRepair s led nextSeq br headSha normRem nowMs enf acc =
    dispatchResumeRepair { s with ledger := led, branchRuns := upsertBranchRun s.branchRuns br }
      led nextSeq br headSha normRem nowMs enf acc := by
  unfold dispatchResumeRepair
  simp only [upsertBranchRun_idem s.branchRuns br br rfl]

theorem resumeAfterTwoPartUpdate_upsert_self_eq_for_src
    {s : KernelState} {led : RepoLedger} {br0 br : BranchRunState}
    {nextSeq nowMs : Nat} {headSha : CommitSha} {rem : List CheckStep}
    {pres : List ParkingReason} {enf swept : Bool}
    (hbr0 : br0 ∈ s.branchRuns) (hNd : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : br.branch.branch = br0.branch.branch) (hrid : br.runId = br0.runId)
    (hTerm : br.phase.isTerminal = br0.phase.isTerminal)
    (hDefNd : (br.defects.map (·.defectId)).Nodup)
    (hDefEqForPs : ∀ p ∈ br.stagedClosures, ∀ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d →
      (br.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
      (br0.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)))
    (hAuthEq : ∀ occ, lookupLedgerAuthors led occ (br.changes ++ br.ejectedChanges) =
      lookupLedgerAuthors led occ (br0.changes ++ br0.ejectedChanges)) :
    resumeAfterTwoPartUpdate s led nextSeq br headSha rem nowMs pres enf swept =
    resumeAfterTwoPartUpdate { s with ledger := led, branchRuns := upsertBranchRun s.branchRuns br }
      led nextSeq br headSha rem nowMs pres enf swept := by
  unfold resumeAfterTwoPartUpdate
  by_cases hEmp : br.stagedClosures.isEmpty = true
  · simp only [hEmp, ↓reduceIte]
    cases NonEmptyList.ofList? (pres ++ collectUnresolvedParkingReasons led.sm1 br.defects).eraseDups with
    | some _ => rfl
    | none => exact enterSweepStep_empty_staged_runs_irrel (List.isEmpty_iff.mp hEmp)
  · simp only [hEmp]
    have hFold := foldStagedProposals_upsert_self_eq_for_src hbr0 hNd hbb hrid hTerm hDefNd
      (sweptHead := headSha) (allowStale := true) (newPropIds := []) (acc := initStagedFoldAcc led br) rfl
      (fun p hp => hDefEqForPs p ((orderProposalsForEval_mem_iff _ _).mp hp)) hAuthEq
    rw [hFold]
    cases foldStagedProposals (upsertBranchRun s.branchRuns br) led br headSha true [] (initStagedFoldAcc led br)
        (orderProposalsForEval br.stagedClosures) with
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
          by_cases hRep : (!acc.repairDefectIds.isEmpty) = true
          · simp only [hRep, ↓reduceIte]
            exact dispatchResumeRepair_upsert_self s led nextSeq br headSha (normalizeCheckSteps rem) nowMs enf acc
          · simp only [hRep]
            exact enterSweepStep_upsert_self_eq_for_src hbr0 hNd hbb hrid hTerm hDefNd hDefEqForPs hAuthEq

theorem handleAcceptSystemicRisk_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {ownerRec : PersistedAuthorityRecord} {src : DefectSource}
    {rat : NonVacuousRationale} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleAcceptSystemicRisk s nowMs (s.seqNo + 1) br ownerRec src rat = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleAcceptSystemicRisk at hStep
  have hBrVal := hInv.branchRunsValid br hbr
  cases hPh : br.phase with
  | parkedForOwner rs tgt =>
    cases tgt with
    | resumeTwoPartClosure headSha rem =>
      rw [hPh] at hStep; dsimp only at hStep
      cases hReqA : requireActiveAuthorsForSource s.ledger br src with
      | error _ => rw [hReqA] at hStep; cases hStep
      | ok authorsForSrc =>
        rw [hReqA] at hStep; dsimp only at hStep
        cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true authorsForSrc false with
        | error _ => rw [hAuth] at hStep; cases hStep
        | ok uAuth =>
          cases uAuth; rw [hAuth] at hStep; dsimp only at hStep
          cases hFind : findSM1? s.ledger.sm1 src with
          | none => rw [hFind] at hStep; cases hStep
          | some sm =>
            rw [hFind] at hStep; dsimp only at hStep
            cases hCross : validateOwnerAcceptedRiskCrossBranch s.branchRuns s.ledger src authorsForSrc ownerRec sm with
            | error _ => rw [hCross] at hStep; cases hStep
            | ok uCross =>
              cases uCross; rw [hCross] at hStep; dsimp only at hStep
              cases hApp : sm1ApplyOwnerAcceptedRisk sm ownerRec rat with
              | error _ => rw [hApp] at hStep; cases hStep
              | ok appRes =>
                rcases appRes with ⟨sm', sc⟩
                rw [hApp] at hStep; dsimp only at hStep
                have hsmMem := List.mem_of_find?_eq_some hFind
                have hsmSrc : sm.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hFind)
                have hAuthDef : ∀ d ∈ br.defects, d.source = src →
                    ∀ a ∈ lookupLedgerAuthors s.ledger d.attributedChanges (br.changes ++ br.ejectedChanges),
                    a ∈ authorsForSrc := by
                  unfold requireActiveAuthorsForSource at hReqA
                  let md := br.defects.filter (fun d => d.source == src)
                  change (if md.isEmpty then _ else _) = _ at hReqA
                  cases hE : md.isEmpty with
                  | true => simp only [hE, ↓reduceIte] at hReqA; cases hReqA
                  | false =>
                    simp only [hE, Bool.false_eq_true, ↓reduceIte] at hReqA
                    injection hReqA with hAeq; subst hAeq
                    intro d hd hds a ha
                    rw [mem_eraseDups_iff]
                    exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hd, beq_iff_eq.mpr hds⟩, ha⟩
                obtain ⟨hCrossDef, hCrossPrior, hCrossWm⟩ := validateOwnerAcceptedRiskCrossBranch_extract hCross
                have hAppSpec : sc = .ownerAcceptedRisk src ownerRec rat ∧
                    sm'.source = sm.source ∧ sm'.seenOccurrences = sm.seenOccurrences ∧
                    sm'.repairIntroducedCount = sm.repairIntroducedCount ∧
                    ((∃ priorAcc priorRat, sm.state = .ownerAcceptedRisk priorAcc priorRat ∧ sm' = sm) ∨
                      (sm'.state = .ownerAcceptedRisk ownerRec rat ∧
                        sm'.watermark = some ⟨sm.source, sm.totalDistinctOccurrences, ownerRec, rat⟩)) := by
                  unfold sm1ApplyOwnerAcceptedRisk at hApp
                  split at hApp
                  · cases hApp
                  · cases hst : sm.state with
                    | eliminatedUpstream _ _ _ => rw [hst] at hApp; cases hApp
                    | ownerAcceptedRisk pa pr =>
                      rw [hst] at hApp; injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                      exact ⟨by rw [hsmSrc], rfl, rfl, rfl, .inl ⟨pa, pr, rfl, rfl⟩⟩
                    | defectDetected | deferredActive _ _ _ | deferredExpired _ _ | eliminationFalsified _ _ | reopenedByOwner _ _ _ =>
                      rw [hst] at hApp; injection hApp with hp; injection hp with h1 h2; subst h1; subst h2
                      exact ⟨by rw [hsmSrc], rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
                obtain ⟨hScEq, hSm'Src, hSm'Seen, hSm'Rep, hSm'Cases⟩ := hAppSpec
                let updD : ChangeDefect → ChangeDefect := fun d => if d.source == src then { d with systemicClosure := some sc } else d
                let defects' := br.defects.map updD
                let staged' := pruneStagedForSource br.defects br.stagedClosures src
                let led1 : RepoLedger := { s.ledger with sm1 := upsertSM1 s.ledger.sm1 sm' }
                let br1 : BranchRunState := { br with defects := defects', stagedClosures := staged' }
                let s1 : KernelState := { s with ledger := led1, branchRuns := upsertBranchRun s.branchRuns br1 }
                have hUpdDCore : ∀ d : ChangeDefect,
                    (updD d).defectId = d.defectId ∧ (updD d).source = d.source ∧
                    (updD d).attributedChanges = d.attributedChanges ∧ (updD d).instanceClosure = d.instanceClosure := by
                  intro d; dsimp only [updD]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
                have hUpSM1Map : upsertSM1 s.ledger.sm1 sm' = s.ledger.sm1.map (fun r => if r.source == sm'.source then sm' else r) := by
                  unfold upsertSM1
                  have hany : s.ledger.sm1.any (fun r => r.source == sm'.source) = true :=
                    List.any_eq_true.mpr ⟨sm, hsmMem, by rw [hSm'Src]; exact beq_self_eq_true _⟩
                  simp only [hany, ↓reduceIte]
                have hSM1MapCore : ∀ r ∈ s.ledger.sm1,
                    (if r.source == sm'.source then sm' else r).source = r.source ∧
                    (if r.source == sm'.source then sm' else r).seenOccurrences = r.seenOccurrences := by
                  intro r hr
                  by_cases h : (r.source == sm'.source) = true
                  · have hrEq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr hsmMem ((beq_iff_eq.mp h).trans hSm'Src)
                    subst hrEq; simp only [h, ↓reduceIte]; exact ⟨hSm'Src, hSm'Seen⟩
                  · simp [h]
                have hDefAuthNe : ∀ src0 pred, src0 ≠ src →
                    defectsAuthorsForSource (takeSnapshot s1) s1.ledger src0 pred =
                    defectsAuthorsForSource (takeSnapshot s) s.ledger src0 pred := by
                  intro src0 pred hne
                  unfold defectsAuthorsForSource takeSnapshot; dsimp only [s1, led1]
                  rw [upsertBranchRun_replace_map hbr (br' := br1) rfl]
                  apply congrArg List.eraseDups; refine congr (congrArg List.append ?_) ?_
                  · simp only [lookupLedgerAuthors]
                  · rw [List.flatMap_map]
                    apply congrArg List.flatten; apply List.map_congr_left; intro x hx
                    by_cases hxb : (x.branch.branch == br.branch.branch) = true
                    · have hxEq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp hxb); subst hxEq
                      simp only [beq_self_eq_true, ↓reduceIte, br1, defects']
                      rw [List.filter_map, List.flatMap_map]
                      simp only [Function.comp_def]
                      have hFilt : (fun d : ChangeDefect => (updD d).source == src0 && pred (updD d)) =
                          (fun d : ChangeDefect => d.source == src0 && pred d) := by
                        funext d
                        by_cases hds : (d.source == src0) = true
                        · have hNotSrc : (d.source == src) = false := beq_false_of_ne (fun heq => hne ((beq_iff_eq.mp hds).symm.trans heq))
                          simp only [updD, hNotSrc, Bool.false_eq_true, ↓reduceIte]
                        · simp only [(hUpdDCore d).2.1, hds, Bool.false_and]
                      rw [hFilt]; congr 1; funext d; simp only [(hUpdDCore d).2.2.1, lookupLedgerAuthors]
                    · simp only [hxb, Bool.false_eq_true, ↓reduceIte, lookupLedgerAuthors]
                have hElimEq : ∀ src0,
                    eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src0 =
                    eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src0 := by
                  intro src0
                  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
                  dsimp only [s1, led1]
                  rw [hUpSM1Map]
                  have hFindMap : (s.ledger.sm1.map fun r => if r.source == sm'.source then sm' else r).find? (fun r => r.source == src0) =
                      (s.ledger.sm1.find? (fun r => r.source == src0)).map (fun r => if r.source == sm'.source then sm' else r) :=
                    findSM1?_map_same_src (fun r hr => (hSM1MapCore r hr).1)
                  rw [hFindMap, upsertBranchRun_replace_map hbr (br' := br1) rfl, List.filter_map, List.flatMap_map]
                  simp only [Function.comp_def]
                  have hBr1Nt : (!br1.phase.isTerminal) = true := by dsimp only [br1]; rw [hPh]; rfl
                  have hBrNt : (!br.phase.isTerminal) = true := by rw [hPh]; rfl
                  have hGo : ∀ (xs : List BranchRunState),
                      (∀ x ∈ xs, (x.branch.branch == br.branch.branch) = true → x = br) →
                      (xs.filter fun x => !(if x.branch.branch == br.branch.branch then br1 else x).phase.isTerminal).flatMap
                        (fun x => ((if x.branch.branch == br.branch.branch then br1 else x).defects.filter fun d => d.source == src0).flatMap fun d =>
                          lookupLedgerAuthors { s.ledger with sm1 := s.ledger.sm1.map fun r => if r.source == sm'.source then sm' else r }
                            d.attributedChanges ((if x.branch.branch == br.branch.branch then br1 else x).changes ++
                            (if x.branch.branch == br.branch.branch then br1 else x).ejectedChanges)) =
                      (xs.filter fun x => !x.phase.isTerminal).flatMap
                        (fun x => (x.defects.filter fun d => d.source == src0).flatMap fun d =>
                          lookupLedgerAuthors s.ledger d.attributedChanges (x.changes ++ x.ejectedChanges)) := by
                    intro xs
                    induction xs with
                    | nil => intro _; rfl
                    | cons x tl ih =>
                      intro hu; simp only [List.filter_cons]
                      by_cases hxb : (x.branch.branch == br.branch.branch) = true
                      · have hx := hu x List.mem_cons_self hxb; subst hx
                        simp only [beq_self_eq_true, ↓reduceIte, hBr1Nt, hBrNt, List.flatMap_cons]
                        congr 1
                        · dsimp only [br1, defects']; rw [List.filter_map, List.flatMap_map]
                          simp only [Function.comp_def]
                          have hFD : (fun d : ChangeDefect => (updD d).source == src0) = (fun d => d.source == src0) := by
                            funext d; rw [(hUpdDCore d).2.1]
                          rw [hFD]; congr 1; funext d; simp only [(hUpdDCore d).2.2.1, lookupLedgerAuthors]
                        · exact ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
                      · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
                        cases ht : (!x.phase.isTerminal) with
                        | true =>
                          simp only [↓reduceIte, List.flatMap_cons, hxb, Bool.false_eq_true]
                          rw [ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))]
                          apply congrArg (· ++ _); rfl
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          exact ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
                  rw [hGo s.branchRuns (fun x hx hxb => mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp hxb))]
                  cases hf : s.ledger.sm1.find? (fun r => r.source == src0) with
                  | none => simp only [Option.map_none, lookupLedgerAuthors]
                  | some r =>
                    have hr := List.mem_of_find?_eq_some hf
                    simp only [Option.map_some, (hSM1MapCore r hr).2, lookupLedgerAuthors]
                have hSm1AnyLift : ∀ src0, s.ledger.sm1.any (fun r => r.source == src0) = true →
                    led1.sm1.any (fun r => r.source == src0) = true := by
                  intro src0 h
                  obtain ⟨r, hr, hrs⟩ := List.any_eq_true.mp h
                  dsimp only [led1]; rw [hUpSM1Map]
                  exact List.any_eq_true.mpr ⟨if r.source == sm'.source then sm' else r,
                    List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [(hSM1MapCore r hr).1]; exact hrs⟩
                have hDefAuthSrcSub : ∀ (pred : ChangeDefect → Bool) (a : ActorId),
                    a ∈ defectsAuthorsForSource (takeSnapshot s1) led1 src pred →
                    a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred ∨
                    (∃ d ∈ br.defects, d.source = src ∧ pred { d with systemicClosure := some sc } = true ∧ a ∈ authorsForSrc) := by
                  intro pred a ha
                  unfold defectsAuthorsForSource takeSnapshot at ha ⊢
                  dsimp only [s1, led1] at ha
                  rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
                  rcases ha with hEj | hBr
                  · exact .inl (.inl hEj)
                  · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
                    obtain ⟨d', hd'F, haD⟩ := List.mem_flatMap.mp hdB
                    rw [List.mem_filter, Bool.and_eq_true] at hd'F
                    rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
                    · obtain ⟨d, hdIn, rfl⟩ := List.mem_map.mp hd'F.1
                      have hds : d.source = src := (hUpdDCore d).2.1 ▸ beq_iff_eq.mp hd'F.2.1
                      rw [(hUpdDCore d).2.2.1] at haD
                      have hUpdEq : updD d = { d with systemicClosure := some sc } := by simp [updD, hds]
                      rw [hUpdEq] at hd'F
                      exact .inr ⟨d, hdIn, hds, hd'F.2.2, hAuthDef d hdIn hds a haD⟩
                    · exact .inl (.inr (List.mem_flatMap.mpr ⟨b, hbOld, List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨hd'F.1, (Bool.and_eq_true _ _).mpr hd'F.2⟩, haD⟩⟩))
                have hOwnerDefSub : ∀ (pred : ChangeDefect → Bool) (a : ActorId),
                    (∀ d, pred d = true → (match d.systemicClosure with
                      | some (.ownerAcceptedRisk _ acc _) => acc.actor == ownerRec.actor
                      | some (.eliminatedUpstream _ _ cert _) => cert.actor == ownerRec.actor
                      | _ => false) = true) →
                    a ∈ defectsAuthorsForSource (takeSnapshot s1) led1 src pred →
                    a ∈ defectsAuthorsForSourceInRuns s.branchRuns s.ledger src (fun x =>
                      match x.systemicClosure with
                      | some (.ownerAcceptedRisk _ acc _) => acc.actor == ownerRec.actor
                      | some (.eliminatedUpstream _ _ cert _) => cert.actor == ownerRec.actor
                      | _ => false) ∨ a ∈ authorsForSrc := by
                  intro pred a hImp ha
                  rcases hDefAuthSrcSub pred a ha with hOld | ⟨_, _, _, _, hInA⟩
                  · left
                    unfold defectsAuthorsForSource takeSnapshot at hOld
                    unfold defectsAuthorsForSourceInRuns
                    rw [mem_eraseDups_iff, List.mem_append] at hOld ⊢
                    rcases hOld with hEj | hBr
                    · left
                      obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hEj
                      rw [List.mem_filter, Bool.and_eq_true] at hdF
                      exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdF.1, (Bool.and_eq_true _ _).mpr ⟨hdF.2.1, hImp d hdF.2.2⟩⟩, haD⟩
                    · right
                      obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
                      obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hdB
                      rw [List.mem_filter, Bool.and_eq_true] at hdF
                      exact List.mem_flatMap.mpr ⟨b, hbIn, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdF.1, (Bool.and_eq_true _ _).mpr ⟨hdF.2.1, hImp d hdF.2.2⟩⟩, haD⟩⟩
                  · exact .inr hInA
                have hElimSm : eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) led1 src (some sm') =
                    eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src (some sm) := by
                  have hf1 : s1.ledger.sm1.find? (fun x => x.source == src) = some sm' := by
                    dsimp only [s1, led1]; rw [hUpSM1Map]
                    have hFM := findSM1?_map_same_src (src := src) (fun x hx => (hSM1MapCore x hx).1)
                    unfold findSM1? at hFM hFind; rw [hFM, hFind]
                    simp only [Option.map_some, hSm'Src, beq_self_eq_true, ↓reduceIte]
                  calc eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) led1 src (some sm')
                    _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src := by rw [hf1]
                    _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := hElimEq src
                    _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src (some sm) := by
                      unfold findSM1? at hFind; rw [hFind]
                have hElimSubSrcWide : ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src (some sm),
                    a ∈ sourceWideAuthorsInRuns s.branchRuns s.ledger src sm := by
                  intro a ha
                  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
                  unfold sourceWideAuthorsInRuns
                  rw [mem_eraseDups_iff, List.mem_append] at ha
                  rw [mem_eraseDups_iff, List.mem_append, List.mem_append]
                  rcases ha with hAE | hS
                  · rw [mem_eraseDups_iff, List.mem_append] at hAE
                    exact .inl hAE
                  · exact .inr hS
                have hOwnerRecVsa : ∀ pred field,
                    (∀ d, pred d = true → (match d.systemicClosure with
                      | some (.ownerAcceptedRisk _ acc _) => acc.actor == ownerRec.actor
                      | some (.eliminatedUpstream _ _ cert _) => cert.actor == ownerRec.actor
                      | _ => false) = true) →
                    validateSnapshotAuthority led1.ownership ownerRec true
                      (eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) led1 src (some sm') ++
                        defectsAuthorsForSource (takeSnapshot s1) led1 src pred).eraseDups false field = .ok () := by
                  intro pred _ hImp
                  refine vsa_union (vsa_of_vpar hCrossDef) (vsa_of_vpar hAuth) (fun a ha => ?_)
                  rw [mem_eraseDups_iff, List.mem_append] at ha
                  rcases ha with hE | hD
                  · left; rw [mem_eraseDups_iff, List.mem_append]
                    exact .inl (hElimSubSrcWide a (hElimSm ▸ hE))
                  · rcases hOwnerDefSub pred a hImp hD with hOld | hInA
                    · left; rw [mem_eraseDups_iff, List.mem_append]; exact .inr hOld
                    · exact .inr hInA
                have hSm1FindLift : ∀ src0 sm2, led1.sm1.find? (fun r => r.source == src0) = some sm2 →
                    sm2.state ≠ .defectDetected ∨
                    ∃ sm1, s.ledger.sm1.find? (fun r => r.source == src0) = some sm1 ∧ sm1.state = sm2.state := by
                  intro src0 sm2 hf2
                  dsimp only [led1] at hf2; rw [hUpSM1Map] at hf2
                  have hFM := findSM1?_map_same_src (sm1s := s.ledger.sm1) (f := fun r => if r.source == sm'.source then sm' else r) (src := src0) (fun r hr => (hSM1MapCore r hr).1)
                  unfold findSM1? at hFM; rw [hFM] at hf2
                  cases hf1 : s.ledger.sm1.find? (fun r => r.source == src0) with
                  | none => rw [hf1] at hf2; cases hf2
                  | some r1 =>
                    rw [hf1] at hf2; injection hf2 with hEq; subst hEq
                    by_cases hEqS : (r1.source == sm'.source) = true
                    · simp only [hEqS, ↓reduceIte]
                      rcases hSm'Cases with ⟨pa, pr, hSt, hEqSm⟩ | ⟨hSt', _⟩
                      · left; rw [hEqSm, hSt]; intro h; cases h
                      · left; rw [hSt']; intro h; cases h
                    · simp only [hEqS, Bool.false_eq_true, ↓reduceIte]; exact .inr ⟨r1, rfl, rfl⟩
                have hDefIdEq : defects'.map (·.defectId) = br.defects.map (·.defectId) := by
                  dsimp only [defects']; rw [List.map_map]
                  apply List.map_congr_left; intro x _; exact (hUpdDCore x).1
                have hCore1 : CoreInv ownership s1 :=
                  { repoEq := hInv.repoEq, ownershipEq := hInv.ownershipEq,
                    branchNamesNodup := by
                      dsimp only [s1]; rw [upsertBranchRun_replace_map hbr (br' := br1) rfl, List.map_map]
                      have hEq : s.branchRuns.map ((·.branch.branch) ∘ fun x => if x.branch.branch == br.branch.branch then br1 else x) =
                          s.branchRuns.map (·.branch.branch) := by
                        apply List.map_congr_left; intro x _; dsimp only [Function.comp_def]
                        by_cases h : (x.branch.branch == br.branch.branch) = true
                        · simp only [h, ↓reduceIte, br1]; exact (beq_iff_eq.mp h).symm
                        · simp only [h, Bool.false_eq_true, ↓reduceIte]
                      rw [hEq]; exact hInv.branchNamesNodup,
                    runIdsNodup := by
                      dsimp only [s1]; rw [upsertBranchRun_replace_map hbr (br' := br1) rfl, List.map_map]
                      have hEq : s.branchRuns.map ((·.runId) ∘ fun x => if x.branch.branch == br.branch.branch then br1 else x) =
                          s.branchRuns.map (·.runId) := by
                        apply List.map_congr_left; intro x hx; dsimp only [Function.comp_def]
                        by_cases h : (x.branch.branch == br.branch.branch) = true
                        · have hxEq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp h); subst hxEq
                          simp only [beq_self_eq_true, ↓reduceIte, br1]
                        · simp only [h, Bool.false_eq_true, ↓reduceIte]
                      rw [hEq]; exact hInv.runIdsNodup,
                    nonTerminalChangesNodup :=
                      nonTerminalChanges_nodup_upsertBranchRun hbr hInv.branchNamesNodup hInv.nonTerminalChangesNodup
                        rfl (fun h => h) (fun _ h => h) (fun _ => by
                          have h := hInv.nonTerminalChangesNodup
                          exact nodup_of_mem_flatMap (f := fun b : BranchRunState => b.changes.map (·.changeId)) h
                            (List.mem_filter.mpr ⟨hbr, by rw [hPh]; rfl⟩)),
                    changeAuthorKeysNodup := hInv.changeAuthorKeysNodup,
                    sm1SourcesNodup := by
                      dsimp only [s1, led1]; rw [hUpSM1Map, List.map_map]
                      have hEq : s.ledger.sm1.map ((·.source) ∘ fun r => if r.source == sm'.source then sm' else r) = s.ledger.sm1.map (·.source) := by
                        apply List.map_congr_left; intro r hr; exact (hSM1MapCore r hr).1
                      rw [hEq]; exact hInv.sm1SourcesNodup,
                    defectIdsNodup := by
                      dsimp only [s1, led1]; rw [upsertBranchRun_replace_map hbr (br' := br1) rfl]
                      have hFlatMap : ((s.branchRuns.map fun x => if x.branch.branch == br.branch.branch then br1 else x).flatMap (·.defects)).map (·.defectId) =
                          (s.branchRuns.flatMap (·.defects)).map (·.defectId) := by
                        rw [List.map_flatMap, List.map_flatMap, List.flatMap_map]
                        apply congrArg List.flatten; apply List.map_congr_left; intro x hx
                        by_cases h : (x.branch.branch == br.branch.branch) = true
                        · have hxEq := mem_eq_of_map_nodup hInv.branchNamesNodup hx hbr (beq_iff_eq.mp h); subst hxEq
                          simp only [beq_self_eq_true, ↓reduceIte, br1]; exact hDefIdEq
                        · simp only [h, Bool.false_eq_true, ↓reduceIte]
                      have h := hInv.defectIdsNodup
                      rw [List.map_append] at h ⊢; rw [hFlatMap]; exact h,
                    sm1Valid := by
                      intro r' hr'
                      dsimp only [s1, led1] at hr'
                      rw [hUpSM1Map] at hr'
                      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                      by_cases hEqSrc : (r.source == sm'.source) = true
                      · have hrEq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr hsmMem ((beq_iff_eq.mp hEqSrc).trans hSm'Src)
                        subst hrEq; simp only [hEqSrc, ↓reduceIte]
                        obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hsmMem
                        refine ⟨by rw [hSm'Src]; exact r1, by rw [hSm'Seen]; exact r2, ?_, ?_⟩
                        · rcases hSm'Cases with ⟨pa, pr, hSt, hEqSm⟩ | ⟨hSt', _⟩
                          · rw [hEqSm]; rw [hSt] at r3 ⊢; dsimp only at r3 ⊢
                            rw [hsmSrc] at r3 ⊢
                            have hES : eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) led1 src (some r) =
                                eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src (some r) :=
                              hEqSm ▸ hElimSm
                            rw [hES]
                            by_cases hAct : pa.actor = ownerRec.actor
                            · exact vsa_union r3 (vsa_of_vpar (hCrossPrior pa pr hSt hAct)) (fun a ha => by
                                rw [mem_eraseDups_iff, List.mem_append] at ha
                                rcases ha with hE | hD
                                · left; rw [mem_eraseDups_iff, List.mem_append]; exact .inl hE
                                · rcases hDefAuthSrcSub _ a hD with hOld | ⟨_, _, _, _, hInA⟩
                                  · left; rw [mem_eraseDups_iff, List.mem_append]; exact .inr hOld
                                  · exact .inr hInA)
                            · refine vsa_sub (fun a ha => ?_) r3
                              rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
                              rcases ha with hE | hD
                              · exact .inl hE
                              · rcases hDefAuthSrcSub _ a hD with hOld | ⟨d0, _, _, hP, _⟩
                                · exact .inr hOld
                                · simp only [hScEq] at hP
                                  exact absurd (beq_iff_eq.mp hP).symm hAct
                          · rw [hSt']; dsimp only; rw [hSm'Src, hsmSrc]
                            exact hOwnerRecVsa _ _ (fun d hd => by
                              cases hsc : d.systemicClosure with
                              | none => rw [hsc] at hd; cases hd
                              | some c => rw [hsc] at hd; cases c <;> dsimp only at hd ⊢ <;> first | exact hd | cases hd)
                        · intro wm hwm
                          rcases hSm'Cases with ⟨_, _, _, hEqSm⟩ | ⟨_, hWm'⟩
                          · rw [hEqSm] at hwm ⊢
                            obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                            refine ⟨w1, w2, ?_⟩
                            rw [hsmSrc] at w3 ⊢
                            have hES : eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) led1 src (some r) =
                                eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src (some r) :=
                              hEqSm ▸ hElimSm
                            rw [hES]
                            by_cases hAct : wm.acknowledgedBy.actor = ownerRec.actor
                            · exact vsa_union w3 (vsa_of_vpar (hCrossWm wm hwm hAct)) (fun a ha => by
                                rw [mem_eraseDups_iff, List.mem_append] at ha
                                rcases ha with hE | hD
                                · left; rw [mem_eraseDups_iff, List.mem_append]; exact .inl hE
                                · rcases hDefAuthSrcSub _ a hD with hOld | ⟨_, _, _, _, hInA⟩
                                  · left; rw [mem_eraseDups_iff, List.mem_append]; exact .inr hOld
                                  · exact .inr hInA)
                            · refine vsa_sub (fun a ha => ?_) w3
                              rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
                              rcases ha with hE | hD
                              · exact .inl hE
                              · rcases hDefAuthSrcSub _ a hD with hOld | ⟨d0, _, _, hP, _⟩
                                · exact .inr hOld
                                · simp only [hScEq] at hP
                                  exact absurd (beq_iff_eq.mp hP).symm hAct
                          · rw [hWm'] at hwm; injection hwm with hwmEq; subst hwmEq
                            refine ⟨hSm'Src.symm, ?_, ?_⟩
                            · unfold SM1Record.totalDistinctOccurrences
                              rw [hSm'Seen, hSm'Rep]; exact Nat.le_refl _
                            · rw [hSm'Src, hsmSrc]
                              exact hOwnerRecVsa _ _ (fun _ h => h)
                      · simp only [hEqSrc, Bool.false_eq_true, ↓reduceIte]
                        have hNeSrc : r.source ≠ src := fun heq => hEqSrc (beq_iff_eq.mpr (heq.trans (hsmSrc.symm.trans hSm'Src.symm)))
                        obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
                        have hElimR : eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger r.source (some r) =
                            eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) := by
                          have hf1 : s1.ledger.sm1.find? (fun x => x.source == r.source) = some r := by
                            dsimp only [s1, led1]; rw [hUpSM1Map]
                            have hFM := findSM1?_map_same_src (src := r.source) (fun x hx => (hSM1MapCore x hx).1)
                            unfold findSM1? at hFM; rw [hFM, find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hr]
                            simp only [Option.map_some, hEqSrc, Bool.false_eq_true, ↓reduceIte]
                          have hf0 : s.ledger.sm1.find? (fun x => x.source == r.source) = some r :=
                            find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hr
                          calc eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger r.source (some r)
                            _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger r.source := by rw [hf1]
                            _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source := hElimEq r.source
                            _ = eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) := by rw [hf0]
                        refine ⟨r1, r2, ?_, ?_⟩
                        · cases hst : r.state with
                          | defectDetected | deferredExpired _ _ | eliminationFalsified _ _ =>
                            rw [hst] at r3; exact r3
                          | deferredActive _ _ _ =>
                            rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR]; exact r3
                          | eliminatedUpstream _ _ _ =>
                            rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR]; exact r3
                          | ownerAcceptedRisk _ _ => rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR, hDefAuthNe r.source _ hNeSrc]; exact r3
                          | reopenedByOwner _ _ _ => rw [hst] at r3; dsimp only at r3 ⊢; rw [hElimR, hDefAuthNe r.source _ hNeSrc, hDefAuthNe r.source _ hNeSrc]; exact r3
                        · intro wm hwm
                          obtain ⟨w1, w2, w3⟩ := r4 wm hwm
                          rw [hElimR, hDefAuthNe r.source _ hNeSrc]; exact ⟨w1, w2, w3⟩,
                    ejectedDefectsValid := fun d hd =>
                      defectValid_of_sm1_any (led := s.ledger) rfl rfl rfl (hSm1AnyLift d.source) (hSm1FindLift d.source) (hInv.ejectedDefectsValid d hd),
                    branchRunsValid := by
                      intro b hb
                      rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                      · have hHasShipEq : hasActiveShippedException defects' = hasActiveShippedException br.defects := by
                          unfold hasActiveShippedException; dsimp only [defects']; rw [List.any_map]
                          congr 1; funext d; simp only [Function.comp_def, (hUpdDCore d).2.2.2]
                        refine ⟨hBrVal.1, hBrVal.2.1, hBrVal.2.2.1, hBrVal.2.2.2.1, ?_, hBrVal.2.2.2.2.2.1, ?_, ?_,
                          by unfold hasBranchRunOverride; dsimp only [br1]; rw [hHasShipEq]; exact hBrVal.2.2.2.2.2.2.2.2.1,
                          (fun h => by rw [hPh] at h; cases h),
                          ⟨(fun _ _ _ h => by rw [hPh] at h; cases h), by dsimp only [br1]; rw [hPh]; trivial⟩⟩
                        · intro d' hd'
                          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
                          obtain ⟨hSw, hd1, hd2, hd3, hd4, hd5⟩ := hBrVal.2.2.2.2.1 d hd
                          refine ⟨by rw [(hUpdDCore d).2.2.1]; exact hSw,
                            by rw [(hUpdDCore d).2.1]; exact hd1,
                            by rw [(hUpdDCore d).2.1]; exact hSm1AnyLift d.source hd2,
                            by rw [(hUpdDCore d).2.2.1]; exact hd3,
                            by rw [(hUpdDCore d).2.2.2, (hUpdDCore d).2.2.1]; exact hd4, ?_⟩
                          intro sc0 hsc0
                          dsimp only [updD] at hsc0
                          by_cases hds : (d.source == src) = true
                          · simp only [hds, ↓reduceIte] at hsc0
                            injection hsc0 with hSc0Eq; subst hSc0Eq; rw [hScEq]
                            refine ⟨by rw [(hUpdDCore d).2.1]; exact (beq_iff_eq.mp hds).symm, ?_, ?_⟩
                            · intro sm2 hfind2
                              rw [(hUpdDCore d).2.1, beq_iff_eq.mp hds] at hfind2
                              have hf1 : led1.sm1.find? (fun x => x.source == src) = some sm' := by
                                dsimp only [led1]; rw [hUpSM1Map]
                                have hFM := findSM1?_map_same_src (src := src) (fun x hx => (hSM1MapCore x hx).1)
                                unfold findSM1? at hFM hFind; rw [hFM, hFind]
                                simp only [Option.map_some, hSm'Src, beq_self_eq_true, ↓reduceIte]
                              rw [hf1] at hfind2; injection hfind2 with hEq; subst hEq
                              rcases hSm'Cases with ⟨pa, pr, hSt, hEqSm⟩ | ⟨hSt', _⟩
                              · rw [hEqSm, hSt]; intro h; cases h
                              · rw [hSt']; intro h; cases h
                            · have hOwnerT : ownerRec.wasOwnerAuthority = true := by
                                cases hW : ownerRec.wasOwnerAuthority with
                                | true => rfl
                                | false =>
                                  unfold validatePersistedAuthorityRecord at hAuth
                                  by_cases hR : ownerRec.repo != s.ledger.ownership.repo
                                  · simp only [hR, ↓reduceIte] at hAuth; cases hAuth
                                  · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hAuth
                                    cases hP : ownerRec.principal <;> cases hO : ownerRec.origin <;>
                                      simp only [hP, hO, hW] at hAuth <;> cases hAuth
                              dsimp only [s1, led1, br1]; rw [(hUpdDCore d).2.2.1]; simp only [lookupLedgerAuthors]
                              exact vsa_owner_reqOwner_irrel hOwnerT
                                (vsa_sub (hAuthDef d hd (beq_iff_eq.mp hds)) (vsa_of_vpar hAuth))
                          · simp only [hds, Bool.false_eq_true, ↓reduceIte] at hsc0
                            rw [(hUpdDCore d).2.1, (hUpdDCore d).2.2.1]
                            dsimp only [s1, led1, br1]
                            obtain ⟨hs1, hs2, hs3⟩ := hd5 sc0 hsc0
                            refine ⟨hs1, ?_, ?_⟩
                            · intro sm2 hfind2
                              rcases hSm1FindLift d.source sm2 hfind2 with hNe | ⟨sm1, hf1, hst⟩
                              · exact hNe
                              · rw [← hst]; exact hs2 sm1 hf1
                            · cases sc0 with
                              | eliminatedUpstream _ _ _ _ | deferredWithinBounds _ _ _ | ownerAcceptedRisk _ _ _ =>
                                simp only [lookupLedgerAuthors] at hs3 ⊢; exact hs3
                        · intro p tgt hph; rw [hPh] at hph; cases hph
                        · intro hne
                          have hne0 : br.stagedClosures ≠ [] := fun h0 => hne (by simp [br1, staged', pruneStagedForSource, h0])
                          obtain ⟨_, hnd0, hall0⟩ := hBrVal.2.2.2.2.2.2.2.1 hne0
                          refine ⟨by rw [hPh]; rfl, nodup_map_filter_of_nodup hnd0, fun p hp => ?_⟩
                          have hpF := List.mem_filter.mp hp
                          obtain ⟨d0, hfd0, hauth0⟩ := hall0 p hpF.1
                          have hfd' : defects'.find? (fun x => x.defectId == p.defectId) = some (updD d0) := by
                            dsimp only [defects']
                            have hgo : ∀ xs : List ChangeDefect, xs.find? (fun x => x.defectId == p.defectId) = some d0 →
                                (xs.map updD).find? (fun x => x.defectId == p.defectId) = some (updD d0) := by
                              intro xs
                              induction xs with
                              | nil => intro h; cases h
                              | cons y yt ih =>
                                intro h; simp only [List.find?_cons, List.map_cons, (hUpdDCore y).1] at h ⊢
                                cases hy : (y.defectId == p.defectId) with
                                | true => rw [hy] at h; injection h with heq; subst heq; rfl
                                | false => rw [hy] at h; exact ih h
                            exact hgo br.defects hfd0
                          refine ⟨updD d0, hfd', vsa_sub (stagedProposalAuthors_sub
                            (by rw [(hUpdDCore d0).2.1, hElimEq d0.source]; exact fun _ h => h)
                            (by rw [(hUpdDCore d0).2.2.1]; exact fun _ h => h)) hauth0⟩
                      · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hbOld
                        refine ⟨b1, b2, b3, b4,
                          (fun d hd => ⟨(b5 d hd).1, defectValid_of_sm1_any (led := s.ledger) rfl rfl rfl (hSm1AnyLift d.source) (hSm1FindLift d.source) (b5 d hd).2⟩),
                          b6, ?_, ?_, b9, ?_, b11⟩
                        · intro p tgt hph
                          obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
                          exact ⟨p1, p2, fun src0 forms ls cert ca hs rem0 ht => by rw [hElimEq src0]; exact p3 src0 forms ls cert ca hs rem0 ht⟩
                        · intro hne
                          obtain ⟨s1', s2', s3'⟩ := b8 hne
                          refine ⟨s1', s2', fun p hp => ?_⟩
                          obtain ⟨d0, hfd, hauth⟩ := s3' p hp
                          refine ⟨d0, hfd, vsa_sub (stagedProposalAuthors_sub (s1 := s) (s2 := s1)
                            (fun _ h => by rw [hElimEq d0.source] at h; exact h) (fun _ h => h)) hauth⟩
                        · intro hreq
                          obtain ⟨hstNil, hallD⟩ := b10 hreq
                          refine ⟨hstNil, fun d hd => ⟨(hallD d hd).1, hSm1AnyLift d.source (hallD d hd).2⟩⟩,
                    escapesValid := hInv.escapesValid,
                    pendingAgentSafe := by
                      intro b hb
                      rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                      · exact hInv.pendingAgentSafe br hbr
                      · exact hInv.pendingAgentSafe b hbOld,
                    prePushSafe := by
                      intro b hb
                      rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                      · exact hInv.prePushSafe br hbr
                      · exact hInv.prePushSafe b hbOld,
                    recheckWF := by
                      intro b hb
                      rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                      · exact hInv.recheckWF br hbr
                      · exact hInv.recheckWF b hbOld,
                    defectChangesInSeen := by
                      intro d' hd'
                      have hLift : ∀ d : ChangeDefect, (∃ r ∈ s.ledger.sm1, r.source = d.source ∧
                          ∀ cid ∈ d.attributedChanges.changes.toList, ∃ occ ∈ r.seenOccurrences.toList, occ.contains cid = true) →
                          ∃ r ∈ led1.sm1, r.source = d.source ∧
                          ∀ cid ∈ d.attributedChanges.changes.toList, ∃ occ ∈ r.seenOccurrences.toList, occ.contains cid = true := by
                        intro d ⟨r, hr, hsr, hcov⟩
                        dsimp only [led1]; rw [hUpSM1Map]
                        exact ⟨if r.source == sm'.source then sm' else r, List.mem_map.mpr ⟨r, hr, rfl⟩,
                          by rw [(hSM1MapCore r hr).1]; exact hsr, by rw [(hSM1MapCore r hr).2]; exact hcov⟩
                      rcases List.mem_append.mp hd' with hEj | hBr
                      · exact hLift d' (hInv.defectChangesInSeen d' (List.mem_append_left _ hEj))
                      · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
                        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hbIn with rfl | ⟨hbOld, _⟩
                        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdB
                          have h := hLift x (hInv.defectChangesInSeen x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨br, hbr, hx⟩)))
                          rw [(hUpdDCore x).2.1, (hUpdDCore x).2.2.1]; exact h
                        · exact hLift d' (hInv.defectChangesInSeen d' (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdB⟩))),
                    sm1SeenNodup := by
                      intro r' hr'
                      dsimp only [s1, led1] at hr'; rw [hUpSM1Map] at hr'
                      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                      rw [(hSM1MapCore r hr).2]; exact hInv.sm1SeenNodup r hr,
                    branchChangesNodup := by
                      intro b hb
                      rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                      · exact hInv.branchChangesNodup br hbr
                      · exact hInv.branchChangesNodup b hbOld,
                    settledSeqLe := by
                      intro b hb
                      rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                      · exact hInv.settledSeqLe br hbr
                      · exact hInv.settledSeqLe b hbOld,
                    pendingMetaValid := by
                      intro b hb p tgt hph
                      rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                      · dsimp only [br1] at hph; rw [hPh] at hph; cases hph
                      · obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid b hbOld p tgt hph
                        refine ⟨pm1, pm2, ?_, pm4, fun src0 forms ls cert ca hs rem0 ht =>
                          ⟨(pm5 src0 forms ls cert ca hs rem0 ht).1, hSm1AnyLift src0 (pm5 src0 forms ls cert ca hs rem0 ht).2⟩⟩
                        cases hcmd : p.command <;> rw [hcmd] at pm3 <;> exact pm3,
                    custodyValid := by
                      intro b hb
                      rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup (br' := br1) rfl b).mp hb with rfl | ⟨hbOld, _⟩
                      · exact hInv.custodyValid br hbr
                      · exact hInv.custodyValid b hbOld,
                    escapesOccInLedger := hInv.escapesOccInLedger }
                have hMono1 : sm1StepMono s.ledger.sm1 led1.sm1 := by
                  dsimp only [led1]; rw [hUpSM1Map]
                  refine ⟨?_, ?_⟩
                  · intro r hr p b hst r' hr' hsr
                    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
                    have hEq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr0 hr ((hSM1MapCore r0 hr0).1.symm.trans hsr)
                    subst hEq; intro b0 c0 o0 hbad
                    by_cases hEqS : (r0.source == sm'.source) = true
                    · simp only [hEqS, ↓reduceIte] at hbad
                      rcases hSm'Cases with ⟨pa, pr, hSt, hEqSm⟩ | ⟨hSt', _⟩
                      · rw [hEqSm, hSt] at hbad; cases hbad
                      · rw [hSt'] at hbad; cases hbad
                    · simp only [hEqS, Bool.false_eq_true, ↓reduceIte, hst] at hbad; cases hbad
                  · intro r hr pf fl hst r' hr' hsr
                    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
                    have hEq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr0 hr ((hSM1MapCore r0 hr0).1.symm.trans hsr)
                    subst hEq; intro b0 c0 o0 hbad
                    by_cases hEqS : (r0.source == sm'.source) = true
                    · simp only [hEqS, ↓reduceIte] at hbad
                      rcases hSm'Cases with ⟨pa, pr, hSt, hEqSm⟩ | ⟨hSt', _⟩
                      · rw [hEqSm, hSt] at hbad; cases hbad
                      · rw [hSt'] at hbad; cases hbad
                    · simp only [hEqS, Bool.false_eq_true, ↓reduceIte, hst] at hbad; cases hbad
                have hDefNd : (defects'.map (·.defectId)).Nodup := by
                  rw [hDefIdEq]
                  have h := hInv.defectIdsNodup; rw [List.map_append] at h
                  have h2 := (List.nodup_append.mp h).2.1; rw [List.map_flatMap] at h2
                  exact nodup_of_mem_flatMap (f := fun b : BranchRunState => b.defects.map (·.defectId)) h2 hbr
                have hDefEqForPs : ∀ p ∈ br1.stagedClosures, ∀ d, br1.defects.find? (fun x => x.defectId == p.defectId) = some d →
                    (br1.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) =
                    (br.defects.filter (fun x => x.source == d.source)).map (fun x => (x.source, x.attributedChanges, x.systemicClosure)) := by
                  intro p hp d hfd
                  dsimp only [br1, staged', pruneStagedForSource] at hp
                  have hpF := (List.mem_filter.mp hp).2
                  cases hfd0 : br.defects.find? (fun x => x.defectId == p.defectId) with
                  | none => rw [hfd0] at hpF; cases hpF
                  | some d0 =>
                    rw [hfd0] at hpF
                    have hd0Ne : d0.source ≠ src := by simpa [bne_iff_ne] using hpF
                    have hfd' : defects'.find? (fun x => x.defectId == p.defectId) = some (updD d0) := by
                      dsimp only [defects']
                      have hgo : ∀ xs : List ChangeDefect, xs.find? (fun x => x.defectId == p.defectId) = some d0 →
                          (xs.map updD).find? (fun x => x.defectId == p.defectId) = some (updD d0) := by
                        intro xs
                        induction xs with
                        | nil => intro h; cases h
                        | cons y yt ih =>
                          intro h; simp only [List.find?_cons, List.map_cons, (hUpdDCore y).1] at h ⊢
                          cases hy : (y.defectId == p.defectId) with
                          | true => rw [hy] at h; injection h with heq; subst heq; rfl
                          | false => rw [hy] at h; exact ih h
                      exact hgo br.defects hfd0
                    dsimp only [br1] at hfd; rw [hfd'] at hfd; injection hfd with hdEq; subst hdEq
                    have hdNe : (updD d0).source ≠ src := by rw [(hUpdDCore d0).2.1]; exact hd0Ne
                    dsimp only [br1, defects']
                    rw [List.filter_map, List.map_map]
                    simp only [Function.comp_def]
                    have hF : (fun x : ChangeDefect => (updD x).source == (updD d0).source) = (fun x => x.source == (updD d0).source) := by
                      funext x; rw [(hUpdDCore x).2.1]
                    rw [hF]
                    apply List.map_congr_left; intro x hx
                    have hxs : x.source = (updD d0).source := beq_iff_eq.mp (List.mem_filter.mp hx).2
                    have hNotS : (x.source == src) = false := beq_false_of_ne (fun heq => hdNe (hxs.symm.trans heq))
                    simp only [updD, hNotS, Bool.false_eq_true, ↓reduceIte]
                have hBr1Eq : { br with
                    phase := .parkedForOwner rs (.resumeTwoPartClosure headSha rem),
                    defects := defects', stagedClosures := staged' } = br1 := by
                  simp only [br1, ← hPh]
                rw [hBr1Eq] at hStep
                rw [resumeAfterTwoPartUpdate_upsert_self_eq_for_src hbr hInv.branchNamesNodup (br0 := br) (br := br1) rfl rfl rfl hDefNd hDefEqForPs (fun _ => rfl)] at hStep
                cases hRes : resumeAfterTwoPartUpdate s1 led1 (s.seqNo + 1) br1 headSha rem nowMs [] true with
                | error _ => rw [hRes] at hStep; cases hStep
                | ok res =>
                  rcases res with ⟨led', br', cmds0⟩
                  rw [hRes] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                  injection hEq with hS hC; subst hS; subst hC
                  have hBr1In : br1 ∈ s1.branchRuns := self_mem_upsertBranchRun s.branchRuns br1
                  have hRwf1 := (hCore1.recheckWF br1 hBr1In).1
                  rw [show br1.phase = .parkedForOwner rs (.resumeTwoPartClosure headSha rem) from hPh] at hRwf1
                  obtain ⟨hCore, hbb', hMono2, hAg, hPub, hPush⟩ :=
                    resumeAfterTwoPartUpdate_preserves_self hCore1 hBr1In (by dsimp only [br1]; rw [hPh]; rfl) (Nat.lt_succ_self s.seqNo) hRwf1 hRes
                  have hNoSrcPr : ∀ p ∈ br1.stagedClosures, ∀ d' ∈ br1.defects, d'.defectId = p.defectId → d'.source ≠ src := by
                    intro p hp d' hd' hdid
                    dsimp only [br1, staged', pruneStagedForSource] at hp
                    have hpF := (List.mem_filter.mp hp).2
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd'
                    have hxdid : x.defectId = p.defectId := (hUpdDCore x).1 ▸ hdid
                    have hNdBr : (br.defects.map (·.defectId)).Nodup := by rw [← hDefIdEq]; exact hDefNd
                    have hfd0 : br.defects.find? (fun y => y.defectId == p.defectId) = some x := by
                      rw [← hxdid]; exact find?_eq_some_of_mem_nodup hNdBr hx
                    rw [hfd0] at hpF
                    rw [(hUpdDCore x).2.1]; simpa [bne_iff_ne] using hpF
                  have hSrcMem := resumeAfterTwoPartUpdate_sm1_mem_of_ne_src hNoSrcPr hRes
                  have hMonoAll : sm1StepMono s.ledger.sm1 led'.sm1 := by
                    have hSub : ∀ r ∈ s.ledger.sm1,
                        ((∃ pb trig, r.state = .deferredExpired pb trig) ∨ (∃ pf fl, r.state = .eliminationFalsified pf fl)) →
                        ∀ r' ∈ led'.sm1, r'.source = r.source → ∀ b0 c0 o0, r'.state ≠ .deferredActive b0 c0 o0 := by
                      intro r hr hst r' hr' hsr b0 c0 o0 hbad
                      by_cases hEqS : (r.source == sm'.source) = true
                      · have hr'Src : r'.source = src := hsr.trans ((beq_iff_eq.mp hEqS).trans (hSm'Src.trans hsmSrc))
                        have hr'In := hSrcMem r' hr' hr'Src
                        rcases hst with ⟨pb, trig, hst⟩ | ⟨pf, fl, hst⟩
                        · exact hMono1.1 r hr pb trig hst r' hr'In hsr b0 c0 o0 hbad
                        · exact hMono1.2 r hr pf fl hst r' hr'In hsr b0 c0 o0 hbad
                      · have hrIn1 : r ∈ led1.sm1 := by
                          dsimp only [led1]; rw [hUpSM1Map]
                          exact List.mem_map.mpr ⟨r, hr, by simp only [hEqS, Bool.false_eq_true, ↓reduceIte]⟩
                        rcases hst with ⟨pb, trig, hst⟩ | ⟨pf, fl, hst⟩
                        · exact hMono2.1 r hrIn1 pb trig hst r' hr' hsr b0 c0 o0 hbad
                        · exact hMono2.2 r hrIn1 pf fl hst r' hr' hsr b0 c0 o0 hbad
                    exact ⟨fun r hr pb trig hst r' hr' hsr => hSub r hr (.inl ⟨pb, trig, hst⟩) r' hr' hsr,
                           fun r hr pf fl hst r' hr' hsr => hSub r hr (.inr ⟨pf, fl, hst⟩) r' hr' hsr⟩
                  have hUp : upsertBranchRun s1.branchRuns br' = upsertBranchRun s.branchRuns br' :=
                    upsertBranchRun_idem s.branchRuns br1 br' hbb'.symm
                  dsimp only [s1] at hCore hAg hPub hPush; rw [hUp] at hCore hAg hPub hPush
                  exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMonoAll hAg hPub hPush
    | _ => rw [hPh] at hStep; cases hStep
  | _ => rw [hPh] at hStep; cases hStep

theorem handleCertifyOwnerElimination_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {ownerRec : PersistedAuthorityRecord} {src : DefectSource}
    {forms : NonEmptyList EliminationForm} {landedSha : CommitSha}
    {churnAck : Option NonVacuousRationale} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleCertifyOwnerElimination s nowMs (s.seqNo + 1) br ownerRec src forms landedSha churnAck = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleCertifyOwnerElimination at hStep
  have hBrVal := hInv.branchRunsValid br hbr
  cases hPh : br.phase with
  | parkedForOwner rs tgt =>
    cases tgt with
    | resumeTwoPartClosure headSha rem0 =>
      rw [hPh] at hStep; dsimp only at hStep
      cases hReqA : requireActiveAuthorsForSource s.ledger br src with
      | error _ => rw [hReqA] at hStep; cases hStep
      | ok _ =>
        rw [hReqA] at hStep; dsimp only at hStep
        let elimAuthors := activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br br.defects src
        cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true elimAuthors true with
        | error _ => rw [hAuth] at hStep; cases hStep
        | ok uAuth =>
          cases uAuth; rw [hAuth] at hStep; dsimp only at hStep
          cases hFind : findSM1? s.ledger.sm1 src with
          | none => rw [hFind] at hStep; cases hStep
          | some sm =>
            rw [hFind] at hStep; dsimp only at hStep
            cases hChurn : (sm.isChronicChurnActive && churnAck.isNone) with
            | true => simp only [hChurn, ↓reduceIte] at hStep; cases hStep
            | false =>
              simp only [hChurn, Bool.false_eq_true, ↓reduceIte] at hStep
              injection hStep with hEq; unfold finalizeTransition at hEq
              injection hEq with hS hC; subst hS; subst hC
              let cmd := EffectCommand.verifyUpstreamCommit br.runId s.ledger.repo src landedSha headSha
              let pend := mkPendingEffectAtSeq s.ledger.repo br.runId (s.seqNo + 1) .verifyUpstreamCommit cmd
              let tgtNew := EffectResumeTarget.afterVerifyUpstreamCommit src forms landedSha ownerRec churnAck headSha CheckStep.allCore
              let brNew : BranchRunState :=
                { br with phase := .awaitingEffect pend tgtNew, reconcileAttempts := 0, stepStartedAtMs := nowMs, roundStartedAtMs := nowMs }
              let sNew : KernelState := { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew }
              have hSmMem := List.mem_of_find?_eq_some hFind
              have hSmSrc : sm.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hFind)
              have hSrcRepo : src.repo = s.ledger.repo := by rw [← hSmSrc]; exact (hInv.sm1Valid sm hSmMem).1
              have hSmAny : s.ledger.sm1.any (fun r => r.source == src) = true :=
                List.any_eq_true.mpr ⟨sm, hSmMem, beq_iff_eq.mpr hSmSrc⟩
              have hNotSett : br.settledEffects.contains pend.idempotencyKey = false := by
                cases hc : br.settledEffects.contains pend.idempotencyKey with
                | false => rfl
                | true =>
                  have hm := (list_contains_eq_true_iff _ _).mp hc
                  exact absurd (hInv.settledSeqLe br hbr _ hm) (Nat.not_le.mpr (Nat.lt_succ_self s.seqNo))
              have hElimSub : ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src,
                  a ∈ elimAuthors := by
                intro a ha
                unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
                unfold elimAuthors activeAuthorsForSourceAcrossRuns
                rw [mem_eraseDups_iff] at ha ⊢
                rw [List.mem_append] at ha
                rcases ha with hActEj | hSeen
                · rw [mem_eraseDups_iff, List.mem_append] at hActEj
                  rcases hActEj with hAct | hEj
                  · obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
                    rw [List.mem_filter] at hbF
                    obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hdB
                    by_cases hrid : b.runId = br.runId
                    · have hbEq := mem_eq_of_map_nodup hInv.runIdsNodup hbF.1 hbr hrid; subst hbEq
                      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                        (List.mem_flatMap.mpr ⟨d, hdF, haD⟩)))
                    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                        (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hbF.1, (Bool.and_eq_true _ _).mpr ⟨hbF.2, bne_iff_ne.mpr hrid⟩⟩,
                          List.mem_flatMap.mpr ⟨d, hdF, haD⟩⟩)))
                  · exact List.mem_append_left _ (List.mem_append_right _ hEj)
                · unfold findSM1? at hFind; rw [hFind] at hSeen
                  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨sm, List.mem_filter.mpr
                    ⟨List.mem_of_find?_eq_some hFind, List.find?_some (p := fun r : SM1Record => r.source == src) hFind⟩, hSeen⟩)
              have hOwnerT : ownerRec.wasOwnerAuthority = true := by
                cases hW : ownerRec.wasOwnerAuthority with
                | true => rfl
                | false =>
                  unfold validatePersistedAuthorityRecord at hAuth
                  by_cases hR : ownerRec.repo != s.ledger.ownership.repo
                  · simp only [hR, ↓reduceIte] at hAuth; cases hAuth
                  · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hAuth
                    cases hP : ownerRec.principal <;> cases hO : ownerRec.origin <;>
                      simp only [hP, hO, hW] at hAuth <;> cases hAuth
              have hCore1 : CoreInv ownership sNew :=
                coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
                  rfl rfl rfl rfl rfl rfl
                  (fun _ => by rw [hPh]; rfl) hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
                  (fun p0 tgt0 hph0 => by
                    injection hph0 with hpEq htEq; subst hpEq; subst htEq
                    refine ⟨rfl, rfl, fun src0 forms0 ls0 cert0 ca0 hs0 rem1 ht => ?_⟩
                    injection ht with h1 h2 h3 h4 h5 h6 h7; subst h1; subst h4
                    exact vsa_owner_reqOwner_irrel hOwnerT (vsa_sub hElimSub (vsa_of_vpar hAuth)))
                  (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩)
                  hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
                  ⟨(fun _ _ _ h => by cases h), trivial⟩
                  (fun p0 tgt0 hph0 => by
                    injection hph0 with hpEq _; subst hpEq
                    exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hc; cases hc),
                      (fun _ hm => by simp [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm),
                      (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hc; cases hc)⟩)
                  ⟨(fun _ _ _ _ h => by dsimp only [brNew, tgtNew] at h; cases h),
                   (fun _ _ _ _ h => by dsimp only [brNew, tgtNew] at h; cases h)⟩
                  ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_succ _))
                  (fun p0 tgt0 hph0 => by
                    injection hph0 with hpEq htEq; subst hpEq; subst htEq
                    refine ⟨Nat.le_refl _, hNotSett, ?_, rfl, fun src0 forms0 ls0 cert0 ca0 hs0 rem1 ht => ?_⟩
                    · dsimp only [pend, mkPendingEffectAtSeq, cmd, brNew]
                      unfold validatePendingEffectCommand
                      simp only [hSrcRepo, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    · injection ht with h1 _ _ _ _ _ _; subst h1; exact ⟨hSrcRepo, hSmAny⟩)
                  (hInv.custodyValid br hbr)
              have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe sNew pend.command
                (fun _ h => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at h; cases h)
                (fun _ => by simp [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor])
                (fun _ _ h => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at h; cases h)
              exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
    | _ => rw [hPh] at hStep; cases hStep
  | _ => rw [hPh] at hStep; cases hStep

theorem handleDirectRepair_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {allAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord}
    {step : CheckStep} {fixerActor : ActorId}
    {churnAck : Option NonVacuousRationale} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleDirectRepair s nowMs (s.seqNo + 1) br allAuthors ownerRec step fixerActor churnAck = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleDirectRepair at hStep
  cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allAuthors ++ [fixerActor]) false with
  | error _ => rw [hAuth] at hStep; cases hStep
  | ok uAuth =>
    cases uAuth; rw [hAuth] at hStep; dsimp only at hStep
    cases hComp : validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fixerActor] with
    | error _ => rw [hComp] at hStep; cases hStep
    | ok uComp =>
      cases uComp; rw [hComp] at hStep; dsimp only at hStep
      cases hPh : br.phase with
      | parkedForOwner reasons target =>
        rw [hPh] at hStep; dsimp only at hStep
        replace hStep := ite_error_eq_ok hStep
        cases hHead : prePublishParkedHead? target with
          | none => rw [hHead] at hStep; cases hStep
          | some head =>
            rw [hHead] at hStep; dsimp only at hStep
            cases hClean : requireCleanPipelineCustody br with
            | error _ => rw [hClean] at hStep; cases hStep
            | ok _ =>
              rw [hClean] at hStep; dsimp only at hStep
              cases hWm : advanceChronicWatermarks s br reasons ownerRec churnAck
                  "directing repair from chronic churn requires an explicit non-vacuous rationale" with
              | error _ => rw [hWm] at hStep; cases hStep
              | ok sm1Updated =>
                rw [hWm] at hStep; dsimp only at hStep
                obtain ⟨hCore0, hMono0, _, hCompLift⟩ := advanceChronicWatermarks_preserves hInv hWm
                have hFixOk := checkCertifierAgainstActors_singleton_of_vpar hAuth (List.mem_append_right _ List.mem_cons_self)
                have hComp0 := hCompLift (br.changes.map (·.changeId)) fixerActor hComp hFixOk
                let led1 := { s.ledger with sm1 := sm1Updated }
                let s1 : KernelState := { s with ledger := led1 }
                cases hEm : emitRepairCommitEffect led1 (s.seqNo + 1) br step fixerActor head CheckStep.allCore nowMs with
                | error _ => rw [hEm] at hStep; cases hStep
                | ok res =>
                  rcases res with ⟨led2, brWait, cmds0⟩
                  rw [hEm] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                  injection hEq with hS hC; subst hS; subst hC
                  obtain ⟨hCore2, hSm2, hAg, hPub, hPush⟩ :=
                    emitRepairCommitEffect_preserves (s := s1) hCore0 hbr (by rw [hPh]; rfl) (Nat.lt_succ_self s.seqNo) checkStep_allCore_wf hComp0 hEm
                  have hMono2 : sm1StepMono s.ledger.sm1 led2.sm1 := by rw [hSm2]; exact hMono0
                  exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore2 hMono2 hAg hPub hPush
      | _ => rw [hPh] at hStep; cases hStep

theorem handleResumeAfterExternalFix_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {allAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord}
    {newHead : CommitSha} {cleanliness : WorktreeCleanliness}
    {fixerActor : ActorId} {modifiedPaths : List String}
    {churnAck : Option NonVacuousRationale} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleResumeAfterExternalFix s nowMs (s.seqNo + 1) br allAuthors ownerRec newHead cleanliness fixerActor modifiedPaths churnAck = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleResumeAfterExternalFix at hStep
  cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allAuthors ++ [fixerActor]) false with
  | error _ => rw [hAuth] at hStep; cases hStep
  | ok uAuth =>
    cases uAuth; rw [hAuth] at hStep; dsimp only at hStep
    cases hComp : validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fixerActor] with
    | error _ => rw [hComp] at hStep; cases hStep
    | ok uComp =>
      cases uComp; rw [hComp] at hStep; dsimp only at hStep
      cases hPol : br.policy with
      | none => rw [hPol] at hStep; cases hStep
      | some pol =>
        rw [hPol] at hStep; dsimp only at hStep
        cases hPh : br.phase with
        | parkedForOwner reasons target =>
          rw [hPh] at hStep; dsimp only at hStep
          replace hStep := ite_error_eq_ok hStep
          cases hHead : prePublishParkedHead? target with
            | none => rw [hHead] at hStep; cases hStep
            | some curHead =>
              rw [hHead] at hStep; dsimp only at hStep
              cases hCl : (cleanliness != .clean) with
              | true => simp only [hCl, ↓reduceIte] at hStep; cases hStep
              | false =>
                simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
                replace hStep := ite_error_eq_ok hStep
                replace hStep := ite_error_eq_ok hStep
                cases hWm : advanceChronicWatermarks s br reasons ownerRec churnAck
                    "resuming from chronic churn requires an explicit non-vacuous rationale" with
                | error _ => rw [hWm] at hStep; cases hStep
                | ok sm1Updated =>
                  rw [hWm] at hStep; dsimp only at hStep
                  obtain ⟨hCore0, hMono0, hPres0, hCompLift⟩ := advanceChronicWatermarks_preserves hInv hWm
                  have hFixOk := checkCertifierAgainstActors_singleton_of_vpar hAuth (List.mem_append_right _ List.mem_cons_self)
                  have hComp0 := hCompLift (br.changes.map (·.changeId)) fixerActor hComp hFixOk
                  let led0 := { s.ledger with sm1 := sm1Updated }
                  let s0 : KernelState := { s with ledger := led0 }
                  have hCoreFix := coreInv_of_recordFixerOnRun (s := s0) hCore0 hbr hComp0
                  let ledFix := (recordFixerOnRun led0 br fixerActor).1
                  let br1 := (recordFixerOnRun led0 br fixerActor).2
                  let led1 :=
                    if newHead != curHead then
                      { ledFix with totalFixReworkRounds := ledFix.totalFixReworkRounds + 1 }
                    else
                      ledFix
                  have hCoreFix1 : CoreInv ownership { s0 with ledger := led1, branchRuns := upsertBranchRun s.branchRuns br1 } := by
                    dsimp only [led1]
                    by_cases hMov : (newHead != curHead) = true
                    · simp only [hMov, ↓reduceIte]
                      exact coreInv_of_ledger_passedChangeSets hCoreFix rfl rfl rfl rfl rfl rfl (fun _ h => h)
                    · simp only [hMov, Bool.false_eq_true, ↓reduceIte]; exact hCoreFix
                  let s1 : KernelState := { s0 with ledger := led1, branchRuns := upsertBranchRun s.branchRuns br1 }
                  have hBr1In : br1 ∈ s1.branchRuns := self_mem_upsertBranchRun s.branchRuns br1
                  have hBr1Val := hCoreFix1.branchRunsValid br1 hBr1In
                  obtain ⟨_, _, hLedFixSm1, _, _, _, _, _, _, _, _, hMonoFix, _, _⟩ :=
                    recordFixerOnChanges_spec (ledger := led0) (fixer := fixerActor) (cs := br.changes) hCore0.changeAuthorKeysNodup
                  have hLed1Sm1 : led1.sm1 = led0.sm1 := by
                    dsimp only [led1, ledFix]; unfold recordFixerOnRun; dsimp only
                    split <;> exact hLedFixSm1
                  have hLed1CA : led1.changeAuthors = ledFix.changeAuthors := by
                    dsimp only [led1]; split <;> rfl
                  have hBr1Ph : br1.phase = br.phase := rfl
                  let brCust : BranchRunState :=
                    { br1 with
                      custody := updateCustodyHead br1.custody br1.submittedHead newHead .clean
                      verifiedUpstreamCommits := if newHead != curHead then [] else br1.verifiedUpstreamCommits
                      stepResumeAttempts := 0 }
                  let sCust : KernelState := { s1 with branchRuns := upsertBranchRun s1.branchRuns brCust }
                  have hCoreCust : CoreInv ownership sCust :=
                    coreInv_of_meta_update hCoreFix1 hBr1In (br' := brCust) rfl rfl rfl rfl rfl rfl (fun h => h)
                      hBr1Val.2.2.1 hBr1Val.2.2.2.2.2.1 hBr1Val.2.2.2.2.2.2.1 hBr1Val.2.2.2.2.2.2.2.1
                      hBr1Val.2.2.2.2.2.2.2.2.1 hBr1Val.2.2.2.2.2.2.2.2.2.1
                      hBr1Val.2.2.2.2.2.2.2.2.2.2
                      (hCoreFix1.pendingAgentSafe br1 hBr1In)
                      ⟨(fun _ _ _ _ h => by dsimp only [brCust] at h; rw [hBr1Ph, hPh] at h; cases h),
                       (fun _ _ _ _ h => by dsimp only [brCust] at h; rw [hBr1Ph, hPh] at h; cases h)⟩
                      (hCoreFix1.recheckWF br1 hBr1In)
                      (hCoreFix1.settledSeqLe br1 hBr1In)
                      (fun _ _ h => by dsimp only [brCust] at h; rw [hBr1Ph, hPh] at h; cases h)
                      (validateSnapshotCustody_updateCustodyHead (hCoreFix1.custodyValid br1 hBr1In))
                  have hUpCust : upsertBranchRun s1.branchRuns brCust = upsertBranchRun s.branchRuns brCust :=
                    upsertBranchRun_idem s.branchRuns br1 brCust rfl
                  have hCustIn : brCust ∈ sCust.branchRuns := self_mem_upsertBranchRun s1.branchRuns brCust
                  have hCustVal := hCoreCust.branchRunsValid brCust hCustIn
                  cases hMP : NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
                  | some protNel =>
                    rw [hMP] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                    injection hEq with hS hC; subst hS; subst hC
                    let brPark : BranchRunState :=
                      { brCust with
                        stagedClosures := []
                        phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                          (.resumeSweepStep .rebase newHead CheckStep.allCore)
                        stepStartedAtMs := nowMs }
                    have hCorePark : CoreInv ownership { sCust with branchRuns := upsertBranchRun sCust.branchRuns brPark } :=
                      coreInv_of_meta_update hCoreCust hCustIn (br' := brPark) rfl rfl rfl rfl rfl rfl
                        (fun _ => by dsimp only [brCust]; rw [hBr1Ph, hPh]; rfl) hCustVal.2.2.1 hCustVal.2.2.2.2.2.1
                        (fun _ _ h => by cases h) (fun hne => absurd rfl hne) hCustVal.2.2.2.2.2.2.2.2.1
                        (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩ (fun _ _ h => by cases h)
                        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                        ⟨checkStep_allCore_wf, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                        (hCoreCust.settledSeqLe brCust hCustIn) (fun _ _ h => by cases h)
                        (hCoreCust.custodyValid brCust hCustIn)
                    have hUpPark : upsertBranchRun sCust.branchRuns brPark = upsertBranchRun s.branchRuns brPark := by
                      dsimp only [sCust]; rw [hUpCust]; exact upsertBranchRun_idem s.branchRuns brCust brPark rfl
                    dsimp only [sCust, s1, s0] at hCorePark; rw [hUpPark] at hCorePark
                    have hMonoPark : sm1StepMono s.ledger.sm1 led1.sm1 := by
                      rw [hLed1Sm1]; exact hMono0
                    have hFin := stepPost_finalize (s := s) (led' := led1) (br' := brPark) (nowMs := nowMs) (cmds := [])
                      hCorePark hMonoPark (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
                    exact hFin
                  | none =>
                    rw [hMP] at hStep
                    have hRecCust : ∀ c ∈ brCust.changes ++ brCust.ejectedChanges, ∃ rec,
                        led1.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
                        ∀ a ∈ c.authorsAndFixers.toList, rec.contains a = true := by
                      intro c hc; obtain ⟨_, rec, hf, hm⟩ := hCustVal.2.2.2.1 c hc; exact ⟨rec, hf, hm⟩
                    have hRecOld : ∀ c ∈ br.changes ++ br.ejectedChanges, ∃ rec,
                        led1.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
                        ∀ a ∈ c.authorsAndFixers.toList, rec.contains a = true := by
                      intro c hc
                      obtain ⟨_, rec0, hf0, hm0⟩ := (hCore0.branchRunsValid br hbr).2.2.2.1 c hc
                      obtain ⟨rec1, hf1, hsub⟩ := hMonoFix c.changeId rec0 hf0
                      exact ⟨rec1, by rw [hLed1CA]; exact hf1, fun a ha => (nel_contains_iff_mem _ _).mpr (hsub a ((nel_contains_iff_mem _ _).mp (hm0 a ha)))⟩
                    have hAuthEq : ∀ occ, lookupLedgerAuthors led1 occ (brCust.changes ++ brCust.ejectedChanges) =
                        lookupLedgerAuthors led1 occ (br.changes ++ br.ejectedChanges) := by
                      intro occ
                      rw [lookupLedgerAuthors_eq_empty_of_recorded hRecCust, lookupLedgerAuthors_eq_empty_of_recorded hRecOld]
                    rw [enterSweepStep_upsert_self_eq hbr hInv.branchNamesNodup (br0 := br) (br := brCust) rfl rfl rfl rfl hAuthEq] at hStep
                    rw [← hUpCust] at hStep
                    cases hSw : enterSweepStep sCust.branchRuns led1 (s.seqNo + 1) brCust CheckStep.allCore newHead nowMs with
                    | error _ => rw [hSw] at hStep; cases hStep
                    | ok res =>
                      rcases res with ⟨led', br', cmds0⟩
                      rw [hSw] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
                      injection hEq with hS hC; subst hS; subst hC
                      obtain ⟨hCore, hbb', hMono2, hAg, hPub, hPush⟩ :=
                        enterSweepStep_preserves_self hCoreCust hCustIn (by dsimp only [brCust]; rw [hBr1Ph, hPh]; rfl) (Nat.lt_succ_self s.seqNo) checkStep_allCore_wf hSw
                      have hUp : upsertBranchRun sCust.branchRuns br' = upsertBranchRun s.branchRuns br' := by
                        dsimp only [sCust]; rw [hUpCust]; exact upsertBranchRun_idem s.branchRuns brCust br' hbb'.symm
                      dsimp only [sCust, s1, s0] at hCore hAg hPub hPush; rw [hUp] at hCore hAg hPub hPush
                      dsimp only [sCust, s1] at hMono2; rw [hLed1Sm1] at hMono2
                      have hMonoAll : sm1StepMono s.ledger.sm1 led'.sm1 :=
                        sm1StepMono_trans hMono0 hMono2 (fun r hr =>
                          let ⟨r', hr', hsr', hst'⟩ := hPres0 r hr
                          ⟨fun ⟨pb, trig, hst⟩ => ⟨r', hr', hsr', pb, trig, hst'.trans hst⟩,
                           fun ⟨pf, fl, hst⟩ => ⟨r', hr', hsr', pf, fl, hst'.trans hst⟩⟩)
                      exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMonoAll hAg hPub hPush
        | _ => rw [hPh] at hStep; cases hStep

theorem handleRetryParkedStep_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {allAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleRetryParkedStep s nowMs (s.seqNo + 1) br allAuthors ownerRec = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleRetryParkedStep at hStep
  have hBrVal := hInv.branchRunsValid br hbr
  cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | error _ => rw [hAuth] at hStep; cases hStep
  | ok _ =>
    rw [hAuth] at hStep; dsimp only at hStep
    cases hPh : br.phase with
    | parkedForOwner reasons tgt =>
      cases tgt with
      | resumeWorktreePrepare subHead =>
        rw [hPh] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        have hStNil : br.stagedClosures = [] := by
          have hC := hBrVal.2.2.2.2.2.2.2.2.2.2.2; rw [hPh] at hC; exact hC
        let cmd := EffectCommand.prepareWorktree br.runId s.ledger.repo br.branch subHead
        let pend := mkPendingEffectAtSeq s.ledger.repo br.runId (s.seqNo + 1) .prepareWorktree cmd
        have hNotSett : br.settledEffects.contains pend.idempotencyKey = false := by
          cases hc : br.settledEffects.contains pend.idempotencyKey with
          | false => rfl
          | true =>
            have hm := (list_contains_eq_true_iff _ _).mp hc
            exact absurd (hInv.settledSeqLe br hbr _ hm) (Nat.not_le.mpr (Nat.lt_succ_self s.seqNo))
        let brNew : BranchRunState :=
          { br with phase := .awaitingEffect pend .afterWorktreePrepare, reconcileAttempts := 0, stepStartedAtMs := nowMs, roundStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
            rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
            (fun p0 t0 hph0 => by injection hph0 with hp ht; subst hp; subst ht; exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
            (fun hne => absurd hStNil hne) hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun p0 _ hph0 => by
              injection hph0 with hp _; subst hp
              exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hc; cases hc),
                (fun _ hm => by simp [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm),
                (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hc; cases hc)⟩)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_succ _))
            (fun p0 t0 hph0 => by
              injection hph0 with hp ht; subst hp; subst ht
              refine ⟨Nat.le_refl _, hNotSett, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
              dsimp only [pend, mkPendingEffectAtSeq, cmd, brNew]
              unfold validatePendingEffectCommand
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
            (hInv.custodyValid br hbr)
        have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
          { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } pend.command
          (fun _ h => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at h; cases h)
          (fun _ => by simp [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor])
          (fun _ _ h => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at h; cases h)
        exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
      | resumeResweepPrepare parkedHead targetHead rem repairStep =>
        rw [hPh] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        have hRwf0 : rem.contains .verify = true → rem.contains .lint = true := by
          have h := (hInv.recheckWF br hbr).1; rw [hPh] at h; exact h
        let cmd := EffectCommand.prepareResweepWorktree br.runId s.ledger.repo br.branch parkedHead targetHead
        let pend := mkPendingEffectAtSeq s.ledger.repo br.runId (s.seqNo + 1) .prepareResweep cmd
        have hNotSett : br.settledEffects.contains pend.idempotencyKey = false := by
          cases hc : br.settledEffects.contains pend.idempotencyKey with
          | false => rfl
          | true =>
            have hm := (list_contains_eq_true_iff _ _).mp hc
            exact absurd (hInv.settledSeqLe br hbr _ hm) (Nat.not_le.mpr (Nat.lt_succ_self s.seqNo))
        let brNew : BranchRunState :=
          { br with
            phase := .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead (normalizeCheckSteps rem) repairStep)
            reconcileAttempts := 0
            stepStartedAtMs := nowMs
            roundStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
            rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
            (fun p0 t0 hph0 => by injection hph0 with hp ht; subst hp; subst ht; exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
            (fun hne => ⟨rfl, (hBrVal.2.2.2.2.2.2.2.1 hne).2⟩) hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
            ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun p0 _ hph0 => by
              injection hph0 with hp _; subst hp
              exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hc; cases hc),
                (fun _ hm => by simp [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm),
                (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hc; cases hc)⟩)
            ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨normalizeCheckSteps_wf rem hRwf0, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_succ _))
            (fun p0 t0 hph0 => by
              injection hph0 with hp ht; subst hp; subst ht
              refine ⟨Nat.le_refl _, hNotSett, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
              dsimp only [pend, mkPendingEffectAtSeq, cmd, brNew]
              unfold validatePendingEffectCommand
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
            (hInv.custodyValid br hbr)
        have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
          { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } pend.command
          (fun _ h => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at h; cases h)
          (fun _ => by simp [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor])
          (fun _ _ h => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at h; cases h)
        exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
      | resumeSweepStep step headSha rem =>
        rw [hPh] at hStep; dsimp only at hStep
        replace hStep := ite_error_eq_ok hStep
        replace hStep := ite_error_eq_ok hStep
        let effRem := if rem.isEmpty then CheckStep.allCore else rem
        have hRwf : effRem.contains .verify = true → effRem.contains .lint = true := by
          dsimp only [effRem]
          by_cases hE : rem.isEmpty = true
          · simp only [hE, ↓reduceIte]; exact checkStep_allCore_wf
          · simp only [hE, Bool.false_eq_true, ↓reduceIte]
            have h0 := (hInv.recheckWF br hbr).1; rw [hPh] at h0; exact h0
        cases hSw : enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) br effRem headSha nowMs with
        | error _ => rw [hSw] at hStep; cases hStep
        | ok res =>
          rcases res with ⟨led', br', cmds0⟩
          rw [hSw] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          obtain ⟨hCore, _, hMono, hAg, hPub, hPush⟩ :=
            enterSweepStep_preserves_self hInv hbr (by rw [hPh]; rfl) (Nat.lt_succ_self s.seqNo) hRwf hSw
          exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMono hAg hPub hPush
      | clearVerifyNoSurface headSha rem =>
        rw [hPh] at hStep; dsimp only at hStep
        replace hStep := ite_error_eq_ok hStep
        have hRwf := (hInv.recheckWF br hbr).1; rw [hPh] at hRwf
        cases hSw : enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) br rem headSha nowMs with
        | error _ => rw [hSw] at hStep; cases hStep
        | ok res =>
          rcases res with ⟨led', br', cmds0⟩
          rw [hSw] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          obtain ⟨hCore, _, hMono, hAg, hPub, hPush⟩ :=
            enterSweepStep_preserves_self hInv hbr (by rw [hPh]; rfl) (Nat.lt_succ_self s.seqNo) hRwf hSw
          exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMono hAg hPub hPush
      | resumePublish headSha =>
        rw [hPh] at hStep; dsimp only at hStep
        cases hSE : (!br.stagedClosures.isEmpty) with
        | true => simp only [hSE, ↓reduceIte] at hStep; cases hStep
        | false =>
          simp only [hSE, Bool.false_eq_true, ↓reduceIte] at hStep
          have hStNil : br.stagedClosures = [] := by
            cases hE : br.stagedClosures.isEmpty <;> simp_all [List.isEmpty_iff]
          cases hUnr : NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 br.defects) with
          | some rs =>
            rw [hUnr] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
            injection hEq with hS hC; subst hS; subst hC
            let brNew : BranchRunState :=
              { br with
                custody := restorePipelineCustodyFromPush br.custody br.submittedHead headSha
                phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
                stepStartedAtMs := nowMs }
            have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
              coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
                hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd hStNil hne)
                hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
                (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h)
                (validateSnapshotCustody_restorePipeline (hInv.custodyValid br hbr))
            exact stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
              (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
          | none =>
            rw [hUnr] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
            injection hEq with hS hC; subst hS; subst hC
            have hColNil : collectUnresolvedParkingReasons s.ledger.sm1 br.defects = [] :=
              (nonEmptyList_ofList?_eq_none_iff _).mp hUnr
            have hAllCl := allClosed_of_collectUnresolved_nil hColNil
            let cmd := EffectCommand.preparePublishFacts br.runId s.ledger.repo br.branch headSha
            let pend := mkPendingEffectAtSeq s.ledger.repo br.runId (s.seqNo + 1) .preparePublishFacts cmd
            have hNotSett : br.settledEffects.contains pend.idempotencyKey = false := by
              cases hc : br.settledEffects.contains pend.idempotencyKey with
              | false => rfl
              | true =>
                have hm := (list_contains_eq_true_iff _ _).mp hc
                exact absurd (hInv.settledSeqLe br hbr _ hm) (Nat.not_le.mpr (Nat.lt_succ_self s.seqNo))
            let brNew : BranchRunState :=
              { br with phase := .awaitingEffect pend (.afterPublishFacts headSha), reconcileAttempts := 0, stepStartedAtMs := nowMs, roundStartedAtMs := nowMs }
            have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
              coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
                rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
                hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
                (fun p0 t0 hph0 => by injection hph0 with hp ht; subst hp; subst ht; exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
                (fun hne => absurd hStNil hne) hBrVal.2.2.2.2.2.2.2.2.1
                (fun _ => ⟨hStNil, fun d hd => ⟨(hAllCl d hd).1, by
                  obtain ⟨r, hr, hsr, _, _⟩ := (hAllCl d hd).2
                  exact List.any_eq_true.mpr ⟨r, hr, beq_iff_eq.mpr hsr⟩⟩⟩)
                ⟨(fun _ _ _ h => by cases h), trivial⟩
                (fun p0 _ hph0 => by
                  injection hph0 with hp _; subst hp
                  exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hc; cases hc),
                    (fun rid hm => by simp only [pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm; exact (beq_iff_eq.mp hm).symm),
                    (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq, cmd] at hc; cases hc)⟩)
                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
                ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_succ _))
                (fun p0 t0 hph0 => by
                  injection hph0 with hp ht; subst hp; subst ht
                  refine ⟨Nat.le_refl _, hNotSett, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
                  dsimp only [pend, mkPendingEffectAtSeq, cmd, brNew]
                  unfold validatePendingEffectCommand
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
                (hInv.custodyValid br hbr)
            have hAg : cmdsAgentSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro _ hm; rcases List.mem_cons.mp hm with h | h; dsimp only [pend, mkPendingEffectAtSeq, cmd] at h; cases h; cases h
            have hPub : cmdsPublishSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro rid hm; simp only [List.any_cons, List.any_nil, Bool.or_false, pend, mkPendingEffectAtSeq, cmd, isPublishCmdFor] at hm
              exact ⟨brNew, self_mem_upsertBranchRun _ _, beq_iff_eq.mp hm, hAllCl⟩
            have hPush : cmdsPushSafe { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } [pend.command] := by
              intro _ _ hm; rcases List.mem_cons.mp hm with h | h; dsimp only [pend, mkPendingEffectAtSeq, cmd] at h; cases h; cases h
            exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
      | resumeCI headSha prRef =>
        rw [hPh] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
        let brNew : BranchRunState :=
          { br with phase := .awaitingCI headSha prRef, ciPollAttempts := 0, stepStartedAtMs := nowMs, roundStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd hClosed.1 hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun _ => hClosed) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
          { s with branchRuns := upsertBranchRun s.branchRuns brNew } (.pollForgeCI br.runId prRef headSha)
          (fun _ h => by cases h) (fun _ => rfl) (fun _ _ h => by cases h)
        exact stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
      | resumeTwoPartClosure _ _ | resumeCleanup _ => rw [hPh] at hStep; cases hStep
    | _ => rw [hPh] at hStep; cases hStep

theorem handleRetryCleanup_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {allAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleRetryCleanup s nowMs (s.seqNo + 1) br allAuthors ownerRec = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleRetryCleanup at hStep
  have hBrVal := hInv.branchRunsValid br hbr
  cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | error _ => rw [hAuth] at hStep; cases hStep
  | ok _ =>
    rw [hAuth] at hStep; dsimp only at hStep
    cases hPh : br.phase with
    | parkedForOwner reasons tgt =>
      cases tgt with
      | resumeCleanup termOutcome =>
        rw [hPh] at hStep; dsimp only at hStep
        cases hWt : requireActiveWorktreeId br with
        | error _ => rw [hWt] at hStep; cases hStep
        | ok wtId =>
          rw [hWt] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          have hConsOld := hBrVal.2.2.2.2.2.2.2.2.2.2.2; rw [hPh] at hConsOld
          let pend := mkPendingEffectAtSeq s.ledger.repo br.runId (s.seqNo + 1) .cleanupWorktree (.cleanupWorktree br.runId wtId)
          have hNotSett : br.settledEffects.contains pend.idempotencyKey = false := by
            cases hc : br.settledEffects.contains pend.idempotencyKey with
            | false => rfl
            | true =>
              have hm := (list_contains_eq_true_iff _ _).mp hc
              exact absurd (hInv.settledSeqLe br hbr _ hm) (Nat.not_le.mpr (Nat.lt_succ_self s.seqNo))
          let brNew : BranchRunState :=
            { br with phase := .awaitingEffect pend (.afterCleanup termOutcome), reconcileAttempts := 0, stepStartedAtMs := nowMs, roundStartedAtMs := nowMs }
          have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
            coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
              rfl rfl rfl rfl rfl rfl (fun _ => by rw [hPh]; rfl)
              hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
              (fun p0 t0 hph0 => by injection hph0 with hp ht; subst hp; subst ht; exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
              (fun hne => by
                have ⟨h1, _⟩ := hBrVal.2.2.2.2.2.2.2.1 hne; rw [hPh] at h1; cases h1)
              hBrVal.2.2.2.2.2.2.2.2.1
              (fun hreq => hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; cases termOutcome <;> exact hreq))
              ⟨(fun _ _ _ h => by cases h), by cases termOutcome <;> exact hConsOld⟩
              (fun p0 _ hph0 => by
                injection hph0 with hp _; subst hp
                exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
                  (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
                  (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
              ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
              ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_succ _))
              (fun p0 t0 hph0 => by
                injection hph0 with hp ht; subst hp; subst ht
                refine ⟨Nat.le_refl _, hNotSett, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
                dsimp only [pend, mkPendingEffectAtSeq, brNew]
                unfold validatePendingEffectCommand
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
              (hInv.custodyValid br hbr)
          have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
            { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } pend.command
            (fun _ h => by dsimp only [pend, mkPendingEffectAtSeq] at h; cases h)
            (fun _ => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor])
            (fun _ _ h => by dsimp only [pend, mkPendingEffectAtSeq] at h; cases h)
          exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
      | _ => rw [hPh] at hStep; cases hStep
    | _ => rw [hPh] at hStep; cases hStep

theorem handleOverrideBlockingCI_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {allAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord}
    {rat : NonVacuousRationale} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleOverrideBlockingCI s nowMs (s.seqNo + 1) br allAuthors ownerRec rat = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleOverrideBlockingCI at hStep
  have hBrVal := hInv.branchRunsValid br hbr
  cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | error _ => rw [hAuth] at hStep; cases hStep
  | ok _ =>
    rw [hAuth] at hStep; dsimp only at hStep
    cases hPh : br.phase with
    | parkedForOwner reasons tgt =>
      cases tgt with
      | resumeCI headSha prRef =>
        rw [hPh] at hStep; dsimp only at hStep
        replace hStep := ite_error_eq_ok hStep
        have hClosed := hBrVal.2.2.2.2.2.2.2.2.2.1 (by rw [hPh]; rfl)
        let brOv : BranchRunState :=
          { br with ciOverrideRationale := some rat, passedWithOverride := true }
        let termOutcome := TerminalOutcomeKind.passedWithClosure headSha (some prRef) true
        exact scheduleCleanupOrParkForSafety_preserves hInv hbr (br0 := brOv) (termOutcome := termOutcome)
          rfl rfl rfl rfl rfl rfl (by rw [hPh]; rfl) hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
          (hInv.settledSeqLe br hbr) hClosed.1 (by simp [brOv, hasBranchRunOverride]) hClosed.2
          ⟨Or.inr (by simp [brOv, hasBranchRunOverride]), by simp [brOv, hasBranchRunOverride]⟩
          (hInv.custodyValid br hbr) hStep
      | _ => rw [hPh] at hStep; cases hStep
    | _ => rw [hPh] at hStep; cases hStep

theorem handleApproveProtectedPathModification_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {allAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleApproveProtectedPathModification s nowMs (s.seqNo + 1) br allAuthors ownerRec = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleApproveProtectedPathModification at hStep
  cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | error _ => rw [hAuth] at hStep; cases hStep
  | ok _ =>
    rw [hAuth] at hStep; dsimp only at hStep
    cases hPh : br.phase with
    | parkedForOwner reasons tgt =>
      cases tgt with
      | resumeSweepStep step headSha rem =>
        rw [hPh] at hStep; dsimp only at hStep
        replace hStep := ite_error_eq_ok hStep
        let effRem := if rem.isEmpty then CheckStep.allCore else rem
        have hRwf : effRem.contains .verify = true → effRem.contains .lint = true := by
          dsimp only [effRem]
          by_cases hE : rem.isEmpty = true
          · simp only [hE, ↓reduceIte]; exact checkStep_allCore_wf
          · simp only [hE, Bool.false_eq_true, ↓reduceIte]
            have h0 := (hInv.recheckWF br hbr).1; rw [hPh] at h0; exact h0
        cases hSw : enterSweepStep s.branchRuns s.ledger (s.seqNo + 1) br effRem headSha nowMs with
        | error _ => rw [hSw] at hStep; cases hStep
        | ok res =>
          rcases res with ⟨led', br', cmds0⟩
          rw [hSw] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
          injection hEq with hS hC; subst hS; subst hC
          obtain ⟨hCore, _, hMono, hAg, hPub, hPush⟩ :=
            enterSweepStep_preserves_self hInv hbr (by rw [hPh]; rfl) (Nat.lt_succ_self s.seqNo) hRwf hSw
          exact stepPost_finalize_seq_resetRound (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore hMono hAg hPub hPush
      | _ => rw [hPh] at hStep; cases hStep
    | _ => rw [hPh] at hStep; cases hStep

theorem handleAbortRun_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {br : BranchRunState}
    {allAuthors : List ActorId} {ownerRec : PersistedAuthorityRecord}
    {reason : String} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s) (hbr : br ∈ s.branchRuns)
    (hStep : handleAbortRun s nowMs (s.seqNo + 1) br allAuthors ownerRec reason = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleAbortRun at hStep
  have hBrVal := hInv.branchRunsValid br hbr
  have hCleanCase : br.phase.isTerminal = false → ∀ (heldHead : CommitSha) (wtId : String) (nextRoundStart : Nat),
      ((match validateWorktreeId wtId with
        | .error err => .error err
        | .ok cleanWtId =>
          let pend := mkPendingEffectAtSeq s.ledger.repo br.runId (s.seqNo + 1) .cleanupWorktree
            (.cleanupWorktree br.runId cleanWtId)
          .ok (finalizeTransition s s.ledger
            { br with
              stagedClosures := [], phase := .awaitingEffect pend (.afterCleanup (.aborted reason heldHead)),
              reconcileAttempts := 0, stepStartedAtMs := nowMs,
              roundStartedAtMs := nextRoundStart } nowMs [pend.command])) :
        Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds) →
      StepPost ownership s s' cmds := by
    intro hnt heldHead wtId nextRoundStart hBody
    cases hW : validateWorktreeId wtId with
    | error _ => rw [hW] at hBody; cases hBody
    | ok cleanWtId =>
      rw [hW] at hBody; injection hBody with hFinEq
      unfold finalizeTransition at hFinEq; injection hFinEq with hS hC; subst hS; subst hC
      let pend := mkPendingEffectAtSeq s.ledger.repo br.runId (s.seqNo + 1) .cleanupWorktree
        (.cleanupWorktree br.runId cleanWtId)
      have hNotSett : br.settledEffects.contains pend.idempotencyKey = false := by
        cases hc : br.settledEffects.contains pend.idempotencyKey with
        | false => rfl
        | true =>
          have hm := (list_contains_eq_true_iff _ _).mp hc
          exact absurd (hInv.settledSeqLe br hbr _ hm) (Nat.not_le.mpr (Nat.lt_succ_self s.seqNo))
      let brNew : BranchRunState :=
        { br with
          stagedClosures := [], phase := .awaitingEffect pend (.afterCleanup (.aborted reason heldHead)),
          reconcileAttempts := 0, stepStartedAtMs := nowMs,
          roundStartedAtMs := nextRoundStart }
      have hCore1 : CoreInv ownership { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } :=
        coreInv_of_meta_update_seq hInv hbr (br' := brNew) (seq' := s.seqNo + 1) (Nat.le_succ s.seqNo)
          rfl rfl rfl rfl rfl rfl (fun _ => hnt)
          hBrVal.2.2.1 hBrVal.2.2.2.2.2.1
          (fun p0 t0 hph0 => by injection hph0 with hp ht; subst hp; subst ht; exact ⟨rfl, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩)
          (fun hne => absurd rfl hne) hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h)
          ⟨(fun _ _ _ h => by cases h), trivial⟩
          (fun p0 _ hph0 => by
            injection hph0 with hp _; subst hp
            exact ⟨(fun _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc),
              (fun _ hm => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor] at hm),
              (fun _ _ hc => by dsimp only [pend, mkPendingEffectAtSeq] at hc; cases hc)⟩)
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
          ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          (fun k hk => Nat.le_trans (hInv.settledSeqLe br hbr k hk) (Nat.le_succ _))
          (fun p0 t0 hph0 => by
            injection hph0 with hp ht; subst hp; subst ht
            refine ⟨Nat.le_refl _, hNotSett, ?_, rfl, fun _ _ _ _ _ _ _ h => by cases h⟩
            dsimp only [pend, mkPendingEffectAtSeq, brNew]
            unfold validatePendingEffectCommand
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
          (hInv.custodyValid br hbr)
      have ⟨hAg, hPub, hPush⟩ := cmds_singleton_nonAgent_nonPublish_safe
        { s with seqNo := s.seqNo + 1, branchRuns := upsertBranchRun s.branchRuns brNew } pend.command
        (fun _ h => by dsimp only [pend, mkPendingEffectAtSeq] at h; cases h)
        (fun _ => by simp [pend, mkPendingEffectAtSeq, isPublishCmdFor])
        (fun _ _ h => by dsimp only [pend, mkPendingEffectAtSeq] at h; cases h)
      exact stepPost_finalize_seq (seqMid := s.seqNo + 1) (Nat.le_refl _) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup) hAg hPub hPush
  have hDirCase : ∀ (heldHead : CommitSha),
      (Except.ok (finalizeTransition s s.ledger
        { br with stagedClosures := [], phase := .aborted reason heldHead, stepStartedAtMs := nowMs } nowMs []) :
        Except DomainRejection StepJournalDisposition) = .ok (.appended s' cmds) →
      StepPost ownership s s' cmds := by
    intro heldHead hBody
    injection hBody with hFinEq
    unfold finalizeTransition at hFinEq; injection hFinEq with hS hC; subst hS; subst hC
    let brNew : BranchRunState :=
      { br with stagedClosures := [], phase := .aborted reason heldHead, stepStartedAtMs := nowMs }
    have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
      coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun h => by cases h)
        hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
        hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
        (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
        ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
    exact stepPost_finalize hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
      (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
  have hAbortCore : br.phase.isTerminal = false → ∀ (heldHead : CommitSha) (nextRoundStart : Nat),
      (let br1 := { br with stagedClosures := [] }
       let abortWithoutCleanup : Except DomainRejection StepJournalDisposition :=
         .ok (finalizeTransition s s.ledger
           { br1 with phase := .aborted reason heldHead, stepStartedAtMs := nowMs } nowMs [])
       let abortWithCleanup (wtId : String) : Except DomainRejection StepJournalDisposition :=
         match validateWorktreeId wtId with
         | .error err => .error err
         | .ok cleanWtId =>
           let pend := mkPendingEffectAtSeq s.ledger.repo br1.runId (s.seqNo + 1) .cleanupWorktree
             (.cleanupWorktree br1.runId cleanWtId)
           .ok (finalizeTransition s s.ledger
             { br1 with
               phase := .awaitingEffect pend (.afterCleanup (.aborted reason heldHead))
               reconcileAttempts := 0
               stepStartedAtMs := nowMs
               roundStartedAtMs := nextRoundStart } nowMs [pend.command])
       match br1.custody with
       | some (.pipelineOwned wtId subHead curHead .clean) =>
         if curHead == heldHead && curHead == subHead && curHead == br1.submittedHead then
           abortWithCleanup wtId
         else
           abortWithoutCleanup
       | some (.pushInProgress wtId curHead _ _)
       | some (.strandedRecoverable wtId curHead _ _) =>
         if curHead == heldHead then
           abortWithCleanup wtId
         else
           abortWithoutCleanup
       | some (.pipelineOwned _ _ _ .dirtyUncommitted)
       | some (.pipelineOwned _ _ _ .untrackedFiles)
       | some (.pipelineOwned _ _ _ .inProgressGitOp)
       | some (.pipelineOwned _ _ _ .assumeUnchangedOrSkipWorktree)
       | some (.pipelineOwned _ _ _ .dirtySubmodule)
       | some (.pipelineOwned _ _ _ .unreadableStatus)
       | some (.userOwned _)
       | some (.custodyReturned _ _)
       | none =>
         abortWithoutCleanup) = .ok (.appended s' cmds) →
      StepPost ownership s s' cmds := by
    intro hnt heldHead nextRoundStart hBody
    dsimp only at hBody
    split at hBody
    · split at hBody
      · exact hCleanCase hnt heldHead _ nextRoundStart hBody
      · exact hDirCase heldHead hBody
    · split at hBody
      · exact hCleanCase hnt heldHead _ nextRoundStart hBody
      · exact hDirCase heldHead hBody
    · split at hBody
      · exact hCleanCase hnt heldHead _ nextRoundStart hBody
      · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
    · exact hDirCase heldHead hBody
  cases hPh : br.phase with
  | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ | awaitingEffect _ _ =>
    rw [hPh] at hStep; cases hStep
  | parkedForOwner rs tgt =>
    cases tgt with
    | resumeCleanup out =>
      rw [hPh] at hStep; dsimp only at hStep
      replace hStep := ite_error_eq_ok hStep
      cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
      | error _ => rw [hAuth] at hStep; cases hStep
      | ok _ =>
        rw [hAuth] at hStep; injection hStep with hEq; unfold finalizeTransition at hEq
        injection hEq with hS hC; subst hS; subst hC
        let brNew : BranchRunState :=
          { br with stagedClosures := [], phase := .aborted reason out.headSha, stepStartedAtMs := nowMs }
        have hCore1 : CoreInv ownership { s with branchRuns := upsertBranchRun s.branchRuns brNew } :=
          coreInv_of_meta_update hInv hbr (br' := brNew) rfl rfl rfl rfl rfl rfl (fun h => by cases h)
            hBrVal.2.2.1 hBrVal.2.2.2.2.2.1 (fun _ _ h => by cases h) (fun hne => absurd rfl hne)
            hBrVal.2.2.2.2.2.2.2.2.1 (fun h => by cases h) ⟨(fun _ _ _ h => by cases h), trivial⟩
            (fun _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
            ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            (hInv.settledSeqLe br hbr) (fun _ _ h => by cases h) (hInv.custodyValid br hbr)
        have hFin := stepPost_finalize (s := s) (nowMs := nowMs) hCore1 (sm1StepMono_refl _ hInv.sm1SourcesNodup)
          (cmds_nil_safe _).1 (cmds_nil_safe _).2.1 (cmds_nil_safe _).2.2
        exact hFin
    | resumeResweepPrepare parkedHead _ _ _ =>
      rw [hPh] at hStep; dsimp only at hStep
      cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
      | error _ => rw [hAuth] at hStep; cases hStep
      | ok _ =>
        rw [hAuth] at hStep; exact hDirCase parkedHead hStep
    | clearVerifyNoSurface _ _ | resumeWorktreePrepare _ | resumeTwoPartClosure _ _ | resumeSweepStep _ _ _ | resumePublish _ | resumeCI _ _ =>
      rw [hPh] at hStep; dsimp only at hStep
      cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
      | error _ => rw [hAuth] at hStep; cases hStep
      | ok _ =>
        rw [hAuth] at hStep; dsimp only at hStep
        exact hAbortCore (by rw [hPh]; rfl) (currentHeadOfRun br) nowMs hStep
  | sweeping _ _ _ | firstPrinciplesRCA _ _ _ | awaitingCI _ _ =>
    rw [hPh] at hStep; dsimp only at hStep
    cases hAuth : validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
    | error _ => rw [hAuth] at hStep; cases hStep
    | ok _ =>
      rw [hAuth] at hStep; dsimp only at hStep
      exact hAbortCore (by rw [hPh]; rfl) (currentHeadOfRun br) br.roundStartedAtMs hStep

theorem handleOwnerDecided_preserves
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat}
    {runId? : Option RunId} {decision : PersistedOwnerDecision} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hStep : handleOwnerDecided s nowMs (s.seqNo + 1) runId? decision = .ok (.appended s' cmds)) :
    StepPost ownership s s' cmds := by
  unfold handleOwnerDecided at hStep
  cases decision with
  | reopenAcceptedRisk ownerRec src rat =>
    exact handleReopenAcceptedRisk_preserves hInv hStep
  | approveCleanNoSurface ownerRec =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleApproveCleanNoSurface_preserves hInv (requireBranchRun_mem hReq) hStep
  | approveScopedShippedException ownerRec did rat =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleApproveScopedShippedException_preserves hInv (requireBranchRun_mem hReq) hStep
  | acceptSystemicRisk ownerRec src rat =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleAcceptSystemicRisk_preserves hInv (requireBranchRun_mem hReq) hStep
  | certifyOwnerElimination ownerRec src forms landedSha churnAck =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleCertifyOwnerElimination_preserves hInv (requireBranchRun_mem hReq) hStep
  | directRepair ownerRec step fixerActor churnAck =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleDirectRepair_preserves hInv (requireBranchRun_mem hReq) hStep
  | resumeAfterExternalFix ownerRec newHead cleanliness fixerActor modifiedPaths churnAck =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleResumeAfterExternalFix_preserves hInv (requireBranchRun_mem hReq) hStep
  | retryParkedStep ownerRec =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleRetryParkedStep_preserves hInv (requireBranchRun_mem hReq) hStep
  | retryCleanup ownerRec =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleRetryCleanup_preserves hInv (requireBranchRun_mem hReq) hStep
  | overrideBlockingCI ownerRec rat =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleOverrideBlockingCI_preserves hInv (requireBranchRun_mem hReq) hStep
  | approveProtectedPathModification ownerRec _ =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleApproveProtectedPathModification_preserves hInv (requireBranchRun_mem hReq) hStep
  | abortRun ownerRec reason =>
    cases runId? with
    | none => cases hStep
    | some rid =>
      dsimp only at hStep
      cases hReq : requireBranchRun s rid with
      | error _ => rw [hReq] at hStep; cases hStep
      | ok br => rw [hReq] at hStep; exact handleAbortRun_preserves hInv (requireBranchRun_mem hReq) hStep

end

end VandVCore.Proofs
