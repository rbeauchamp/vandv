module

public import VandVCore.Proofs.ListLemmas

namespace VandVCore.Proofs

@[expose] public section

open VandVCore
open VandVCore.Obligations

private theorem validatePAR_unattended_err
    (o : RepoOwnership) (r : PersistedAuthorityRecord) (as : List ActorId) (forElim : Bool)
    (hor : r.origin = .unattendedAutomation) :
    ∃ rej, validatePersistedAuthorityRecord o r true as forElim = .error rej := by
  unfold validatePersistedAuthorityRecord
  rw [hor]
  by_cases hr : r.repo != o.repo
  · simp [hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    cases r.principal <;> cases r.wasOwnerAuthority <;> exact ⟨_, rfl⟩

theorem o2_part1 :
    ∀ (ownership : RepoOwnership) (actor : ActorId) (principal : Principal)
      (authors : List ActorId),
      AuthorityProof.mintOwner ownership actor principal .unattendedAutomation authors =
        .error .unattendedOwnerForbidden :=
  AuthorityProof.mintOwner_unattended_rejected

theorem o2_part2 :
    ∀ (s : KernelState) (nowMs : Nat) (rid? : Option RunId) (dec : PersistedOwnerDecision),
      (ownerDecisionAuthorityRecord dec).origin = .unattendedAutomation →
      ∃ rej, stepPersisted s nowMs (.ownerDecided rid? dec) = .error rej := by
  intro s nowMs rid? dec hor
  unfold stepPersisted
  by_cases hts : nowMs < s.lastTimestampMs
  · simp [hts]
  · simp only [hts, ↓reduceIte]
    unfold handleOwnerDecided
    cases dec with
    | reopenAcceptedRisk rec src rat =>
      unfold handleReopenAcceptedRisk
      dsimp only [ownerDecisionAuthorityRecord] at hor
      dsimp only
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec (reopenScopedAuthors s src) false hor
        exact ⟨rej, by simp [hrej]⟩
    | approveCleanNoSurface rec =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleApproveCleanNoSurface
          obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec (allActiveAuthorsForRun s.ledger br) false hor
          exact ⟨rej, by simp [hreq, hrej]⟩
    | approveScopedShippedException rec did rat =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleApproveScopedShippedException
          cases hph : br.phase with
          | parkedForOwner rs tgt =>
            cases tgt with
            | resumeTwoPartClosure headSha rem =>
              cases hd : br.defects.find? (fun x => x.defectId == did) with
              | none => simp [hreq, hph, hd]
              | some d =>
                obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
                  (activeAuthorsForOccurrence s.ledger br d.attributedChanges) false hor
                exact ⟨rej, by simp [hreq, hph, hd, hrej]⟩
            | _ => simp [hreq, hph]
          | _ => simp [hreq, hph]
    | acceptSystemicRisk rec src rat =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleAcceptSystemicRisk
          cases hph : br.phase with
          | parkedForOwner rs tgt =>
            cases tgt with
            | resumeTwoPartClosure headSha rem =>
              cases ha : requireActiveAuthorsForSource s.ledger br src with
              | error e => exact ⟨e, by simp [hreq, hph, ha]⟩
              | ok authorsForSrc =>
                obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec authorsForSrc false hor
                exact ⟨rej, by simp [hreq, hph, ha, hrej]⟩
            | _ => simp [hreq, hph]
          | _ => simp [hreq, hph]
    | certifyOwnerElimination rec src forms sha ack =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleCertifyOwnerElimination
          cases hph : br.phase with
          | parkedForOwner rs tgt =>
            cases tgt with
            | resumeTwoPartClosure headSha rem =>
              cases ha : requireActiveAuthorsForSource s.ledger br src with
              | error e => exact ⟨e, by simp [hreq, hph, ha]⟩
              | ok _ =>
                obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
                  (activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br br.defects src) true hor
                exact ⟨rej, by simp [hreq, hph, ha, hrej]⟩
            | _ => simp [hreq, hph]
          | _ => simp [hreq, hph]
    | directRepair rec step fx ack =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleDirectRepair
          obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
            (allActiveAuthorsForRun s.ledger br ++ [fx]) false hor
          exact ⟨rej, by simp [hreq, hrej]⟩
    | resumeAfterExternalFix rec nh cl fx mods ack =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleResumeAfterExternalFix
          obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
            (allActiveAuthorsForRun s.ledger br ++ [fx]) false hor
          exact ⟨rej, by simp [hreq, hrej]⟩
    | retryParkedStep rec =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleRetryParkedStep
          obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
            (allActiveAuthorsForRun s.ledger br) false hor
          exact ⟨rej, by simp [hreq, hrej]⟩
    | retryCleanup rec =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleRetryCleanup
          obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
            (allActiveAuthorsForRun s.ledger br) false hor
          exact ⟨rej, by simp [hreq, hrej]⟩
    | overrideBlockingCI rec rat =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleOverrideBlockingCI
          obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
            (allActiveAuthorsForRun s.ledger br) false hor
          exact ⟨rej, by simp [hreq, hrej]⟩
    | approveProtectedPathModification rec paths =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleApproveProtectedPathModification
          obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
            (allActiveAuthorsForRun s.ledger br) false hor
          exact ⟨rej, by simp [hreq, hrej]⟩
    | abortRun rec reason =>
      dsimp only [ownerDecisionAuthorityRecord] at hor
      cases rid? with
      | none => exact ⟨_, rfl⟩
      | some rid =>
        cases hreq : requireBranchRun s rid with
        | error e => exact ⟨e, by simp [hreq]⟩
        | ok br =>
          unfold handleAbortRun
          obtain ⟨rej, hrej⟩ := validatePAR_unattended_err s.ledger.ownership rec
            (allActiveAuthorsForRun s.ledger br) false hor
          cases hph : br.phase with
          | cleanPass _ _ | passedWithClosure _ _ _ | aborted _ _ | awaitingEffect _ _ =>
            simp [hreq, hph]
          | sweeping _ _ _ | firstPrinciplesRCA _ _ _ | awaitingCI _ _ =>
            exact ⟨rej, by simp [hreq, hph, hrej]⟩
          | parkedForOwner rs tgt =>
            cases tgt with
            | resumeCleanup out =>
              by_cases hpub : out.isPublishedPass = true
              · simp [hreq, hph, hpub]
              · exact ⟨rej, by simp [hreq, hph, hpub, hrej]⟩
            | _ => exact ⟨rej, by simp [hreq, hph, hrej]⟩

theorem o3_part1 :
    ∀ (ownership : RepoOwnership) (actor : ActorId) (authors : List ActorId),
      authors.contains actor = true →
      ∃ err, AuthorityProof.mintOwner ownership actor .authorizedOwnerCoordinator .explicitInteractive authors = .error err := by
  intro ownership actor authors hIn
  by_cases hOwn : ownership.hasOwner actor = true
  · by_cases hHuman : ownership.humanOnlyGovernance = true
    · exact ⟨.humanOnlyGovernanceRequired,
        AuthorityProof.mintOwner_humanOnly_rejected ownership actor authors hOwn hHuman⟩
    · exact ⟨.authorFixerConflict actor.value,
        AuthorityProof.mintOwner_coordinator_conflict_rejected ownership actor authors
          hOwn (Bool.eq_false_iff.mpr hHuman) hIn⟩
  · exact ⟨.unauthorizedPrincipal actor.value,
      AuthorityProof.mintOwner_nonOwner_rejected ownership actor .authorizedOwnerCoordinator
        authors (Bool.eq_false_iff.mpr hOwn)⟩

theorem o3_part2 :
    ∀ (repo : RepoId) (actor : ActorId) (origin : ResponseOrigin) (authors : List ActorId),
      authors.contains actor = true →
      ∃ err, AuthorityProof.mintIndependentChecker repo actor .independentChecker origin authors = .error err := by
  intro repo actor origin authors hIn
  exact ⟨.authorFixerConflict actor.value,
    AuthorityProof.mintIndependentChecker_conflict_rejected repo actor origin authors hIn⟩

theorem o3_part3 :
    ∀ (proof : OwnerAuthorityProof) (authors : List ActorId),
      authors.contains proof.actor = true →
      ∃ err, proof.validateForEliminationCertification proof.repo authors = .error err := by
  intro proof authors hIn
  exact ⟨.authorFixerConflict proof.actor.value,
    proof.validateForEliminationCertification_rejects_author proof.repo authors rfl hIn⟩

theorem o4_part1 :
    ∀ (r : SM1Record) (priorBounds : NonEmptyList DeferralBound) (trig : DeferralExpiryTrigger)
      (occ : OccurrenceKey) (repair : Bool) (bounds : NonEmptyList DeferralBound)
      (cert : PersistedAuthorityRecord),
      r.state = .deferredExpired priorBounds trig →
      sm1ApplyDeferredWithinBounds r occ repair bounds cert =
        .error (.irreversibleDeferralExpiry r.source.render) := by
  intro r priorBounds trig occ repair bounds cert hst
  unfold sm1ApplyDeferredWithinBounds
  rw [hst]

theorem o5_part1 :
    ∀ (r : SM1Record) (priorForms : NonEmptyList EliminationForm) (falsifying : OccurrenceKey)
      (occ : OccurrenceKey) (repair : Bool) (bounds : NonEmptyList DeferralBound)
      (cert : PersistedAuthorityRecord),
      r.state = .eliminationFalsified priorForms falsifying →
      sm1ApplyDeferredWithinBounds r occ repair bounds cert =
        .error (.falsifiedEliminationCannotDefer r.source.render) := by
  intro r priorForms falsifying occ repair bounds cert hst
  unfold sm1ApplyDeferredWithinBounds
  rw [hst]

theorem occurrenceCoveredBy_self (occ : OccurrenceKey) :
    occurrenceCoveredBy occ occ = true := by
  unfold occurrenceCoveredBy
  rw [nel_all_iff]
  intro c hc
  unfold OccurrenceKey.contains
  exact (nel_contains_iff_mem occ.changes c).mpr hc

theorem sm1CoversOccurrence_of_contains {r : SM1Record} {occ : OccurrenceKey}
    (h : r.seenOccurrences.contains occ = true) :
    sm1CoversOccurrence r occ = true := by
  unfold sm1CoversOccurrence
  rw [nel_any_iff]
  exact ⟨occ, (nel_contains_iff_mem _ _).mp h, occurrenceCoveredBy_self occ⟩

theorem occurrenceCoveredBy_singleton_false {c1 c2 : ChangeId} (hne : c1 ≠ c2) :
    occurrenceCoveredBy
      (OccurrenceKey.normalize (NonEmptyList.singleton c1))
      (OccurrenceKey.normalize (NonEmptyList.singleton c2)) = false := by
  cases h : occurrenceCoveredBy
      (OccurrenceKey.normalize (NonEmptyList.singleton c1))
      (OccurrenceKey.normalize (NonEmptyList.singleton c2)) with
  | false => rfl
  | true =>
    unfold occurrenceCoveredBy at h
    have hall := (nel_all_iff _ _).mp h
    have hc2 : c2 ∈ (OccurrenceKey.normalize (NonEmptyList.singleton c2)).changes.toList :=
      (OccurrenceKey.normalize_mem_iff (NonEmptyList.singleton c2) c2).mpr List.mem_cons_self
    have hin1 := (nel_contains_iff_mem _ _).mp (hall c2 hc2)
    have hmem1 := (OccurrenceKey.normalize_mem_iff (NonEmptyList.singleton c1) c2).mp hin1
    rcases List.mem_cons.mp hmem1 with heq | hnil
    · exact absurd heq.symm hne
    · cases hnil

theorem o6_part1 :
    ∀ (sm1s : List SM1Record) (r : SM1Record) (bounds : NonEmptyList DeferralBound)
      (cert : PersistedAuthorityRecord) (originOcc : OccurrenceKey)
      (newBounds : NonEmptyList DeferralBound) (newCert : PersistedAuthorityRecord)
      (hThresh : r.churnThreshold >= 2),
      sm1s = [r] →
      r.state = .deferredActive bounds cert originOcc →
      r.seenOccurrences.contains originOcc = true →
      r.hasRecurred = false →
      r.isChronicChurnActive = false →
      sm1ObserveOccurrence sm1s r.source originOcc false r.churnThreshold hThresh = [r] ∧
      sm1ApplyDeferredWithinBounds r originOcc false newBounds newCert =
        .ok (r, .deferredWithinBounds r.source bounds cert) := by
  intro sm1s r bounds cert originOcc newBounds newCert hThresh hEq hSt hSeen hRec hChurn
  subst hEq
  have hCov : sm1CoversOccurrence r originOcc = true := sm1CoversOccurrence_of_contains hSeen
  constructor
  · unfold sm1ObserveOccurrence findSM1?
    simp [hCov]
  · unfold sm1ApplyDeferredWithinBounds
    simp [hSt, hRec, hChurn, occurrenceCoveredBy_self]

theorem o6_case108_subset_no_deadlock :
    ∀ (r : SM1Record) (bounds : NonEmptyList DeferralBound)
      (cert : PersistedAuthorityRecord) (originOcc subOcc : OccurrenceKey)
      (newBounds : NonEmptyList DeferralBound) (newCert : PersistedAuthorityRecord)
      (hThresh : r.churnThreshold >= 2),
      r.state = .deferredActive bounds cert originOcc →
      r.seenOccurrences.contains originOcc = true →
      occurrenceCoveredBy originOcc subOcc = true →
      r.hasRecurred = false →
      r.isChronicChurnActive = false →
      sm1ObserveOccurrence [r] r.source subOcc false r.churnThreshold hThresh = [r] ∧
      sm1ApplyDeferredWithinBounds r subOcc false newBounds newCert =
        .ok (r, .deferredWithinBounds r.source bounds cert) := by
  intro r bounds cert originOcc subOcc newBounds newCert hThresh hSt hSeen hSub hRec hChurn
  have hCov : sm1CoversOccurrence r subOcc = true := by
    unfold sm1CoversOccurrence
    rw [nel_any_iff]
    exact ⟨originOcc, (nel_contains_iff_mem _ _).mp hSeen, hSub⟩
  constructor
  · unfold sm1ObserveOccurrence findSM1?
    simp [hCov]
  · unfold sm1ApplyDeferredWithinBounds
    simp [hSt, hRec, hChurn, hSub]

theorem o6_part2 :
    ∀ (sm1s : List SM1Record) (r : SM1Record) (bounds : NonEmptyList DeferralBound)
      (cert : PersistedAuthorityRecord) (originOcc otherOcc : OccurrenceKey)
      (hThresh : r.churnThreshold >= 2),
      sm1s = [r] →
      r.state = .deferredActive bounds cert originOcc →
      sm1CoversOccurrence r otherOcc = false →
      ∃ r' trig,
        sm1ObserveOccurrence sm1s r.source otherOcc false r.churnThreshold hThresh = [r'] ∧
        r'.state = .deferredExpired bounds trig := by
  intro sm1s r bounds cert originOcc otherOcc hThresh hEq hSt hNotCov
  subst hEq
  unfold sm1ObserveOccurrence findSM1? upsertSM1
  simp only [List.find?, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hNotCov,
    hSt, List.any_cons, List.any_nil, Bool.or_false, List.map_cons, List.map_nil]
  split
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

private theorem filterMap_confirmedDefect_eq_nil {findings : List GateFinding}
    (h : findings.any GateFinding.isConfirmedDefect = false) :
    findings.filterMap (fun | .confirmedDefect f => some f | _ => none) = [] := by
  induction findings with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    cases f with
    | confirmedDefect _ => simp [GateFinding.isConfirmedDefect] at h
    | refutedFalsePositive _ _ _ _ => simpa using ih h.2
    | nonBlockingObservation _ _ _ => simpa using ih h.2
    | infrastructureFlake _ _ _ _ => simpa using ih h.2

theorem recordNonDefectFindings_sm1 (ledger : RepoLedger) (findings : List GateFinding) :
    (recordNonDefectFindings ledger findings).sm1 = ledger.sm1 := by
  unfold recordNonDefectFindings
  induction findings generalizing ledger with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases f <;> rfl

theorem o7_part1 :
    ∀ (s s' : KernelState) (nowMs : Nat) (runId : RunId) (cmds : List EffectCommand)
      (report : VerifyStepReport) (claims : List VerifyClaimStatus),
      report.verdict = .noGo claims →
      (report.findings.any GateFinding.isConfirmedDefect) = false →
      step s nowMs (.verifyStepReported runId report) = .ok (.appended s' cmds) →
      s'.ledger.sm1 = s.ledger.sm1 ∧
        ∃ br' rs tgt, findBranchRunByRunId? s' runId = some br' ∧ br'.phase = .parkedForOwner rs tgt := by
  intro s s' nowMs runId cmds report claims hVer hNoConf hStep
  unfold step stepPersisted eraseToPersistedEvent at hStep
  by_cases hts : nowMs < s.lastTimestampMs
  · simp [hts] at hStep
  · simp only [hts, ↓reduceIte] at hStep
    unfold handleVerifyStepReported at hStep
    cases hreq : requireBranchRun s runId with
    | error e => simp [hreq] at hStep
    | ok br =>
      simp only [hreq] at hStep
      cases hph : br.phase with
      | sweeping activeStep pendingRecheck sweptHead =>
        cases activeStep with
        | verify =>
          simp only [hph] at hStep
          by_cases hhd : report.headSha != sweptHead
          · simp [hhd] at hStep
          · simp only [hhd, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hpol : br.policy with
            | none => simp [hpol] at hStep
            | some pol =>
              simp only [hpol, hVer] at hStep
              unfold handleVerifyNoGo at hStep
              split at hStep
              · simp only [finalizeTransition, Except.ok.injEq, StepJournalDisposition.appended.injEq] at hStep
                obtain ⟨rfl, _⟩ := hStep
                refine ⟨recordNonDefectFindings_sm1 s.ledger report.findings, ?_⟩
                unfold requireBranchRun findBranchRunByRunId? at hreq
                cases hfind : s.branchRuns.find? (fun x => x.runId == runId) with
                | none => rw [hfind] at hreq; cases hreq
                | some b0 =>
                  rw [hfind] at hreq
                  injection hreq with hb0
                  subst hb0
                  have hmem : b0 ∈ s.branchRuns := List.mem_of_find?_eq_some hfind
                  have hrid : (b0.runId == runId) = true :=
                    List.find?_some (p := fun x : BranchRunState => x.runId == runId) hfind
                  let brNew : BranchRunState :=
                    { b0 with
                      phase := .parkedForOwner
                        (NonEmptyList.singleton (.checkerProtocolViolation .verify "verify no-go emitted zero concrete confirmed defects"))
                        (.resumeSweepStep .verify report.headSha pendingRecheck)
                      stepStartedAtMs := nowMs
                      lastActivityAtMs := nowMs }
                  have hany : s.branchRuns.any (fun x => x.branch.branch == brNew.branch.branch) = true :=
                    List.any_eq_true.mpr ⟨b0, hmem, beq_self_eq_true _⟩
                  have hInUp : ∃ br', findBranchRunByRunId?
                      { ledger := recordNonDefectFindings s.ledger report.findings
                        seqNo := s.seqNo + 1
                        lastTimestampMs := nowMs
                        branchRuns := upsertBranchRun s.branchRuns brNew } runId = some br' ∧
                      br'.phase = .parkedForOwner
                        (NonEmptyList.singleton (.checkerProtocolViolation .verify "verify no-go emitted zero concrete confirmed defects"))
                        (.resumeSweepStep .verify report.headSha pendingRecheck) := by
                    unfold findBranchRunByRunId? upsertBranchRun
                    simp only [hany, ↓reduceIte]
                    have hmap : ∀ xs : List BranchRunState,
                        xs.find? (fun x => x.runId == runId) = some b0 →
                        ∃ br', (xs.map fun x => if x.branch.branch == brNew.branch.branch then brNew else x).find?
                            (fun x => x.runId == runId) = some br' ∧
                          br'.phase = brNew.phase := by
                      intro xs
                      induction xs with
                      | nil => intro hf; simp at hf
                      | cons x rest ih =>
                        intro hf
                        simp only [List.find?] at hf
                        simp only [List.map_cons, List.find?]
                        cases hxr : (x.runId == runId) with
                        | true =>
                          simp only [hxr] at hf
                          cases hf
                          simp only [brNew, beq_self_eq_true, ↓reduceIte, hxr]
                          exact ⟨_, rfl, rfl⟩
                        | false =>
                          simp only [hxr] at hf
                          by_cases hxb : x.branch.branch == brNew.branch.branch
                          · simp only [hxb, ↓reduceIte, brNew, hrid]
                            exact ⟨_, rfl, rfl⟩
                          · simp only [hxb, Bool.false_eq_true, ↓reduceIte, hxr]
                            exact ih hf
                    exact hmap s.branchRuns hfind
                  obtain ⟨br', hf', hph'⟩ := hInUp
                  exact ⟨br', _, _, hf', hph'⟩
              · rename_i hne
                exfalso
                apply hne
                rw [List.isEmpty_iff]
                exact filterMap_confirmedDefect_eq_nil hNoConf
        | _ => simp [hph] at hStep
      | _ => simp [hph] at hStep

theorem o9_part1 :
    ∀ (s : KernelState) (nowMs : Nat) (br : BranchRunState) (key : IdempotencyKey)
      (outcome : EffectOutcome) (observed : ObservedExternalFact),
      findBranchRunByRunId? s key.runId = some br →
      br.settledEffects.contains key = true →
      step s nowMs (.effectCompleted key outcome) = .ok (.idempotentNoOp s) ∧
      step s nowMs (.reconcilePendingEffect key observed) = .ok (.idempotentNoOp s) := by
  intro s nowMs br key outcome observed hfind hset
  constructor
  · change applyEffectCompleted s nowMs key outcome = .ok (.idempotentNoOp s)
    unfold applyEffectCompleted requireBranchRun
    rw [hfind]
    simp only [hset, ↓reduceIte]
  · change handleReconcilePendingEffect s nowMs key observed = .ok (.idempotentNoOp s)
    unfold handleReconcilePendingEffect requireBranchRun
    rw [hfind]
    simp only [hset, ↓reduceIte]

theorem o10_part1 :
    ∀ (probe : RawAgentNeutralizationProbe),
      probe.disableProjectSettings = true →
      ((∃ st fx, probe.turnKind = .fixerRepair st fx) ∨
        probe.cwdInsideTargetRepo = true ∨ probe.ancestorHasWorkspaceMarker = true ∨
        probe.usesCheckoutOverlay = true ∨ probe.isResumedSession = true ∨
        probe.hasNonAllowlistedFlag = true) →
      ∃ err, decideAgentNeutralization probe = .error err := by
  intro probe hDis hUnsafe
  apply decideAgentNeutralization_disable_rejects_unsafe probe hDis
  rcases hUnsafe with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))

theorem normalize_singleton_ne_of_ne {c1 c2 : ChangeId} (hne : c1 ≠ c2) :
    OccurrenceKey.normalize (NonEmptyList.singleton c1) ≠
    OccurrenceKey.normalize (NonEmptyList.singleton c2) := by
  intro hEq
  have hmem : c1 ∈ (OccurrenceKey.normalize (NonEmptyList.singleton c1)).toList :=
    (OccurrenceKey.normalize_mem_iff (NonEmptyList.singleton c1) c1).mpr List.mem_cons_self
  rw [hEq, OccurrenceKey.normalize_mem_iff] at hmem
  rcases List.mem_cons.mp hmem with h1 | h2
  · exact hne h1
  · cases h2

theorem o16_part1 :
    ∀ (sm1s : List SM1Record) (src : DefectSource) (c1 c2 : ChangeId)
      (thresh : Nat) (hThresh : thresh >= 2),
      c1 ≠ c2 →
      let occ1 := OccurrenceKey.normalize (NonEmptyList.singleton c1)
      let occ2 := OccurrenceKey.normalize (NonEmptyList.singleton c2)
      (∀ r0, findSM1? sm1s src = some r0 →
        r0.totalDistinctOccurrences >= 2 ∨ !(sm1CoversOccurrence r0 occ1 && sm1CoversOccurrence r0 occ2)) →
      let sm1a := sm1ObserveOccurrence sm1s src occ1 false thresh hThresh
      let sm1b := sm1ObserveOccurrence sm1a src occ2 false thresh hThresh
      ∃ r, sm1b.contains r = true ∧ r.source = src ∧ r.totalDistinctOccurrences >= 2 := by
  intro sm1s src c1 c2 thresh hThresh hne occ1 occ2 hPre sm1a sm1b
  have hStep1 : ∃ r1, findSM1? sm1a src = some r1 ∧ r1.source = src ∧
      (r1.totalDistinctOccurrences ≥ 2 ∨ sm1CoversOccurrence r1 occ2 = false) := by
    dsimp only [sm1a]
    unfold sm1ObserveOccurrence
    cases hf : findSM1? sm1s src with
    | none =>
      let rNew : SM1Record :=
        { source := src, state := .defectDetected,
          seenOccurrences := NonEmptyList.singleton occ1, repairIntroducedCount := 0,
          watermark := none, churnThreshold := thresh, thresholdValid := hThresh }
      refine ⟨rNew, ?_, rfl, .inr ?_⟩
      · unfold findSM1? upsertSM1
        have hnot : sm1s.any (fun r => r.source == src) = false := by
          cases hAny : sm1s.any (fun r => r.source == src) with
          | false => rfl
          | true =>
            obtain ⟨r, hr, hrs⟩ := List.any_eq_true.mp hAny
            have hsome := List.find?_eq_none.mp hf r hr
            exact absurd hrs hsome
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        have hnone : sm1s.find? (fun r => r.source == src) = none := hf
        rw [List.find?_append, hnone]
        simp [rNew, List.find?]
      · unfold sm1CoversOccurrence
        simp only [rNew, NonEmptyList.any, NonEmptyList.singleton, List.any_nil, Bool.or_false]
        exact occurrenceCoveredBy_singleton_false hne
    | some r0 =>
      have hr0Src : r0.source = src := beq_iff_eq.mp (List.find?_some (p := fun (r : SM1Record) => r.source == src) hf)
      cases hc1 : sm1CoversOccurrence r0 occ1 with
      | true =>
        refine ⟨r0, by simp [hc1, hf], hr0Src, ?_⟩
        rcases hPre r0 hf with hge | hnc
        · exact .inl hge
        · rw [hc1, Bool.true_and, Bool.not_eq_true'] at hnc
          exact .inr hnc
      | false =>
        simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        let r1 : SM1Record :=
          { r0 with
            seenOccurrences := r0.seenOccurrences.appendList [occ1]
            state := match r0.state with
              | .deferredActive bounds _ _ =>
                if ({ r0 with seenOccurrences := r0.seenOccurrences.appendList [occ1] }).isChronicChurnActive then
                  .deferredExpired bounds (.chronicChurnBreach
                    ({ r0 with seenOccurrences := r0.seenOccurrences.appendList [occ1] }).unacknowledgedChurn r0.churnThreshold)
                else
                  .deferredExpired bounds (.recurrenceOnDistinctChange occ1)
              | .eliminatedUpstream forms _ _ => .eliminationFalsified forms occ1
              | other => other }
        have hfindUp : findSM1? (upsertSM1 sm1s r1) src = some r1 := by
          unfold findSM1? upsertSM1
          have hany : sm1s.any (fun r => r.source == r1.source) = true :=
            List.any_eq_true.mpr ⟨r0, List.mem_of_find?_eq_some hf, beq_iff_eq.mpr rfl⟩
          simp only [hany, ↓reduceIte]
          have hgo : ∀ xs : List SM1Record, xs.find? (fun r => r.source == src) = some r0 →
              (xs.map fun r => if r.source == r1.source then r1 else r).find? (fun r => r.source == src) = some r1 := by
            intro xs
            induction xs with
            | nil => intro h; simp at h
            | cons x rest ih =>
              intro h
              simp only [List.find?] at h
              simp only [List.map_cons, List.find?]
              cases hxs : (x.source == src) with
              | true =>
                simp only [hxs] at h
                cases h
                simp [r1, hr0Src]
              | false =>
                simp only [hxs] at h
                have hne' : (x.source == r1.source) = false := by
                  simpa [r1, hr0Src] using hxs
                simp only [hne', Bool.false_eq_true, ↓reduceIte, hxs]
                exact ih h
          exact hgo sm1s hf
        refine ⟨r1, hfindUp, hr0Src, .inl ?_⟩
        unfold SM1Record.totalDistinctOccurrences
        have hlen : r1.seenOccurrences.length ≥ 2 := by
          simp only [r1, NonEmptyList.length, NonEmptyList.appendList, List.length_append, List.length_singleton]
          omega
        omega
  obtain ⟨r1, hf1, hr1Src, hr1Cond⟩ := hStep1
  dsimp only [sm1b]
  unfold sm1ObserveOccurrence
  rw [hf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hc2 : sm1CoversOccurrence r1 occ2 with
  | true =>
    rcases hr1Cond with hge | hnc
    · exact ⟨r1, (list_contains_eq_true_iff _ _).mpr (List.mem_of_find?_eq_some hf1), hr1Src, hge⟩
    · rw [hc2] at hnc; cases hnc
  | false =>
    let r2 : SM1Record :=
      { r1 with
        seenOccurrences := r1.seenOccurrences.appendList [occ2]
        state := match r1.state with
          | .deferredActive bounds _ _ =>
            if ({ r1 with seenOccurrences := r1.seenOccurrences.appendList [occ2] }).isChronicChurnActive then
              .deferredExpired bounds (.chronicChurnBreach
                ({ r1 with seenOccurrences := r1.seenOccurrences.appendList [occ2] }).unacknowledgedChurn r1.churnThreshold)
            else
              .deferredExpired bounds (.recurrenceOnDistinctChange occ2)
          | .eliminatedUpstream forms _ _ => .eliminationFalsified forms occ2
          | other => other }
    refine ⟨r2, (list_contains_eq_true_iff _ _).mpr (self_mem_upsertSM1 sm1a r2), hr1Src, ?_⟩
    unfold SM1Record.totalDistinctOccurrences
    have hlen : r2.seenOccurrences.length ≥ 2 := by
      simp only [r2, NonEmptyList.length, NonEmptyList.appendList, List.length_append, List.length_singleton]
      omega
    omega

theorem o16_part2 :
    ∀ (r0 : SM1Record) (bounds : NonEmptyList DeferralBound) (cert : PersistedAuthorityRecord)
      (c1 c2 : ChangeId) (hThresh : r0.churnThreshold >= 2),
      c1 ≠ c2 →
      let occ1 := OccurrenceKey.normalize (NonEmptyList.singleton c1)
      let occ2 := OccurrenceKey.normalize (NonEmptyList.singleton c2)
      r0.state = .deferredActive bounds cert occ1 →
      sm1CoversOccurrence r0 occ2 = false →
      let sm1a := sm1ObserveOccurrence [r0] r0.source occ1 false r0.churnThreshold hThresh
      let sm1b := sm1ObserveOccurrence sm1a r0.source occ2 false r0.churnThreshold hThresh
      ∃ r' trig, sm1b = [r'] ∧ r'.source = r0.source ∧
        r'.totalDistinctOccurrences >= 2 ∧ r'.state = .deferredExpired bounds trig := by
  intro r0 bounds cert c1 c2 hThresh hne occ1 occ2 hSt hNotCov2 sm1a sm1b
  have hsm1bDef : sm1b = sm1ObserveOccurrence sm1a r0.source occ2 false r0.churnThreshold hThresh := rfl
  rw [hsm1bDef]
  cases hc1 : sm1CoversOccurrence r0 occ1 with
  | true =>
    have hsm1a : sm1a = [r0] := by
      dsimp only [sm1a]
      unfold sm1ObserveOccurrence findSM1?
      simp [hc1]
    rw [hsm1a]
    unfold sm1ObserveOccurrence findSM1? upsertSM1
    simp only [List.find?, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hNotCov2, hSt,
      List.any_cons, List.any_nil, Bool.or_false, List.map_cons, List.map_nil]
    split
    · refine ⟨_, _, rfl, rfl, ?_, rfl⟩
      unfold SM1Record.totalDistinctOccurrences NonEmptyList.length NonEmptyList.appendList
      simp only [List.length_append, List.length_singleton]
      omega
    · refine ⟨_, _, rfl, rfl, ?_, rfl⟩
      unfold SM1Record.totalDistinctOccurrences NonEmptyList.length NonEmptyList.appendList
      simp only [List.length_append, List.length_singleton]
      omega
  | false =>
    let r1Base : SM1Record := { r0 with seenOccurrences := r0.seenOccurrences.appendList [occ1] }
    let trig1 : DeferralExpiryTrigger :=
      if r1Base.isChronicChurnActive then
        .chronicChurnBreach r1Base.unacknowledgedChurn r0.churnThreshold
      else
        .recurrenceOnDistinctChange occ1
    let r1 : SM1Record := { r1Base with state := .deferredExpired bounds trig1 }
    have hnot2 : sm1CoversOccurrence r1 occ2 = false := by
      cases h : sm1CoversOccurrence r1 occ2 with
      | false => rfl
      | true =>
        unfold sm1CoversOccurrence at h
        obtain ⟨seen, hSeenMem, hCov⟩ := (nel_any_iff _ _).mp h
        rcases (nel_mem_appendList _ _ _).mp hSeenMem with hIn0 | hEq1
        · have hCov0 : sm1CoversOccurrence r0 occ2 = true := by
            unfold sm1CoversOccurrence
            exact (nel_any_iff _ _).mpr ⟨seen, hIn0, hCov⟩
          rw [hNotCov2] at hCov0; cases hCov0
        · have hEq := List.mem_singleton.mp hEq1
          subst hEq
          have hf := occurrenceCoveredBy_singleton_false hne
          rw [hf] at hCov; cases hCov
    have hsm1a : sm1a = [r1] := by
      dsimp only [sm1a]
      unfold sm1ObserveOccurrence findSM1? upsertSM1
      simp only [List.find?, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hc1, hSt,
        List.any_cons, List.any_nil, Bool.or_false, List.map_cons, List.map_nil]
      split <;> simp [r1, trig1, r1Base, *]
    rw [hsm1a]
    unfold sm1ObserveOccurrence findSM1? upsertSM1
    simp only [r1, r1Base, List.find?, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hnot2,
      List.any_cons, List.any_nil, Bool.or_false, List.map_cons, List.map_nil]
    refine ⟨_, trig1, rfl, rfl, ?_, rfl⟩
    unfold SM1Record.totalDistinctOccurrences NonEmptyList.length NonEmptyList.appendList
    simp only [List.length_append, List.length_singleton]
    omega

end

end VandVCore.Proofs
