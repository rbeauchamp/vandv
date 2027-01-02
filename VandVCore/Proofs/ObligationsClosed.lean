module

public import VandVCore.Proofs.ExtraInv
public import VandVCore.Proofs.DirectObligations
public import VandVCore.Proofs.Witnesses

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

private theorem requireBranchRun_runId {s : KernelState} {rid : RunId} {br : BranchRunState}
    (h : requireBranchRun s rid = .ok br) : br.runId = rid := by
  unfold requireBranchRun findBranchRunByRunId? at h
  cases hf : s.branchRuns.find? (fun b => b.runId == rid) with
  | none => rw [hf] at h; cases h
  | some b =>
    rw [hf] at h; cases h
    exact beq_iff_eq.mp (by simpa using List.find?_some hf)

private theorem recordFixerOnChanges_mono_contains (led : RepoLedger) (a : ActorId)
    (cs : List ChangeRecord) (fixer : ActorId)
    (hNd : (led.changeAuthors.map (·.1)).Nodup)
    (hAll : ∀ c ∈ cs, c.authorsAndFixers.contains fixer = true) :
    ∀ c' ∈ (recordFixerOnChanges led a cs).2, c'.authorsAndFixers.contains fixer = true := by
  induction cs generalizing led with
  | nil => intro _ hm; cases hm
  | cons c rest ih =>
    intro c' hc'
    unfold recordFixerOnChanges at hc'
    dsimp only at hc'
    have hSpec := recordChangeAuthorsInLedger_spec (ledger := led) (cid := c.changeId)
      (actors := mergeNonEmptyActors c.authorsAndFixers (NonEmptyList.singleton a)) hNd
    rcases List.mem_cons.mp hc' with rfl | hRest
    · have h0 := hAll c List.mem_cons_self
      exact (nel_contains_iff_mem _ _).mpr
        (hSpec.2.2.1 fixer ((mem_mergeNonEmptyActors_iff _ _ _).mpr (.inl ((nel_contains_iff_mem _ _).mp h0))))
    · exact ih _ hSpec.1 (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) c' hRest

private theorem fold_recordFixerOnRun_has_fixer
    {led : RepoLedger} {br : BranchRunState} {xs : List ActorId} {fixer : ActorId}
    (hNd : (led.changeAuthors.map (·.1)).Nodup)
    (hMem : fixer ∈ xs) :
    let (led', br') := xs.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (led, br)
    br'.runId = br.runId ∧
    ∀ c ∈ br'.changes,
      c.authorsAndFixers.contains fixer = true ∧
      ∃ rec, led'.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
        rec.contains fixer = true := by
  have hGen : ∀ (xs : List ActorId) (led : RepoLedger) (br : BranchRunState),
      (led.changeAuthors.map (·.1)).Nodup →
      (fixer ∈ xs ∨
        ∀ c ∈ br.changes,
          c.authorsAndFixers.contains fixer = true ∧
          ∃ rec, led.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
            rec.contains fixer = true) →
      let (led', br') := xs.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (led, br)
      br'.runId = br.runId ∧
      ∀ c ∈ br'.changes,
        c.authorsAndFixers.contains fixer = true ∧
        ∃ rec, led'.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
          rec.contains fixer = true := by
    intro xs
    induction xs with
    | nil =>
      intro led br _ hOr
      dsimp only [List.foldl]
      rcases hOr with hm | hHas
      · cases hm
      · exact ⟨rfl, hHas⟩
    | cons a rest ih =>
      intro led br hNd0 hOr
      dsimp only [List.foldl]
      have hSpec := recordFixerOnChanges_spec (ledger := led) (fixer := a) (cs := br.changes) hNd0
      obtain ⟨_, _, _, _, _, _, hNd1, _, _, hRecFind, hHasA, _, _, _⟩ := hSpec
      let pair := recordFixerOnRun led br a
      have hPair1 : pair.1 = (recordFixerOnChanges led a br.changes).1 := rfl
      have hPair2 : pair.2 = { br with changes := (recordFixerOnChanges led a br.changes).2 } := rfl
      have hNdPair : (pair.1.changeAuthors.map (·.1)).Nodup := by rw [hPair1]; exact hNd1
      have hNext : fixer ∈ rest ∨
          ∀ c ∈ pair.2.changes,
            c.authorsAndFixers.contains fixer = true ∧
            ∃ rec, pair.1.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, rec) ∧
              rec.contains fixer = true := by
        rcases hOr with hm | hHas
        · rcases List.mem_cons.mp hm with rfl | hRest
          · right
            intro c hc
            rw [hPair2] at hc; dsimp only at hc
            have hAf := hHasA c hc
            obtain ⟨_, rec, hRec, hAllRec⟩ := hRecFind c hc
            exact ⟨hAf, rec, by rw [hPair1]; exact hRec, hAllRec fixer ((nel_contains_iff_mem _ _).mp hAf)⟩
          · exact .inl hRest
        · right
          intro c hc
          rw [hPair2] at hc; dsimp only at hc
          have hAf := recordFixerOnChanges_mono_contains led a br.changes fixer hNd0 (fun x hx => (hHas x hx).1) c hc
          obtain ⟨_, rec, hRec, hAllRec⟩ := hRecFind c hc
          exact ⟨hAf, rec, by rw [hPair1]; exact hRec, hAllRec fixer ((nel_contains_iff_mem _ _).mp hAf)⟩
      exact ih pair.1 pair.2 hNdPair hNext
  exact hGen xs led br hNd (.inl hMem)

private theorem enterSweepStep_preserves_changes_authors
    {runs : List BranchRunState} {led led' : RepoLedger} {nextSeq nowMs : Nat}
    {br br' : BranchRunState} {rem : List CheckStep} {hSha : CommitSha} {cmds : List EffectCommand}
    (h : enterSweepStep runs led nextSeq br rem hSha nowMs = .ok (led', br', cmds)) :
    led'.changeAuthors = led.changeAuthors ∧ br'.changes = br.changes ∧ br'.runId = br.runId := by
  unfold enterSweepStep at h
  dsimp only at h
  cases hN : nextSweepStep? (normalizeCheckSteps rem) with
  | some st =>
    rw [hN] at h
    cases st with
    | rebase =>
      dsimp only at h
      cases hpol : br.policy with
      | none => rw [hpol] at h; cases h
      | some pol => rw [hpol] at h; cases h; exact ⟨rfl, rfl, rfl⟩
    | review | document | verify | lint =>
      dsimp only at h
      split at h
      · cases h
      · cases h; exact ⟨rfl, rfl, rfl⟩
  | none =>
    rw [hN] at h; dsimp only at h
    cases hCom : commitStagedClosures runs led br hSha with
    | error _ => rw [hCom] at h; cases h
    | ok out =>
      rw [hCom] at h
      cases out with
      | needsRepair _ => cases h; exact ⟨rfl, rfl, rfl⟩
      | needsVerifyUpstream _ _ _ _ _ => cases h; exact ⟨rfl, rfl, rfl⟩
      | committed ledC brC prs =>
        have hEqC : ledC.changeAuthors = led.changeAuthors ∧ brC.changes = br.changes ∧ brC.runId = br.runId := by
          unfold commitStagedClosures at hCom
          dsimp +zetaHave only at hCom
          split at hCom
          · cases hCom; exact ⟨rfl, rfl, rfl⟩
          · split at hCom
            · cases hCom
            · split at hCom
              · cases hCom; exact ⟨rfl, rfl, rfl⟩
              · split at hCom
                · cases hCom
                · split at hCom
                  · cases hCom
                  · split at hCom
                    · cases hCom; exact ⟨rfl, rfl, rfl⟩
                    · cases hCom; exact ⟨rfl, rfl, rfl⟩
        dsimp only at h
        split at h
        · cases h; exact hEqC
        · cases h; exact hEqC

private theorem o3_part4_repairCommit :
    ∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
      (newHead : CommitSha) (fixer : ActorId) (mods : List String) (cmds : List EffectCommand),
      Reachable ownership s →
      step s nowMs (.effectCompleted key (.repairCommitLanded newHead .clean fixer mods)) = .ok (.appended s' cmds) →
      ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
        br'.changes.all (fun c =>
          c.authorsAndFixers.contains fixer &&
          match s'.ledger.changeAuthors.find? (fun p => p.1 == c.changeId) with
          | some (_, recorded) => recorded.contains fixer
          | none => false) = true := by
  intro ownership s s' nowMs key newHead fixer mods cmds hReach hStep
  have hInv := coreInv_of_reachable hReach
  have hPost := step_preserves hInv hStep
  have hStep0 := hStep
  unfold step at hStep; dsimp only [eraseToPersistedEvent] at hStep
  unfold stepPersisted at hStep; dsimp only at hStep
  unfold applyEffectCompleted at hStep
  cases hReq : requireBranchRun s key.runId with
  | error _ => rw [hReq] at hStep; cases hStep
  | ok br =>
    have hBrRid : br.runId = key.runId := requireBranchRun_runId hReq
    rw [hReq] at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hPh : br.phase with
        | awaitingEffect pend tgt =>
          rw [hPh] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · cases tgt with
            | afterRepairCommit baseHead nextRecheck dispatchedFixer =>
              dsimp only at hStep
              unfold applyRepairCommitLanded at hStep
              cases hpol : br.policy with
              | none => rw [hpol] at hStep; cases hStep
              | some pol =>
                rw [hpol] at hStep; dsimp only at hStep
                let brSettled : BranchRunState :=
                  { br with
                    policy := some pol
                    phase := .awaitingEffect pend (.afterRepairCommit baseHead nextRecheck dispatchedFixer)
                    settledEffects := br.settledEffects ++ [key]
                    reconcileAttempts := 0
                    lastActivityAtMs := nowMs }
                let actors := ([dispatchedFixer, fixer]).eraseDups
                have hFxIn : fixer ∈ actors := by
                  show fixer ∈ ([dispatchedFixer, fixer]).eraseDups
                  rw [List.mem_eraseDups]
                  exact List.mem_cons_of_mem _ List.mem_cons_self
                cases hRes : resolveRepairActorCompatibility s brSettled
                    (actors.filter fun a => !isActorRecordedOnAllChanges brSettled a) with
                | error _ => rw [hRes] at hStep; cases hStep
                | ok compat =>
                  rw [hRes] at hStep; dsimp only at hStep
                  rcases compat with ⟨brAfterCompat, stagedConflictActor?⟩
                  have hAcRid : brAfterCompat.runId = key.runId := by
                    unfold resolveRepairActorCompatibility at hRes
                    dsimp +zetaHave only at hRes
                    split at hRes
                    · cases hRes; exact hBrRid
                    · split at hRes
                      · cases hRes; exact hBrRid
                      · split at hRes
                        · cases hRes
                        · split at hRes
                          · cases hRes
                          · cases hRes; exact hBrRid
                      · cases hRes
                  have hFold := fold_recordFixerOnRun_has_fixer (br := brAfterCompat) hInv.changeAuthorKeysNodup hFxIn
                  rcases hPair : actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brAfterCompat) with ⟨led2, br2⟩
                  rw [hPair] at hFold hStep
                  dsimp only at hFold hStep
                  have hAllOf : ∀ (ledF : RepoLedger) (brF : BranchRunState),
                      brF ∈ s'.branchRuns →
                      ledF.changeAuthors = led2.changeAuthors → brF.changes = br2.changes → brF.runId = key.runId →
                      s'.ledger = ledF →
                      ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
                        br'.changes.all (fun c =>
                          c.authorsAndFixers.contains fixer &&
                          match s'.ledger.changeAuthors.find? (fun p => p.1 == c.changeId) with
                          | some (_, recorded) => recorded.contains fixer
                          | none => false) = true := by
                    intro ledF brF hMem hCa hCh hRid hLedEq
                    refine ⟨brF, ?_, ?_⟩
                    · rw [← hRid]
                      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv hMem
                    · apply List.all_eq_true.mpr
                      intro c hc
                      rw [hCh] at hc
                      obtain ⟨hAf, rec, hFind, hRec⟩ := hFold.2 c hc
                      rw [hLedEq, hCa, hFind]
                      simp [hAf, hRec]
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hStep
                  split at hStep
                  · cases hStep
                  · cases stagedConflictActor? with
                    | none =>
                      cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                      | none =>
                        rw [hProt] at hStep; dsimp only at hStep
                        split at hStep
                        · cases hStep
                        · rename_i led' br' cs he
                          obtain ⟨hCa, hCh, hRid⟩ := enterSweepStep_preserves_changes_authors he
                          cases hStep
                          exact hAllOf led' { br' with lastActivityAtMs := nowMs }
                            (self_mem_upsertBranchRun _ _) hCa hCh (hRid.trans (hFold.1.trans hAcRid)) rfl
                      | some protNel =>
                        rw [hProt] at hStep; cases hStep
                        exact hAllOf { led2 with totalFixReworkRounds := led2.totalFixReworkRounds + 1 } _
                          (self_mem_upsertBranchRun _ _) rfl rfl (hFold.1.trans hAcRid) rfl
                    | some a =>
                      cases hProt : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                      | none =>
                        rw [hProt] at hStep; cases hStep
                        exact hAllOf { led2 with totalFixReworkRounds := led2.totalFixReworkRounds + 1 } _
                          (self_mem_upsertBranchRun _ _) rfl rfl (hFold.1.trans hAcRid) rfl
                      | some protNel =>
                        rw [hProt] at hStep; cases hStep
                        exact hAllOf { led2 with totalFixReworkRounds := led2.totalFixReworkRounds + 1 } _
                          (self_mem_upsertBranchRun _ _) rfl rfl (hFold.1.trans hAcRid) rfl
            | _ => cases hStep
        | _ => rw [hPh] at hStep; dsimp only at hStep; cases hStep

private theorem reviewStepReported_ingest_facts
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {runId : RunId}
    {br : BranchRunState} {report : ReviewStepReport} {confirmed : List ConfirmedDefectFinding}
    {cmds : List EffectCommand}
    (hReach : Reachable ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hRep : report.findings = confirmed.map .confirmedDefect)
    (hConfNe : confirmed ≠ [])
    (hStep : step s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds)) :
    ∃ sIng br1 openIds br',
      ingestConfirmedDefects s (recordNonDefectFindings s.ledger report.findings)
        { br with lastObservedChangedPaths := report.allChangedPaths.toList } report.headSha confirmed =
        .ok (sIng, br1, openIds) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      s'.ledger.sm1 = sIng.ledger.sm1 ∧
      br'.defects = br1.defects := by
  have hInv := coreInv_of_reachable hReach
  have hPost := step_preserves hInv hStep
  have hExt := extraInv_of_reachable hReach
  unfold step at hStep; dsimp only [eraseToPersistedEvent] at hStep
  unfold stepPersisted at hStep; dsimp only at hStep
  split at hStep
  · cases hStep
  · unfold handleReviewStepReported at hStep
    have hReq : requireBranchRun s runId = .ok br := by
      unfold requireBranchRun; rw [hFind]
    have hBrIn : br ∈ s.branchRuns := requireBranchRun_mem hReq
    have hBrRid : br.runId = runId := requireBranchRun_runId hReq
    have hBrE : ExtraBranchInv br := hExt br hBrIn
    rw [hReq] at hStep; dsimp only at hStep
    cases hPh : br.phase with
    | sweeping active rem swept =>
      rw [hPh] at hStep
      cases active with
      | rebase | document | verify | lint => cases hStep
      | review =>
        dsimp only at hStep
        split at hStep
        · cases hStep
        · cases hpol : br.policy with
          | none => rw [hpol] at hStep; cases hStep
          | some pol =>
            rw [hpol] at hStep; dsimp +zetaHave only at hStep
            rw [hRep] at hStep
            simp only [List.filterMap_map, Function.comp_def, List.filterMap_some] at hStep
            have hNilFlake : ∀ (xs : List ConfirmedDefectFinding),
                xs.filterMap (fun (_ : ConfirmedDefectFinding) => (none : Option String)) = [] := by
              intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
            rw [hNilFlake confirmed] at hStep
            have hNotEmp : (!confirmed.isEmpty) = true := by
              cases confirmed with
              | nil => exact absurd rfl hConfNe
              | cons _ _ => rfl
            simp only [hNotEmp, ↓reduceIte] at hStep
            rw [← hRep] at hStep
            have hBrUpdEq : ({ br with policy := some pol, phase := .sweeping .review rem swept, lastObservedChangedPaths := report.allChangedPaths.toList } : BranchRunState) =
                { br with lastObservedChangedPaths := report.allChangedPaths.toList } := by
              cases br; simp_all
            rw [hBrUpdEq] at hStep
            cases hIng : ingestConfirmedDefects s (recordNonDefectFindings s.ledger report.findings)
                { br with lastObservedChangedPaths := report.allChangedPaths.toList } report.headSha confirmed with
            | error _ => rw [hIng] at hStep; cases hStep
            | ok tup =>
              rcases tup with ⟨sIng, br1, openIds⟩
              rw [hIng] at hStep; dsimp only at hStep
              have hBr1Rid : br1.runId = runId := by
                unfold ingestConfirmedDefects at hIng
                dsimp +zetaHave only at hIng
                split at hIng
                · cases hIng
                · cases hIng; exact hBrRid
              cases hOpen : NonEmptyList.ofList? openIds with
              | some nel =>
                rw [hOpen] at hStep; dsimp only at hStep
                cases hRca : enterFirstPrinciplesRCA br1 nel rem report.headSha nowMs with
                | error _ => rw [hRca] at hStep; cases hStep
                | ok res =>
                  rcases res with ⟨brRca, cs⟩
                  rw [hRca] at hStep; cases hStep
                  have hRcaEq : brRca.runId = br1.runId ∧ brRca.defects = br1.defects := by
                    unfold enterFirstPrinciplesRCA at hRca
                    cases hp1 : br1.policy with
                    | none => rw [hp1] at hRca; cases hRca
                    | some p1 =>
                      rw [hp1] at hRca; dsimp only at hRca
                      split at hRca
                      · cases hRca
                      · split at hRca
                        · cases hRca
                        · cases hRca; exact ⟨rfl, rfl⟩
                  refine ⟨sIng, br1, openIds, { brRca with lastActivityAtMs := nowMs }, by rw [hBrUpdEq]; exact hIng, ?_, rfl, hRcaEq.2⟩
                  rw [← hBr1Rid, ← hRcaEq.1]
                  exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
              | none =>
                rw [hOpen] at hStep
                simp only [List.head?_nil] at hStep
                split at hStep
                · cases hStep
                · cases hAdv : advanceAfterCleanStep sIng.branchRuns sIng.ledger (s.seqNo + 1) br1 .review rem report.headSha nowMs with
                  | error _ => rw [hAdv] at hStep; cases hStep
                  | ok res =>
                    rcases res with ⟨led', br', cs⟩
                    rw [hAdv] at hStep; cases hStep
                    have hRevIn : rem.contains .review = true := hBrE.1.2.1 rem swept hPh
                    have hLintIn : rem.contains .lint = true := by
                      have h1 := hBrE.1.1; rw [hPh] at h1; exact h1 hRevIn
                    have hLintRem : (removeCheckStep rem .review).contains .lint = true := by
                      rw [removeCheckStep_contains]
                      exact Bool.and_eq_true _ _ |>.mpr ⟨hLintIn, rfl⟩
                    have hNextSome : ∃ st', nextSweepStep? (normalizeCheckSteps (removeCheckStep rem .review)) = some st' := by
                      unfold nextSweepStep?
                      cases hl : normalizeCheckSteps (normalizeCheckSteps (removeCheckStep rem .review)) with
                      | nil =>
                        have hMem : CheckStep.lint ∈ normalizeCheckSteps (normalizeCheckSteps (removeCheckStep rem .review)) := by
                          rw [mem_normalizeCheckSteps_iff, mem_normalizeCheckSteps_iff]
                          exact List.contains_iff_mem.mp hLintRem
                        rw [hl] at hMem; cases hMem
                      | cons st' _ => exact ⟨st', rfl⟩
                    have hAdvEq : led' = sIng.ledger ∧ br'.runId = br1.runId ∧ br'.defects = br1.defects := by
                      unfold advanceAfterCleanStep enterSweepStep at hAdv
                      simp only [Bool.false_eq_true, ↓reduceIte] at hAdv
                      obtain ⟨st', hst'⟩ := hNextSome
                      rw [hst'] at hAdv
                      cases st' with
                      | rebase =>
                        dsimp only at hAdv
                        cases hp1 : br1.policy with
                        | none => rw [hp1] at hAdv; cases hAdv
                        | some _ => rw [hp1] at hAdv; cases hAdv; exact ⟨rfl, rfl, rfl⟩
                      | review | document | verify | lint =>
                        dsimp only at hAdv
                        split at hAdv
                        · cases hAdv
                        · cases hAdv; exact ⟨rfl, rfl, rfl⟩
                    refine ⟨sIng, br1, openIds, { br' with lastActivityAtMs := nowMs }, by rw [hBrUpdEq]; exact hIng, ?_, by rw [hAdvEq.1], hAdvEq.2.2⟩
                    rw [← hBr1Rid, ← hAdvEq.2.1]
                    exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
    | _ => rw [hPh] at hStep; dsimp only at hStep; cases hStep

private theorem sm1ObserveOccurrence_same_seen_unchanged
    {sm1s : List SM1Record} {r0 : SM1Record} {occ : OccurrenceKey} {thresh : Nat} {hThresh : thresh ≥ 2}
    (hNd : (sm1s.map (·.source)).Nodup)
    (hMem : r0 ∈ sm1s)
    (hCov : sm1CoversOccurrence r0 occ = true) :
    sm1ObserveOccurrence sm1s r0.source occ false thresh hThresh = sm1s := by
  unfold sm1ObserveOccurrence
  have hFind : findSM1? sm1s r0.source = some r0 := by
    unfold findSM1?
    cases hf : sm1s.find? (fun r => r.source == r0.source) with
    | none =>
      have := List.find?_eq_none.mp hf r0 hMem
      simp at this
    | some x =>
      have hxIn := List.mem_of_find?_eq_some hf
      have hxSrc : x.source = r0.source := beq_iff_eq.mp (by simpa using List.find?_some hf)
      rw [mem_eq_of_map_nodup hNd hxIn hMem hxSrc]
  rw [hFind]; dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hCov]

private theorem sm1ObserveOccurrence_deferred_expires
    {sm1s : List SM1Record} {r0 : SM1Record} {bounds : NonEmptyList DeferralBound}
    {cert : PersistedAuthorityRecord} {originOcc newOcc : OccurrenceKey}
    {thresh : Nat} {hThresh : thresh ≥ 2}
    (hNd : (sm1s.map (·.source)).Nodup)
    (hMem : r0 ∈ sm1s)
    (hSt : r0.state = .deferredActive bounds cert originOcc)
    (hNotCov : sm1CoversOccurrence r0 newOcc = false) :
    ∃ r' trig,
      r' ∈ sm1ObserveOccurrence sm1s r0.source newOcc false thresh hThresh ∧
      r'.source = r0.source ∧
      r'.state = .deferredExpired bounds trig ∧
      r'.totalDistinctOccurrences ≥ 2 := by
  unfold sm1ObserveOccurrence
  have hFind : findSM1? sm1s r0.source = some r0 := by
    unfold findSM1?
    cases hf : sm1s.find? (fun r => r.source == r0.source) with
    | none =>
      have := List.find?_eq_none.mp hf r0 hMem
      simp at this
    | some x =>
      have hxIn := List.mem_of_find?_eq_some hf
      have hxSrc : x.source = r0.source := beq_iff_eq.mp (by simpa using List.find?_some hf)
      rw [mem_eq_of_map_nodup hNd hxIn hMem hxSrc]
  rw [hFind]; dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hNotCov, hSt]
  let updatedSeen := r0.seenOccurrences.appendList [newOcc]
  let updatedRec : SM1Record :=
    { r0 with state := .deferredActive bounds cert originOcc, seenOccurrences := updatedSeen }
  have hLenGe : updatedRec.totalDistinctOccurrences ≥ 2 := by
    unfold updatedRec updatedSeen SM1Record.totalDistinctOccurrences NonEmptyList.appendList NonEmptyList.length
    simp only [List.length_append, List.length_singleton]
    omega
  by_cases hCh : updatedRec.isChronicChurnActive = true
  · refine ⟨{ updatedRec with state := .deferredExpired bounds (.chronicChurnBreach updatedRec.unacknowledgedChurn updatedRec.churnThreshold) },
      .chronicChurnBreach updatedRec.unacknowledgedChurn updatedRec.churnThreshold, ?_, rfl, rfl, hLenGe⟩
    simpa only [updatedRec, updatedSeen, hCh, ↓reduceIte] using self_mem_upsertSM1 sm1s
      { updatedRec with state := .deferredExpired bounds (.chronicChurnBreach updatedRec.unacknowledgedChurn updatedRec.churnThreshold) }
  · refine ⟨{ updatedRec with state := .deferredExpired bounds (.recurrenceOnDistinctChange newOcc) },
      .recurrenceOnDistinctChange newOcc, ?_, rfl, rfl, hLenGe⟩
    simpa only [updatedRec, updatedSeen, Bool.eq_false_iff.mpr hCh, Bool.false_eq_true, ↓reduceIte] using self_mem_upsertSM1 sm1s
      { updatedRec with state := .deferredExpired bounds (.recurrenceOnDistinctChange newOcc) }

private theorem o6_part3_reviewSibling :
    ∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (report : ReviewStepReport) (f : ConfirmedDefectFinding)
      (r0 : SM1Record) (bounds : NonEmptyList DeferralBound) (cert : PersistedAuthorityRecord)
      (originOcc : OccurrenceKey) (cmds : List EffectCommand),
      Reachable ownership s →
      findBranchRunByRunId? s runId = some br →
      s.ledger.sm1.contains r0 = true →
      r0.source = f.source →
      r0.state = .deferredActive bounds cert originOcc →
      f.repairIntroduced = false →
      report.findings = [.confirmedDefect f] →
      step s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds) →
      (f.attributedChanges = originOcc →
        r0.seenOccurrences.contains originOcc = true →
        s'.ledger.sm1 = s.ledger.sm1) ∧
      (sm1CoversOccurrence r0 f.attributedChanges = false →
        br.defects.all (fun d => d.source != f.source || d.attributedChanges != f.attributedChanges) = true →
        ∃ r' trig, s'.ledger.sm1.contains r' = true ∧ r'.source = f.source ∧
          r'.state = .deferredExpired bounds trig) := by
  intro ownership s s' nowMs runId br report f r0 bounds cert originOcc cmds
    hReach hFind hR0In hR0Src hR0St hRepF hRep hStep
  have hInv := coreInv_of_reachable hReach
  obtain ⟨sIng, br1, openIds, br', hIng, _, hSm1Eq, _⟩ :=
    reviewStepReported_ingest_facts hReach hFind (confirmed := [f]) hRep (by simp) hStep
  have hObsSm1 : (recordNonDefectFindings s.ledger report.findings).sm1 = s.ledger.sm1 :=
    recordNonDefectFindings_sm1 s.ledger report.findings
  have hR0Mem : r0 ∈ s.ledger.sm1 := List.contains_iff_mem.mp hR0In
  unfold ingestConfirmedDefects at hIng
  rcases hEff : effectiveChurnThreshold { br with lastObservedChangedPaths := report.allChangedPaths.toList } with ⟨thresh, hThresh⟩
  rw [hEff] at hIng; dsimp only at hIng
  unfold ingestConfirmedDefectsLoop at hIng
  cases hSingle : ingestSingleConfirmedDefect s (recordNonDefectFindings s.ledger report.findings)
      { br with lastObservedChangedPaths := report.allChangedPaths.toList } report.headSha thresh hThresh
      { defects := br.defects, sm1s := (recordNonDefectFindings s.ledger report.findings).sm1,
        staged := br.stagedClosures, sibRuns := s.branchRuns,
        totalObs := (recordNonDefectFindings s.ledger report.findings).totalConfirmedDefectsObserved, openIds := [] } f with
  | error _ => rw [hSingle] at hIng; cases hIng
  | ok a1 =>
    rw [hSingle] at hIng; dsimp only [ingestConfirmedDefectsLoop] at hIng
    cases hIng
    rw [hSm1Eq]; dsimp only
    unfold ingestSingleConfirmedDefect at hSingle
    rw [hObsSm1] at hSingle; dsimp +zetaHave only at hSingle
    split at hSingle
    · cases hSingle
    · split at hSingle
      · cases hSingle
      · split at hSingle
        · cases hSingle
        · split at hSingle
          · cases hSingle
          · constructor
            · intro hOccEq hSeen
              cases hMatch : br.defects.find? (fun d => defectMatchesFinding d f) with
              | some existing =>
                rw [hMatch] at hSingle; dsimp only at hSingle
                split at hSingle
                · cases hSingle; dsimp only
                  split
                  · have hExSrc : existing.source = f.source := by
                      have hm := List.find?_some hMatch
                      unfold defectMatchesFinding at hm
                      simp only [Bool.and_eq_true] at hm
                      exact beq_iff_eq.mp hm.1.1.1
                    have hFindSm : findSM1? s.ledger.sm1 existing.source = some r0 := by
                      rw [hExSrc, ← hR0Src]
                      unfold findSM1?
                      cases hf : s.ledger.sm1.find? (fun r => r.source == r0.source) with
                      | none => have := List.find?_eq_none.mp hf r0 hR0Mem; simp at this
                      | some x =>
                        have hxIn := List.mem_of_find?_eq_some hf
                        have hxSrc : x.source = r0.source := beq_iff_eq.mp (by simpa using List.find?_some hf)
                        rw [mem_eq_of_map_nodup hInv.sm1SourcesNodup hxIn hR0Mem hxSrc]
                    rw [hFindSm]; dsimp only; rw [hR0St]
                  · rfl
                · cases hSingle; rfl
              | none =>
                rw [hMatch] at hSingle; dsimp only at hSingle
                split at hSingle
                · cases hSingle
                · cases hSingle; dsimp only
                  have hObsEq : sm1ObserveOccurrence s.ledger.sm1 f.source f.attributedChanges f.repairIntroduced thresh hThresh = s.ledger.sm1 := by
                    rw [← hR0Src, hOccEq, hRepF]
                    exact sm1ObserveOccurrence_same_seen_unchanged hInv.sm1SourcesNodup hR0Mem (sm1CoversOccurrence_of_contains hSeen)
                  rw [hObsEq]
                  have hFindSm : findSM1? s.ledger.sm1 f.source = some r0 := by
                    rw [← hR0Src]
                    unfold findSM1?
                    cases hf : s.ledger.sm1.find? (fun r => r.source == r0.source) with
                    | none => have := List.find?_eq_none.mp hf r0 hR0Mem; simp at this
                    | some x =>
                      have hxIn := List.mem_of_find?_eq_some hf
                      have hxSrc : x.source = r0.source := beq_iff_eq.mp (by simpa using List.find?_some hf)
                      rw [mem_eq_of_map_nodup hInv.sm1SourcesNodup hxIn hR0Mem hxSrc]
                  rw [hFindSm]; dsimp only; rw [hR0St]
            · intro hNotCov hNoMatch
              have hFindNone : br.defects.find? (fun d => defectMatchesFinding d f) = none := by
                apply List.find?_eq_none.mpr
                intro d hd
                have hall := List.all_eq_true.mp hNoMatch d hd
                unfold defectMatchesFinding
                simp only [Bool.or_eq_true, bne_iff_ne] at hall
                intro hEq
                simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                rcases hall with h1 | h2
                · exact h1 hEq.1.1.1
                · exact h2 hEq.1.1.2
              rw [hFindNone] at hSingle; dsimp only at hSingle
              split at hSingle
              · cases hSingle
              · cases hSingle; dsimp only
                obtain ⟨r', trig, hr'In, hr'Src, hr'St, _⟩ :=
                  sm1ObserveOccurrence_deferred_expires (thresh := thresh) (hThresh := hThresh)
                    hInv.sm1SourcesNodup hR0Mem hR0St hNotCov
                have hObs : sm1ObserveOccurrence s.ledger.sm1 f.source f.attributedChanges f.repairIntroduced thresh hThresh =
                    sm1ObserveOccurrence s.ledger.sm1 r0.source f.attributedChanges false thresh hThresh := by
                  rw [hR0Src, hRepF]
                rw [hObs]
                have hNdObs : ((sm1ObserveOccurrence s.ledger.sm1 r0.source f.attributedChanges false thresh hThresh).map (·.source)).Nodup :=
                  (sm1ObserveOccurrence_spec (occ := f.attributedChanges) (repairIntroduced := false)
                    (threshold := thresh) (hThresh := hThresh) hInv.sm1SourcesNodup hInv.sm1SeenNodup).1
                have hFindObs : findSM1? (sm1ObserveOccurrence s.ledger.sm1 r0.source f.attributedChanges false thresh hThresh) f.source = some r' := by
                  have hSrcF : f.source = r'.source := (hr'Src.trans hR0Src).symm
                  rw [hSrcF]
                  unfold findSM1?
                  cases hf : (sm1ObserveOccurrence s.ledger.sm1 r0.source f.attributedChanges false thresh hThresh).find? (fun r => r.source == r'.source) with
                  | none => have := List.find?_eq_none.mp hf r' hr'In; simp at this
                  | some x =>
                    have hxIn := List.mem_of_find?_eq_some hf
                    have hxSrc : x.source = r'.source := beq_iff_eq.mp (by simpa using List.find?_some hf)
                    exact congrArg some (mem_eq_of_map_nodup hNdObs hxIn hr'In hxSrc)
                rw [hFindObs]; dsimp only; rw [hr'St]
                exact ⟨r', trig, List.contains_iff_mem.mpr hr'In, hr'Src.trans hR0Src, hr'St⟩

private theorem o8_part1_approveCleanNoSurface :
    ∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (cmds : List EffectCommand) (br : BranchRunState) (rs : NonEmptyList ParkingReason)
      (headSha : CommitSha) (rem : List CheckStep) (owner : OwnerAuthorityProof),
      Reachable ownership s →
      findBranchRunByRunId? s runId = some br →
      br.phase = .parkedForOwner rs (.clearVerifyNoSurface headSha rem) →
      step s nowMs (.ownerDecided (some runId) (.approveCleanNoSurface owner)) = .ok (.appended s' cmds) →
      ∃ br', findBranchRunByRunId? s' runId = some br' ∧
        (phasePendingRecheck br'.phase).contains .verify = false ∧
        (∀ rs' h' r', br'.phase ≠ .parkedForOwner rs' (.resumeSweepStep .verify h' r')) := by
  intro ownership s s' nowMs runId cmds br rs headSha rem owner hReach hFind hPh hStep
  have hInv := coreInv_of_reachable hReach
  have hPost := step_preserves hInv hStep
  have hReq : requireBranchRun s runId = .ok br := by unfold requireBranchRun; rw [hFind]
  have hBrIn : br ∈ s.branchRuns := requireBranchRun_mem hReq
  have hBrRid : br.runId = runId := requireBranchRun_runId hReq
  have hLintIn : rem.contains .lint = true :=
    (hInv.branchRunsValid br hBrIn).2.2.2.2.2.2.2.2.2.2.1 rs headSha rem hPh
  unfold step at hStep; dsimp only [eraseToPersistedEvent, eraseOwnerDecision] at hStep
  split at hStep
  · cases hStep
  · unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleOwnerDecided at hStep; dsimp only at hStep
      rw [hReq] at hStep; dsimp only at hStep
      unfold handleApproveCleanNoSurface at hStep
      split at hStep
      · cases hStep
      · rw [hPh] at hStep; dsimp only at hStep
        cases hAdv : advanceAfterCleanStep s.branchRuns s.ledger (s.seqNo + 1) br .verify rem headSha nowMs with
        | error _ => rw [hAdv] at hStep; cases hStep
        | ok res =>
          rcases res with ⟨led', br', cs⟩
          rw [hAdv] at hStep; cases hStep
          have hLintRem : (removeCheckStep rem .verify).contains .lint = true := by
            rw [removeCheckStep_contains]
            exact Bool.and_eq_true _ _ |>.mpr ⟨hLintIn, by decide⟩
          have hNoVer : (normalizeCheckSteps (removeCheckStep rem .verify)).contains .verify = false := by
            apply Bool.eq_false_iff.mpr
            intro hv
            rw [normalizeCheckSteps_contains_iff, removeCheckStep_contains] at hv
            simp at hv
          have hNextSome : ∃ st', nextSweepStep? (normalizeCheckSteps (removeCheckStep rem .verify)) = some st' := by
            unfold nextSweepStep?
            cases hl : normalizeCheckSteps (normalizeCheckSteps (removeCheckStep rem .verify)) with
            | nil =>
              have hMem : CheckStep.lint ∈ normalizeCheckSteps (normalizeCheckSteps (removeCheckStep rem .verify)) := by
                rw [mem_normalizeCheckSteps_iff, mem_normalizeCheckSteps_iff]
                exact List.contains_iff_mem.mp hLintRem
              rw [hl] at hMem; cases hMem
            | cons st' _ => exact ⟨st', rfl⟩
          have hAdvProps : br'.runId = br.runId ∧
              (phasePendingRecheck br'.phase).contains .verify = false ∧
              (∀ rs' h' r', br'.phase ≠ .parkedForOwner rs' (.resumeSweepStep .verify h' r')) := by
            unfold advanceAfterCleanStep enterSweepStep at hAdv
            simp only [Bool.false_eq_true, ↓reduceIte] at hAdv
            obtain ⟨st', hst'⟩ := hNextSome
            rw [hst'] at hAdv
            cases st' with
            | rebase =>
              dsimp only at hAdv
              cases hpol : br.policy with
              | none => rw [hpol] at hAdv; cases hAdv
              | some pol =>
                rw [hpol] at hAdv; cases hAdv
                exact ⟨rfl, hNoVer, fun _ _ _ hc => by cases hc⟩
            | review | document | verify | lint =>
              dsimp only at hAdv
              split at hAdv
              · cases hAdv
              · cases hAdv
                exact ⟨rfl, hNoVer, fun _ _ _ hc => by cases hc⟩
          refine ⟨{ resetRoundIfWorking nowMs br' with lastActivityAtMs := nowMs }, ?_, ?_, ?_⟩
          · have hRid' : ({ resetRoundIfWorking nowMs br' with lastActivityAtMs := nowMs } : BranchRunState).runId = runId := by
              unfold resetRoundIfWorking; split <;> exact hAdvProps.1.trans hBrRid
            rw [← hRid']
            exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
          · unfold resetRoundIfWorking; split <;> exact hAdvProps.2.1
          · unfold resetRoundIfWorking; split <;> exact hAdvProps.2.2

private theorem o11_part1_cleanSetImmunity :
    ∀ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState) (pol : TrustedPolicySnapshot)
      (headSha : CommitSha) (nowMs : Nat),
      Reachable ownership s →
      s.branchRuns.contains br = true →
      br.policy = some pol →
      br.defects = [] →
      br.stagedClosures = [] →
      br.phase = .sweeping .lint [.lint] headSha →
      s.lastTimestampMs <= nowMs →
      ∃ s' cmds br' pend,
        step s nowMs (.cleanStepCompleted br.runId .lint headSha) = .ok (.appended s' cmds) ∧
        findBranchRunByRunId? s' br.runId = some br' ∧
        br'.phase = .awaitingEffect pend (.afterPublishFacts headSha) := by
  intro ownership s br pol headSha nowMs hReach hBrIn _hPol hDefNil hStgNil hPh hTs
  have hInv := coreInv_of_reachable hReach
  have hBrMem : br ∈ s.branchRuns := List.contains_iff_mem.mp hBrIn
  have hFind : findBranchRunByRunId? s br.runId = some br :=
    findBranchRunByRunId?_of_mem_coreInv hInv hBrMem
  have hReq : requireBranchRun s br.runId = .ok br := by
    unfold requireBranchRun; rw [hFind]
  have hNotLt : ¬(nowMs < s.lastTimestampMs) := Nat.not_lt.mpr hTs
  let cmd := EffectCommand.preparePublishFacts br.runId s.ledger.repo br.branch headSha
  let pend := mkPendingEffectAtSeq s.ledger.repo br.runId (s.seqNo + 1) .preparePublishFacts cmd
  let br1 : BranchRunState := { br with sweepsCompleted := br.sweepsCompleted + 1, stepResumeAttempts := 0 }
  let brOut : BranchRunState :=
    { br1 with
      phase := .awaitingEffect pend (.afterPublishFacts headSha)
      reconcileAttempts := 0
      stepResumeAttempts := 0
      stepStartedAtMs := nowMs
      lastActivityAtMs := nowMs }
  let s' : KernelState :=
    { ledger := s.ledger
      seqNo := s.seqNo + 1
      lastTimestampMs := nowMs
      branchRuns := upsertBranchRun s.branchRuns { brOut with lastActivityAtMs := nowMs } }
  have hStep : step s nowMs (.cleanStepCompleted br.runId .lint headSha) = .ok (.appended s' [pend.command]) := by
    unfold step stepPersisted handleCleanStepCompleted advanceAfterCleanStep enterSweepStep commitStagedClosures
    simp only [eraseToPersistedEvent, hNotLt, ↓reduceIte, hReq, hPh, bne_self_eq_false, Bool.false_eq_true,
      removeCheckStep, List.filter_cons, List.filter_nil, normalizeCheckSteps, CheckStep.allCore,
      List.contains_nil, nextSweepStep?, List.head?_nil, hStgNil, List.isEmpty_nil, hDefNil,
      collectUnresolvedParkingReasons, List.foldl_nil, List.nil_append, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.reverse_nil, NonEmptyList.ofList?, finalizeTransition,
      s', brOut, br1, pend, cmd]
  have hPost := step_preserves hInv hStep
  have hFind' : findBranchRunByRunId? s' br.runId = some { brOut with lastActivityAtMs := nowMs } := by
    have hRidEq : ({ brOut with lastActivityAtMs := nowMs } : BranchRunState).runId = br.runId := rfl
    rw [← hRidEq]
    exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
  exact ⟨s', [pend.command], { brOut with lastActivityAtMs := nowMs }, pend, hStep, hFind', rfl⟩

private def notElimOrDefer (st : SM1State) : Prop :=
  (∀ f c h, st ≠ .eliminatedUpstream f c h) ∧
  (∀ b c o, st ≠ .deferredActive b c o)

private def noSysProp (p : PersistedClosureProposal) : Prop :=
  match p.systemicAction with
  | .proposeDeferredWithinBounds _ | .proposeEliminatedUpstream _ _ => False
  | _ => True

private theorem evalKeepStandingSystemic_preserves_notElimOrDefer
    {led : RepoLedger} {d : ChangeDefect} {sm : SM1Record} {authors elimAuthors : List ActorId}
    {sm1s expSm1s : List SM1Record} {src : DefectSource}
    (hSm : ∀ r ∈ sm1s, r.source = src → notElimOrDefer r.state)
    (hExp : ∀ r ∈ expSm1s, r.source = src → notElimOrDefer r.state) :
    let res := evalKeepStandingSystemic led d sm authors elimAuthors sm1s expSm1s
    (∀ r ∈ res.sm1s, r.source = src → notElimOrDefer r.state) ∧
    (∀ r ∈ res.expirySm1s, r.source = src → notElimOrDefer r.state) := by
  unfold evalKeepStandingSystemic
  have hUp : ∀ (xs : List SM1Record) (rec : SM1Record),
      (∀ r ∈ xs, r.source = src → notElimOrDefer r.state) →
      notElimOrDefer rec.state →
      ∀ r ∈ upsertSM1 xs rec, r.source = src → notElimOrDefer r.state := by
    intro xs rec hxs hrec r hr hsr
    rcases mem_upsertSM1_iff r hr with rfl | ⟨hOld, _⟩
    · exact hrec
    · exact hxs r hOld hsr
  have hUpIf : ∀ (b : Bool) (xs : List SM1Record) (rec : SM1Record),
      (∀ r ∈ xs, r.source = src → notElimOrDefer r.state) →
      notElimOrDefer rec.state →
      ∀ r ∈ (if b = true then upsertSM1 xs rec else xs), r.source = src → notElimOrDefer r.state := by
    intro b xs rec hxs hrec
    cases b with
    | true => exact hUp xs rec hxs hrec
    | false => exact hxs
  cases sm.state with
  | defectDetected => exact ⟨hSm, hExp⟩
  | deferredExpired _ _ => exact ⟨hSm, hExp⟩
  | eliminationFalsified _ _ => exact ⟨hSm, hExp⟩
  | reopenedByOwner _ _ _ => exact ⟨hSm, hExp⟩
  | ownerAcceptedRisk _ _ =>
    dsimp only; split <;> exact ⟨hSm, hExp⟩
  | eliminatedUpstream forms cert sha =>
    dsimp only
    split
    · exact ⟨hUp _ _ hSm ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩,
        hUpIf _ _ _ hExp ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩⟩
    · split
      · exact ⟨hSm, hExp⟩
      · split
        · exact ⟨hUp _ _ hSm ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩,
            hUpIf _ _ _ hExp ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩⟩
        · exact ⟨hSm, hExp⟩
  | deferredActive bounds cert orig =>
    dsimp only
    split
    · split <;> exact ⟨hSm, hExp⟩
    · exact ⟨hUp _ _ hSm ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩,
        hUpIf _ _ _ hExp ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩⟩

private theorem evaluateSingleProposal_no_elim_or_defer
    {runs : List BranchRunState} {led : RepoLedger} {br : BranchRunState} {hSha : CommitSha}
    {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record} {p : PersistedClosureProposal}
    {res : ProposalEvalOutcome} {src : DefectSource}
    (hpSys : noSysProp p)
    (hSm : ∀ r ∈ sm1s, r.source = src → notElimOrDefer r.state)
    (hExp : ∀ r ∈ expSm1s, r.source = src → notElimOrDefer r.state)
    (he : evaluateSingleProposal runs led br hSha defs sm1s expSm1s p = .ok res) :
    (∀ r ∈ res.sm1s, r.source = src → notElimOrDefer r.state) ∧
    (∀ r ∈ res.expirySm1s, r.source = src → notElimOrDefer r.state) := by
  unfold evaluateSingleProposal at he
  dsimp +zetaHave only at he
  split at he
  · cases he
  · split at he
    · cases he
    · split at he
      · cases he
      · rename_i sm _
        split at he
        · cases he
        · split at he
          · cases he
          · rename_i sysRes hSys
            cases he; dsimp only
            unfold evalSystemicProposal at hSys
            split at hSys
            · cases hSys; exact ⟨hSm, hExp⟩
            · cases hAct : p.systemicAction with
              | proposeEliminatedUpstream _ _ => unfold noSysProp at hpSys; rw [hAct] at hpSys; exact hpSys.elim
              | proposeDeferredWithinBounds _ => unfold noSysProp at hpSys; rw [hAct] at hpSys; exact hpSys.elim
              | keepStanding =>
                rw [hAct] at hSys; cases hSys
                exact evalKeepStandingSystemic_preserves_notElimOrDefer hSm hExp
              | requestOwnerAcceptedRisk rat =>
                rw [hAct] at hSys; dsimp only at hSys
                split at hSys
                · split at hSys
                  · cases hSys
                  · split at hSys
                    · cases hSys
                    · split at hSys
                      · cases hSys
                      · rename_i sm' sc hApp
                        cases hSys; dsimp only
                        have hStOar : notElimOrDefer sm'.state := by
                          unfold sm1ApplyOwnerAcceptedRisk at hApp
                          split at hApp
                          · cases hApp
                          · cases hsm : sm.state with
                            | eliminatedUpstream _ _ _ => rw [hsm] at hApp; cases hApp
                            | ownerAcceptedRisk _ _ =>
                              rw [hsm] at hApp; cases hApp
                              exact ⟨(fun _ _ _ hc => by rw [hsm] at hc; cases hc), (fun _ _ _ hc => by rw [hsm] at hc; cases hc)⟩
                            | defectDetected | eliminationFalsified _ _ | deferredActive _ _ _ | deferredExpired _ _ | reopenedByOwner _ _ _ =>
                              rw [hsm] at hApp; cases hApp
                              exact ⟨(fun _ _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
                        refine ⟨fun r hr hsr => ?_, hExp⟩
                        rcases mem_upsertSM1_iff r hr with rfl | ⟨hOld, _⟩
                        · exact hStOar
                        · exact hSm r hOld hsr
                · cases hSys; exact ⟨hSm, hExp⟩

private theorem foldStagedProposals_no_elim_or_defer
    {runs : List BranchRunState} {led : RepoLedger} {br : BranchRunState} {hSha : CommitSha}
    {allowStale : Bool} {newIds : List DefectId} {acc acc' : StagedFoldAcc}
    {ps : List PersistedClosureProposal} {src : DefectSource}
    (hNoSys : ∀ p ∈ ps, noSysProp p)
    (hSm : ∀ r ∈ acc.sm1s, r.source = src → notElimOrDefer r.state)
    (hExp : ∀ r ∈ acc.expSm1s, r.source = src → notElimOrDefer r.state)
    (hFold : foldStagedProposals runs led br hSha allowStale newIds acc ps = .ok acc') :
    (∀ r ∈ acc'.sm1s, r.source = src → notElimOrDefer r.state) ∧
    (∀ r ∈ acc'.expSm1s, r.source = src → notElimOrDefer r.state) := by
  induction ps generalizing acc with
  | nil => cases hFold; exact ⟨hSm, hExp⟩
  | cons p rest ih =>
    unfold foldStagedProposals at hFold
    cases he : evaluateSingleProposal runs led br hSha acc.defs acc.sm1s acc.expSm1s p with
    | error e =>
      rw [he] at hFold; dsimp only at hFold
      split at hFold
      · split at hFold
        · rename_i pr _
          exact ih (acc := { acc with parkReasons := acc.parkReasons ++ [pr], conflictingIds := acc.conflictingIds ++ [p.defectId] })
            (fun q hq => hNoSys q (List.mem_cons_of_mem _ hq)) hSm hExp hFold
        · cases hFold
      · cases hFold
    | ok res =>
      rw [he] at hFold; dsimp only at hFold
      have hStepPres := evaluateSingleProposal_no_elim_or_defer (hNoSys p List.mem_cons_self) hSm hExp he
      exact ih (acc := _) (fun q hq => hNoSys q (List.mem_cons_of_mem _ hq)) hStepPres.1 hStepPres.2 hFold

private theorem evaluateSingleProposal_imm_noSys
    {runs : List BranchRunState} {led : RepoLedger} {br : BranchRunState} {hSha : CommitSha}
    {defs : List ChangeDefect} {sm1s expSm1s : List SM1Record} {p : PersistedClosureProposal}
    {res : ProposalEvalOutcome}
    (he : evaluateSingleProposal runs led br hSha defs sm1s expSm1s p = .ok res)
    (hImm : res.isImmediateOwnerOnly = true) :
    noSysProp p := by
  unfold evaluateSingleProposal at he
  dsimp +zetaHave only at he
  split at he
  · cases he
  · split at he
    · cases he
    · split at he
      · cases he
      · split at he
        · cases he
        · split at he
          · cases he
          · cases he
            unfold noSysProp
            cases hAct : p.systemicAction with
            | keepStanding | requestOwnerAcceptedRisk _ => trivial
            | proposeDeferredWithinBounds _ | proposeEliminatedUpstream _ _ =>
              simp [hAct] at hImm

private theorem foldStagedProposals_imm_noSys
    {runs : List BranchRunState} {led : RepoLedger} {br : BranchRunState} {hSha : CommitSha}
    {allowStale : Bool} {newIds : List DefectId} {acc acc' : StagedFoldAcc}
    {ps : List PersistedClosureProposal}
    (hAcc : ∀ p ∈ acc.immediateOwnerProps, noSysProp p)
    (hFold : foldStagedProposals runs led br hSha allowStale newIds acc ps = .ok acc') :
    ∀ p ∈ acc'.immediateOwnerProps, noSysProp p := by
  induction ps generalizing acc with
  | nil => cases hFold; exact hAcc
  | cons p rest ih =>
    unfold foldStagedProposals at hFold
    cases he : evaluateSingleProposal runs led br hSha acc.defs acc.sm1s acc.expSm1s p with
    | error e =>
      rw [he] at hFold; dsimp only at hFold
      split at hFold
      · split at hFold
        · rename_i pr _
          exact ih (acc := { acc with parkReasons := acc.parkReasons ++ [pr], conflictingIds := acc.conflictingIds ++ [p.defectId] })
            hAcc hFold
        · cases hFold
      · cases hFold
    | ok res =>
      rw [he] at hFold; dsimp only at hFold
      refine ih (acc := _) (fun q hq => ?_) hFold
      dsimp only at hq
      cases hImm : res.isImmediateOwnerOnly with
      | false =>
        simp only [hImm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hq
        exact hAcc q hq
      | true =>
        have hIf : ∀ (b : Bool), q ∈ (if b = true then acc.immediateOwnerProps ++ [p] else acc.immediateOwnerProps) → noSysProp q := by
          intro b h
          cases b with
          | false => exact hAcc q h
          | true =>
            rcases List.mem_append.mp h with hOld | hNew
            · exact hAcc q hOld
            · rw [List.mem_singleton.mp hNew]
              exact evaluateSingleProposal_imm_noSys he hImm
        exact hIf _ hq

private theorem applyImmediateOwnerProposals_preserves_notElimOrDefer
    {runs : List BranchRunState} {led led' : RepoLedger} {br br' : BranchRunState}
    {hSha : CommitSha} {ps : List PersistedClosureProposal} {src : DefectSource}
    (hNoSys : ∀ p ∈ ps, noSysProp p)
    (hSm : ∀ r ∈ led.sm1, r.source = src → notElimOrDefer r.state)
    (hApp : applyImmediateOwnerProposals runs led br hSha ps = .ok (led', br')) :
    ∀ r ∈ led'.sm1, r.source = src → notElimOrDefer r.state := by
  induction ps generalizing led br with
  | nil => cases hApp; exact hSm
  | cons p rest ih =>
    unfold applyImmediateOwnerProposals at hApp
    cases he : evaluateSingleProposal (upsertBranchRun runs br) led br hSha br.defects led.sm1 led.sm1 p with
    | error _ => rw [he] at hApp; cases hApp
    | ok res =>
      rw [he] at hApp; dsimp only at hApp
      split at hApp
      · cases hApp
      · have hStep := (evaluateSingleProposal_no_elim_or_defer (hNoSys p List.mem_cons_self) hSm hSm he).1
        exact ih (fun q hq => hNoSys q (List.mem_cons_of_mem _ hq)) hStep hApp

private theorem o15_part1_noPrematureSM1 :
    ∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (props : NonEmptyList ClosureProposal) (cmds : List EffectCommand)
      (rem : List CheckStep) (headSha : CommitSha),
      Reachable ownership s →
      findBranchRunByRunId? s runId = some br →
      ((∃ ids, br.phase = .firstPrinciplesRCA ids rem headSha) ∨
       (∃ rs, br.phase = .parkedForOwner rs (.resumeTwoPartClosure headSha rem))) →
      props.all (fun p => p.certifier.asOwner?.isNone) = true →
      step s nowMs (.submitClosureProposals runId props) = .ok (.appended s' cmds) →
      ∀ r r', s.ledger.sm1.contains r = true → s'.ledger.sm1.contains r' = true →
        r.source = r'.source → r.state = .defectDetected →
        (∀ f c h, r'.state ≠ .eliminatedUpstream f c h) ∧
        (∀ b c o, r'.state ≠ .deferredActive b c o) := by
  intro ownership s s' nowMs runId br props cmds rem headSha hReach hFind hPhOr _hNonOwn hStep
    r r' hRIn hR'In hSrcEq hRSt
  have hInv := coreInv_of_reachable hReach
  have hRMem : r ∈ s.ledger.sm1 := List.contains_iff_mem.mp hRIn
  have hR'Mem : r' ∈ s'.ledger.sm1 := List.contains_iff_mem.mp hR'In
  have hSame : s'.ledger.sm1 = s.ledger.sm1 → notElimOrDefer r'.state := by
    intro hEq
    rw [hEq] at hR'Mem
    have hEqR := mem_eq_of_map_nodup hInv.sm1SourcesNodup hR'Mem hRMem hSrcEq.symm
    subst hEqR; rw [hRSt]
    exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  have hExpGoal : ∀ expSm1s, sm1ExpStepS s s.ledger.sm1 expSm1s → s'.ledger.sm1 = expSm1s → notElimOrDefer r'.state := by
    intro expSm1s hExp hEq
    rw [hEq] at hR'Mem
    rcases hExp.2.2 r' hR'Mem with hIn | ⟨_, _, _, _, _, _, (⟨_, _, hst, _⟩ | ⟨_, _, hst, _⟩)⟩
    · have hEqR := mem_eq_of_map_nodup hInv.sm1SourcesNodup hIn hRMem hSrcEq.symm
      subst hEqR; rw [hRSt]
      exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    · rw [hst]; exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    · rw [hst]; exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  have hInitNotED : ∀ r0 ∈ s.ledger.sm1, r0.source = r.source → notElimOrDefer r0.state := by
    intro r0 h0 hsr0
    have hEqR := mem_eq_of_map_nodup hInv.sm1SourcesNodup h0 hRMem hsr0
    subst hEqR; rw [hRSt]
    exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  unfold step at hStep; dsimp only [eraseToPersistedEvent] at hStep
  split at hStep
  · cases hStep
  · unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleSubmitClosureProposals at hStep
      have hReq : requireBranchRun s runId = .ok br := by unfold requireBranchRun; rw [hFind]
      have hBrIn : br ∈ s.branchRuns := requireBranchRun_mem hReq
      have hNt : br.phase.isTerminal = false := by
        rcases hPhOr with ⟨_, hPh⟩ | ⟨_, hPh⟩ <;> rw [hPh] <;> rfl
      rw [hReq] at hStep; dsimp only at hStep
      have hPhStep : ∀ (wasParked : Bool) (priorReasons : List ParkingReason),
          ((let persistedProps : NonEmptyList PersistedClosureProposal := props.map eraseClosureProposal
           let propIds := persistedProps.toList.map (·.defectId)
           if propIds.eraseDups.length != propIds.length then
             .error (.duplicateDefectProposal "duplicate defectId within submitClosureProposals batch")
           else
             let priorEffortReasons := priorReasons.filter fun
               | .boundedEffortExhausted _ | .autoFixBudgetExhausted _ | .externalFixRequired _ _ => true
               | _ => false
             let priorStaged := br.stagedClosures.filter fun p => !propIds.contains p.defectId
             let combined := orderProposalsForEval (priorStaged ++ persistedProps.toList)
             let fixersCheck :=
               allExcept
                 (fun prop =>
                   match prop.fixerActor with
                   | some fx => validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fx] (some (br, combined))
                   | none => .ok ())
                 combined
             match fixersCheck with
             | .error err => .error err
             | .ok () =>
               match foldStagedProposals s.branchRuns s.ledger br headSha false propIds (initStagedFoldAcc s.ledger br) combined with
               | .error err => .error err
               | .ok acc =>
                 if !priorEffortReasons.isEmpty && acc.anyNewNonOwner then
                   let unresolvedRes :=
                     if rem.isEmpty then .ok (collectUnresolvedParkingReasons s.ledger.sm1 br.defects)
                     else collectUnresolvedWithStaged s.branchRuns s.ledger br headSha br.stagedClosures
                   match unresolvedRes with
                   | .error err => .error err
                   | .ok unresolved =>
                     let keptReasons := (priorEffortReasons ++ unresolved).eraseDups
                     let rs := (NonEmptyList.ofList? keptReasons).getD (NonEmptyList.singleton (.boundedEffortExhausted .review))
                     .ok (finalizeTransition s s.ledger
                       { br with
                         phase := .parkedForOwner rs (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
                         stepStartedAtMs := nowMs } nowMs [])
                 else
                   let allReasons := (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups
                   match NonEmptyList.ofList? allReasons with
                   | some specRs =>
                     parkSubmitProposals s br headSha rem nowMs acc.expSm1s acc.parkReasons specRs
                   | none =>
                     let nextStaged := orderProposalsForEval acc.stagedProps
                     match acc.firstUnverified? with
                     | some (src, forms, landedSha, certRec, churnAck) =>
                       match applyImmediateOwnerProposals s.branchRuns s.ledger br headSha acc.immediateOwnerProps with
                       | .error err => .error err
                       | .ok (curLed, curBr) =>
                         let stagedFixers := (nextStaged.filterMap (·.fixerActor)).eraseDups
                         let postFixCheck :=
                           if stagedFixers.isEmpty then .ok ()
                           else
                             let sPost : KernelState := { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns curBr }
                             validateActorsCompatibleWithExistingCertifiers sPost (curBr.changes.map (·.changeId)) stagedFixers (some (curBr, nextStaged))
                         match postFixCheck with
                         | .error err => .error err
                         | .ok () =>
                           let cmd := EffectCommand.verifyUpstreamCommit curBr.runId curLed.repo src landedSha headSha
                           let pend := mkPendingEffectAtSeq curLed.repo curBr.runId (s.seqNo + 1) .verifyUpstreamCommit cmd
                           let verifyRem := if !acc.repairDefectIds.isEmpty && !rem.isEmpty then rem else CheckStep.allCore
                           let tgt := EffectResumeTarget.afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha verifyRem
                           .ok (finalizeTransition s curLed
                             { curBr with
                               stagedClosures := nextStaged
                               phase := .awaitingEffect pend tgt
                               reconcileAttempts := 0
                               stepStartedAtMs := nowMs
                               roundStartedAtMs := if wasParked then nowMs else curBr.roundStartedAtMs } nowMs [pend.command])
                     | none =>
                       if !acc.repairDefectIds.isEmpty then
                         dispatchSubmitRepair s br headSha rem (s.seqNo + 1) nowMs acc nextStaged
                       else
                         match applyImmediateOwnerProposals s.branchRuns s.ledger br headSha acc.immediateOwnerProps with
                         | .error err => .error err
                         | .ok (curLed, curBr) =>
                           let brWithStaged := { curBr with stagedClosures := nextStaged }
                           let needsFullRecheck :=
                             rem.isEmpty &&
                             nextStaged.any (stagedProposalNeedsFullRecheck curLed.repo curBr.defects)
                           let nextRecheck := if needsFullRecheck then CheckStep.allCore else rem
                           match enterSweepStep s.branchRuns curLed (s.seqNo + 1) brWithStaged nextRecheck headSha nowMs with
                           | .error err => .error err
                           | .ok (led', br', cmds) =>
                             let brFinal := if wasParked then resetRoundIfWorking nowMs br' else br'
                             .ok (finalizeTransition s led' brFinal nowMs cmds)) :
            Except DomainRejection StepJournalDisposition) =
          .ok (.appended s' cmds) → notElimOrDefer r'.state := by
        intro wasParked priorReasons hStep
        dsimp +zetaHave only at hStep
        let persistedProps : NonEmptyList PersistedClosureProposal := props.map eraseClosureProposal
        let propIds := persistedProps.toList.map (·.defectId)
        let priorStaged := br.stagedClosures.filter fun p => !propIds.contains p.defectId
        let combined := orderProposalsForEval (priorStaged ++ persistedProps.toList)
        split at hStep
        · cases hStep
        · rename_i hLenEq
          split at hStep
          · cases hStep
          · cases hFold : foldStagedProposals s.branchRuns s.ledger br headSha false propIds
                (initStagedFoldAcc s.ledger br) combined with
            | error _ => rw [hFold] at hStep; cases hStep
            | ok acc =>
              rw [hFold] at hStep; dsimp only at hStep
              have hImmNoSys : ∀ p ∈ acc.immediateOwnerProps, noSysProp p :=
                foldStagedProposals_imm_noSys (fun _ h => by cases h) hFold
              have hNdComb : (combined.map (·.defectId)).Nodup := by
                apply orderProposalsForEval_nodup
                have hNdNew : (persistedProps.toList.map (·.defectId)).Nodup := by
                  have hLenProp : persistedProps.toList.length = propIds.length := by simp [propIds]
                  have hEq : propIds.eraseDups.length = propIds.length := by
                    rw [← hLenProp]
                    exact beq_iff_eq.mp (by simpa [bne] using hLenEq)
                  exact (eraseDups_length_eq_iff_nodup propIds).mp hEq
                have hNdPr : (priorStaged.map (·.defectId)).Nodup := by
                  by_cases hStgEmp : br.stagedClosures = []
                  · simp [priorStaged, hStgEmp]
                  · exact nodup_map_filter ((hInv.branchRunsValid br hBrIn).2.2.2.2.2.2.2.1 hStgEmp).2.1
                rw [List.map_append]
                refine List.nodup_append.mpr ⟨hNdPr, hNdNew, fun id hInPr id2 hInNew hEq => ?_⟩
                subst hEq
                obtain ⟨p, hpIn, rfl⟩ := List.mem_map.mp hInPr
                have hF := (List.mem_filter.mp hpIn).2
                simp at hF
                exact hF hInNew
              have hFoldSpec := foldStagedProposals_init_preserves hInv hBrIn hNt hNdComb hFold
              split at hStep
              · split at hStep
                · cases hStep
                · cases hStep; exact hSame rfl
              · split at hStep
                · unfold parkSubmitProposals at hStep; dsimp +zetaHave only at hStep
                  split at hStep
                  · cases hStep
                  · cases hStep; exact hExpGoal acc.expSm1s hFoldSpec.2.2.1 rfl
                · cases hu : acc.firstUnverified? with
                  | some tup =>
                    rw [hu] at hStep; dsimp only at hStep
                    cases hImm : applyImmediateOwnerProposals s.branchRuns s.ledger br headSha acc.immediateOwnerProps with
                    | error _ => rw [hImm] at hStep; cases hStep
                    | ok pair =>
                      rcases pair with ⟨curLed, curBr⟩
                      rw [hImm] at hStep; dsimp only at hStep
                      have hCurNotED := applyImmediateOwnerProposals_preserves_notElimOrDefer hImmNoSys hInitNotED hImm
                      split at hStep
                      · cases hStep
                      · cases hStep; exact hCurNotED r' hR'Mem hSrcEq.symm
                  | none =>
                    rw [hu] at hStep; dsimp only at hStep
                    split at hStep
                    · unfold dispatchSubmitRepair at hStep
                      cases hpol : br.policy with
                      | none => rw [hpol] at hStep; cases hStep
                      | some pol =>
                        rw [hpol] at hStep; dsimp +zetaHave only at hStep
                        split at hStep
                        · cases hImm : applyImmediateOwnerProposals s.branchRuns s.ledger br headSha acc.immediateOwnerProps with
                          | error _ => rw [hImm] at hStep; cases hStep
                          | ok pair =>
                            rcases pair with ⟨curLed, curBr⟩
                            rw [hImm] at hStep; cases hStep
                            exact applyImmediateOwnerProposals_preserves_notElimOrDefer hImmNoSys hInitNotED hImm r' hR'Mem hSrcEq.symm
                        · cases hfx : acc.firstFixer? with
                          | none => rw [hfx] at hStep; cases hStep
                          | some fx =>
                            rw [hfx] at hStep; dsimp only at hStep
                            cases hImm : applyImmediateOwnerProposals s.branchRuns s.ledger br headSha acc.immediateOwnerProps with
                            | error _ => rw [hImm] at hStep; cases hStep
                            | ok pair =>
                              rcases pair with ⟨curLed, curBr⟩
                              rw [hImm] at hStep; dsimp only at hStep
                              have hCurNotED := applyImmediateOwnerProposals_preserves_notElimOrDefer hImmNoSys hInitNotED hImm
                              split at hStep
                              · cases hStep
                              · split at hStep
                                · cases hStep
                                · rename_i lf bw cs hem
                                  cases hStep
                                  have hSmEq : lf.sm1 = curLed.sm1 := by
                                    unfold emitRepairCommitEffect at hem
                                    split at hem
                                    · cases hem
                                    · dsimp +zetaHave only at hem
                                      split at hem
                                      · cases hem
                                      · split at hem
                                        · cases hem
                                        · cases hem; exact recordFixerOnChanges_sm1 curLed fx _
                                  rw [hSmEq] at hR'Mem
                                  exact hCurNotED r' hR'Mem hSrcEq.symm
                    · cases hImm : applyImmediateOwnerProposals s.branchRuns s.ledger br headSha acc.immediateOwnerProps with
                      | error _ => rw [hImm] at hStep; cases hStep
                      | ok pair =>
                        rcases pair with ⟨curLed, curBr⟩
                        rw [hImm] at hStep; dsimp only at hStep
                        have hCurNotED := applyImmediateOwnerProposals_preserves_notElimOrDefer hImmNoSys hInitNotED hImm
                        let nextStaged := orderProposalsForEval acc.stagedProps
                        let needsFull := rem.isEmpty && nextStaged.any (stagedProposalNeedsFullRecheck curLed.repo curBr.defects)
                        let nextRecheck := if needsFull then CheckStep.allCore else rem
                        cases hEnt : enterSweepStep s.branchRuns curLed (s.seqNo + 1)
                            { curBr with stagedClosures := nextStaged } nextRecheck headSha nowMs with
                        | error _ => rw [hEnt] at hStep; cases hStep
                        | ok res =>
                          rcases res with ⟨led', br', cs⟩
                          rw [hEnt] at hStep; cases hStep
                          unfold enterSweepStep at hEnt; dsimp only at hEnt
                          cases hNext : nextSweepStep? (normalizeCheckSteps nextRecheck) with
                          | some st =>
                            rw [hNext] at hEnt
                            cases st with
                            | rebase =>
                              dsimp only at hEnt
                              cases hp1 : curBr.policy with
                              | none => rw [hp1] at hEnt; cases hEnt
                              | some _ => rw [hp1] at hEnt; cases hEnt; exact hCurNotED r' hR'Mem hSrcEq.symm
                            | review | document | verify | lint =>
                              dsimp only at hEnt
                              split at hEnt
                              · cases hEnt
                              · cases hEnt; exact hCurNotED r' hR'Mem hSrcEq.symm
                          | none =>
                            rw [hNext] at hEnt; dsimp only at hEnt
                            have hNeedsF : needsFull = false := by
                              cases hnf : needsFull with
                              | false => rfl
                              | true =>
                                have hEq : nextRecheck = CheckStep.allCore := by simp [nextRecheck, hnf]
                                rw [hEq] at hNext; cases hNext
                            have hRemEmp : rem.isEmpty = true := by
                              cases hr : rem with
                              | nil => rfl
                              | cons x xs =>
                                have hNe : nextRecheck = x :: xs := by simp [nextRecheck, hNeedsF, hr]
                                rw [hNe] at hNext
                                unfold nextSweepStep? at hNext
                                cases hl : normalizeCheckSteps (normalizeCheckSteps (x :: xs)) with
                                | nil =>
                                  have hm : x ∈ normalizeCheckSteps (normalizeCheckSteps (x :: xs)) := by
                                    rw [mem_normalizeCheckSteps_iff, mem_normalizeCheckSteps_iff]
                                    exact List.mem_cons_self
                                  rw [hl] at hm; cases hm
                                | cons _ _ => rw [hl] at hNext; cases hNext
                            have hAnyF : nextStaged.any (stagedProposalNeedsFullRecheck curLed.repo curBr.defects) = false := by
                              dsimp only [needsFull] at hNeedsF
                              rw [hRemEmp, Bool.true_and] at hNeedsF
                              exact hNeedsF
                            cases hCom : commitStagedClosures s.branchRuns curLed { curBr with stagedClosures := nextStaged } headSha with
                            | error _ => rw [hCom] at hEnt; cases hEnt
                            | ok out =>
                              rw [hCom] at hEnt
                              cases out with
                              | needsRepair _ => cases hEnt; exact hCurNotED r' hR'Mem hSrcEq.symm
                              | needsVerifyUpstream _ _ _ _ _ => cases hEnt; exact hCurNotED r' hR'Mem hSrcEq.symm
                              | committed ledC brC prs =>
                                dsimp only at hEnt
                                have hLedEq : led' = ledC := by
                                  split at hEnt <;> cases hEnt <;> rfl
                                rw [hLedEq] at hR'Mem
                                unfold commitStagedClosures at hCom; dsimp only at hCom
                                split at hCom
                                · cases hCom; exact hCurNotED r' hR'Mem hSrcEq.symm
                                · cases hF2 : foldStagedProposals s.branchRuns curLed { curBr with stagedClosures := nextStaged } headSha true []
                                      (initStagedFoldAcc curLed { curBr with stagedClosures := nextStaged }) (orderProposalsForEval nextStaged) with
                                  | error _ => rw [hF2] at hCom; cases hCom
                                  | ok acc2 =>
                                    rw [hF2] at hCom; dsimp +zetaHave only at hCom
                                    have hNoSys2 : ∀ p ∈ orderProposalsForEval nextStaged, noSysProp p := by
                                      intro p hp
                                      have hpIn : p ∈ nextStaged := (orderProposalsForEval_mem_iff nextStaged p).mp hp
                                      have hpF := List.any_eq_false.mp hAnyF p hpIn
                                      unfold stagedProposalNeedsFullRecheck at hpF
                                      unfold noSysProp
                                      cases hAct : p.systemicAction with
                                      | proposeDeferredWithinBounds _ => rw [hAct] at hpF; simp at hpF
                                      | proposeEliminatedUpstream _ _ => rw [hAct] at hpF; simp at hpF
                                      | keepStanding | requestOwnerAcceptedRisk _ => trivial
                                    obtain ⟨hSm2, hExp2⟩ := foldStagedProposals_no_elim_or_defer hNoSys2 hCurNotED hCurNotED hF2
                                    split at hCom
                                    · cases hCom; exact hExp2 r' hR'Mem hSrcEq.symm
                                    · split at hCom
                                      · cases hCom
                                      · split at hCom
                                        · cases hCom
                                        · split at hCom
                                          · cases hCom; exact hExp2 r' hR'Mem hSrcEq.symm
                                          · cases hCom; exact hSm2 r' hR'Mem hSrcEq.symm
      rcases hPhOr with ⟨ids, hPh⟩ | ⟨rs, hPh⟩
      · rw [hPh] at hStep; exact hPhStep false [] hStep
      · rw [hPh] at hStep; exact hPhStep true rs.toList hStep

private theorem sm1ObserveOccurrence_notCovered_ge2
    {sm1s : List SM1Record} {r0 : SM1Record} {occ : OccurrenceKey}
    {thresh : Nat} {hThresh : thresh ≥ 2}
    (hNd : (sm1s.map (·.source)).Nodup)
    (hMem : r0 ∈ sm1s)
    (hNotCov : sm1CoversOccurrence r0 occ = false) :
    ∃ r' ∈ sm1ObserveOccurrence sm1s r0.source occ false thresh hThresh,
      r'.source = r0.source ∧ r'.totalDistinctOccurrences ≥ 2 := by
  unfold sm1ObserveOccurrence
  have hFind : findSM1? sm1s r0.source = some r0 := by
    unfold findSM1?
    cases hf : sm1s.find? (fun r => r.source == r0.source) with
    | none => have := List.find?_eq_none.mp hf r0 hMem; simp at this
    | some x =>
      have hxIn := List.mem_of_find?_eq_some hf
      have hxSrc : x.source = r0.source := beq_iff_eq.mp (by simpa using List.find?_some hf)
      rw [mem_eq_of_map_nodup hNd hxIn hMem hxSrc]
  rw [hFind]; dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hNotCov]
  refine ⟨_, self_mem_upsertSM1 _ _, rfl, ?_⟩
  unfold SM1Record.totalDistinctOccurrences NonEmptyList.appendList NonEmptyList.length
  simp only [List.length_append, List.length_singleton]
  omega

private theorem o16_part3_reviewBatch :
    ∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (report : ReviewStepReport) (f1 f2 : ConfirmedDefectFinding)
      (src : DefectSource) (c1 c2 : ChangeId) (cmds : List EffectCommand),
      Reachable ownership s →
      findBranchRunByRunId? s runId = some br →
      c1 ≠ c2 →
      f1.source = src → f2.source = src →
      f1.attributedChanges = OccurrenceKey.normalize (NonEmptyList.singleton c1) →
      f2.attributedChanges = OccurrenceKey.normalize (NonEmptyList.singleton c2) →
      f1.repairIntroduced = false → f2.repairIntroduced = false →
      (∀ r0, findSM1? s.ledger.sm1 src = some r0 →
        r0.totalDistinctOccurrences >= 2 ∨
          !(sm1CoversOccurrence r0 f1.attributedChanges && sm1CoversOccurrence r0 f2.attributedChanges)) →
      br.defects.all (fun d =>
        d.source != src || (d.attributedChanges != f1.attributedChanges && d.attributedChanges != f2.attributedChanges)) = true →
      report.findings = [.confirmedDefect f1, .confirmedDefect f2] →
      step s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds) →
      ∃ br' d1 d2 r,
        findBranchRunByRunId? s' runId = some br' ∧
        br'.defects.contains d1 = true ∧ br'.defects.contains d2 = true ∧
        d1.defectId ≠ d2.defectId ∧
        d1.source = src ∧ d2.source = src ∧
        d1.attributedChanges = f1.attributedChanges ∧
        d2.attributedChanges = f2.attributedChanges ∧
        s'.ledger.sm1.contains r = true ∧ r.source = src ∧
        r.totalDistinctOccurrences >= 2 ∧
        (∀ r0 bounds cert,
          s.ledger.sm1.contains r0 = true →
          r0.source = src →
          r0.state = .deferredActive bounds cert f1.attributedChanges →
          r0.seenOccurrences.contains f2.attributedChanges = false →
          ∃ trig, r.state = .deferredExpired bounds trig) := by
  intro ownership s s' nowMs runId br report f1 f2 src c1 c2 cmds
    hReach hFind hcNe hf1s hf2s hf1o hf2o hrp1 hrp2 hCovPre hNoMatch hRep hStep
  have hInv := coreInv_of_reachable hReach
  obtain ⟨sIng, br1, openIds, br', hIng, hFind', hSm1Eq, hDefEq⟩ :=
    reviewStepReported_ingest_facts hReach hFind (confirmed := [f1, f2]) hRep (by simp) hStep
  have hObsSm1 : (recordNonDefectFindings s.ledger report.findings).sm1 = s.ledger.sm1 :=
    recordNonDefectFindings_sm1 s.ledger report.findings
  have hOccNe : f1.attributedChanges ≠ f2.attributedChanges := by
    rw [hf1o, hf2o]; exact normalize_singleton_ne_of_ne hcNe
  have hNo1 : br.defects.find? (fun d => defectMatchesFinding d f1) = none := by
    apply List.find?_eq_none.mpr
    intro d hd hEq
    have hall := List.all_eq_true.mp hNoMatch d hd
    unfold defectMatchesFinding at hEq
    simp only [Bool.and_eq_true, beq_iff_eq] at hEq
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hall
    rcases hall with h1 | ⟨h2, _⟩
    · exact h1 (hEq.1.1.1.trans hf1s)
    · exact h2 hEq.1.1.2
  unfold ingestConfirmedDefects at hIng
  rcases hEff : effectiveChurnThreshold { br with lastObservedChangedPaths := report.allChangedPaths.toList } with ⟨thresh, hThresh⟩
  rw [hEff] at hIng; dsimp only at hIng
  unfold ingestConfirmedDefectsLoop at hIng
  cases hS1 : ingestSingleConfirmedDefect s (recordNonDefectFindings s.ledger report.findings)
      { br with lastObservedChangedPaths := report.allChangedPaths.toList } report.headSha thresh hThresh
      { defects := br.defects, sm1s := (recordNonDefectFindings s.ledger report.findings).sm1,
        staged := br.stagedClosures, sibRuns := s.branchRuns,
        totalObs := (recordNonDefectFindings s.ledger report.findings).totalConfirmedDefectsObserved, openIds := [] } f1 with
  | error _ => rw [hS1] at hIng; cases hIng
  | ok a1 =>
    rw [hS1] at hIng; dsimp only [ingestConfirmedDefectsLoop] at hIng
    cases hS2 : ingestSingleConfirmedDefect s (recordNonDefectFindings s.ledger report.findings)
        { br with lastObservedChangedPaths := report.allChangedPaths.toList } report.headSha thresh hThresh a1 f2 with
    | error _ => rw [hS2] at hIng; cases hIng
    | ok a2 =>
      rw [hS2] at hIng; dsimp only [ingestConfirmedDefectsLoop] at hIng
      cases hIng
      rw [hSm1Eq]; dsimp only
      unfold ingestSingleConfirmedDefect at hS1
      rw [hObsSm1] at hS1; dsimp +zetaHave only at hS1
      split at hS1
      · cases hS1
      · split at hS1
        · cases hS1
        · split at hS1
          · cases hS1
          · split at hS1
            · cases hS1
            · rw [hNo1] at hS1; dsimp only at hS1
              cases hAlloc1 : allocateFreshDefectId s br.defects f1.findingId
                  ((recordNonDefectFindings s.ledger report.findings).totalConfirmedDefectsObserved + 1) with
              | error _ => rw [hAlloc1] at hS1; cases hS1
              | ok did1 =>
                rw [hAlloc1] at hS1; cases hS1
                let d1 : ChangeDefect :=
                  { defectId := did1, source := f1.source, attributedChanges := f1.attributedChanges,
                    rootCauses := f1.rootCauses, contentKey := f1.contentKey, description := f1.description,
                    repairIntroduced := f1.repairIntroduced, detectedAtHead := report.headSha,
                    instanceClosure := none, systemicClosure := none }
                have hNo2 : (br.defects ++ [d1]).find? (fun d => defectMatchesFinding d f2) = none := by
                  apply List.find?_eq_none.mpr
                  intro d hd hEq
                  unfold defectMatchesFinding at hEq
                  simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                  rcases List.mem_append.mp hd with hdOld | hdNew
                  · have hall := List.all_eq_true.mp hNoMatch d hdOld
                    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hall
                    rcases hall with h1 | ⟨_, h3⟩
                    · exact h1 (hEq.1.1.1.trans hf2s)
                    · exact h3 hEq.1.1.2
                  · rw [List.mem_singleton.mp hdNew] at hEq
                    exact hOccNe hEq.1.1.2
                unfold ingestSingleConfirmedDefect at hS2
                dsimp +zetaHave only at hS2
                split at hS2
                · cases hS2
                · split at hS2
                  · cases hS2
                  · split at hS2
                    · cases hS2
                    · split at hS2
                      · cases hS2
                      · rw [hNo2] at hS2; dsimp only at hS2
                        cases hAlloc2 : allocateFreshDefectId s (br.defects ++ [d1]) f2.findingId
                            ((recordNonDefectFindings s.ledger report.findings).totalConfirmedDefectsObserved + 1 + 1) with
                        | error _ => rw [hAlloc2] at hS2; cases hS2
                        | ok did2 =>
                          rw [hAlloc2] at hS2; cases hS2
                          dsimp only
                          let d2 : ChangeDefect :=
                            { defectId := did2, source := f2.source, attributedChanges := f2.attributedChanges,
                              rootCauses := f2.rootCauses, contentKey := f2.contentKey, description := f2.description,
                              repairIntroduced := f2.repairIntroduced, detectedAtHead := report.headSha,
                              instanceClosure := none, systemicClosure := none }
                          have hDidNe : did1 ≠ did2 := by
                            have hFresh := (isDefectIdUsed_false_extract (allocateFreshDefectId_fresh hAlloc2)).1
                            intro heq; subst heq
                            exact hFresh (List.mem_map.mpr ⟨d1, List.mem_append_right _ List.mem_cons_self, rfl⟩)
                          let sm1a := sm1ObserveOccurrence s.ledger.sm1 f1.source f1.attributedChanges f1.repairIntroduced thresh hThresh
                          have hSm1aEq : sm1a = sm1ObserveOccurrence s.ledger.sm1 src f1.attributedChanges false thresh hThresh := by
                            dsimp only [sm1a]; rw [hf1s, hrp1]
                          let sm1aFals :=
                            match findSM1? sm1a f1.source with
                            | some sm =>
                              match sm.state with
                              | .eliminatedUpstream forms cert _ =>
                                if (activeAuthorsForOccurrence (recordNonDefectFindings s.ledger report.findings)
                                    { br with lastObservedChangedPaths := report.allChangedPaths.toList }
                                    f1.attributedChanges).any (authorityConflictsWithAuthor cert true) then
                                  upsertSM1 sm1a { sm with state := .eliminationFalsified forms f1.attributedChanges }
                                else sm1a
                              | _ => sm1a
                            | none => sm1a
                          let sm1b := sm1ObserveOccurrence sm1aFals f2.source f2.attributedChanges f2.repairIntroduced thresh hThresh
                          have hSpec1 := sm1ObserveOccurrence_spec (sm1s := s.ledger.sm1) (source := f1.source)
                            (occ := f1.attributedChanges) (repairIntroduced := f1.repairIntroduced)
                            (threshold := thresh) (hThresh := hThresh) hInv.sm1SourcesNodup hInv.sm1SeenNodup
                          have hFalsPres : ∀ (xs : List SM1Record) (f : ConfirmedDefectFinding),
                              (xs.map (·.source)).Nodup → (∀ r ∈ xs, r.seenOccurrences.toList.Nodup) →
                              let ys := match findSM1? xs f.source with
                                | some sm =>
                                  match sm.state with
                                  | .eliminatedUpstream forms cert _ =>
                                    if (activeAuthorsForOccurrence (recordNonDefectFindings s.ledger report.findings)
                                        { br with lastObservedChangedPaths := report.allChangedPaths.toList }
                                        f.attributedChanges).any (authorityConflictsWithAuthor cert true) then
                                      upsertSM1 xs { sm with state := .eliminationFalsified forms f.attributedChanges }
                                    else xs
                                  | _ => xs
                                | none => xs
                              (ys.map (·.source)).Nodup ∧
                              (∀ r ∈ ys, r.seenOccurrences.toList.Nodup) ∧
                              (∀ rx ∈ xs, ∃ ry ∈ ys, ry.source = rx.source ∧ ry.seenOccurrences = rx.seenOccurrences ∧
                                ry.repairIntroducedCount = rx.repairIntroducedCount ∧
                                ((∀ b c o, rx.state ≠ .eliminatedUpstream b c o) → ry.state = rx.state)) := by
                            intro xs fx hNdx hSeenX
                            dsimp only
                            cases hfx : findSM1? xs fx.source with
                            | none => exact ⟨hNdx, hSeenX, fun rx hrx => ⟨rx, hrx, rfl, rfl, rfl, fun _ => rfl⟩⟩
                            | some sm =>
                              dsimp only
                              cases hst : sm.state with
                              | eliminatedUpstream forms cert sha =>
                                dsimp only
                                by_cases hConfA : (activeAuthorsForOccurrence (recordNonDefectFindings s.ledger report.findings)
                                    { br with lastObservedChangedPaths := report.allChangedPaths.toList }
                                    fx.attributedChanges).any (authorityConflictsWithAuthor cert true) = true
                                · simp only [hConfA, ↓reduceIte]
                                  have hsmIn : sm ∈ xs := List.mem_of_find?_eq_some hfx
                                  refine ⟨upsertSM1_sources_nodup hNdx, fun r hr => ?_, fun rx hrx => ?_⟩
                                  · rcases mem_upsertSM1_iff r hr with rfl | ⟨hOld, _⟩
                                    · exact hSeenX sm hsmIn
                                    · exact hSeenX r hOld
                                  · by_cases hEq : rx.source = sm.source
                                    · have hrxEq : rx = sm := mem_eq_of_map_nodup hNdx hrx hsmIn hEq
                                      subst hrxEq
                                      exact ⟨{ rx with state := .eliminationFalsified forms fx.attributedChanges },
                                        self_mem_upsertSM1 _ _, rfl, rfl, rfl, fun hne => absurd hst (hne forms cert sha)⟩
                                    · exact ⟨rx, upsertSM1_preserves_other hrx hEq, rfl, rfl, rfl, fun _ => rfl⟩
                                · simp only [Bool.eq_false_iff.mpr hConfA, Bool.false_eq_true, ↓reduceIte]
                                  exact ⟨hNdx, hSeenX, fun rx hrx => ⟨rx, hrx, rfl, rfl, rfl, fun _ => rfl⟩⟩
                              | _ =>
                                dsimp only
                                exact ⟨hNdx, hSeenX, fun rx hrx => ⟨rx, hrx, rfl, rfl, rfl, fun _ => rfl⟩⟩
                          obtain ⟨hNdA1, hSeenA1, hA1Pres⟩ := hFalsPres sm1a f1 hSpec1.1 hSpec1.2.2.2.2.1
                          obtain ⟨rA0, hrA0In, hrA0Src, _⟩ := hSpec1.2.2.1
                          obtain ⟨rA1, hrA1In, hrA1Src, hrA1Seen, hrA1Rep, _⟩ := hA1Pres rA0 hrA0In
                          have hSpec2 := sm1ObserveOccurrence_spec (sm1s := sm1aFals) (source := f2.source)
                            (occ := f2.attributedChanges) (repairIntroduced := f2.repairIntroduced)
                            (threshold := thresh) (hThresh := hThresh) hNdA1 hSeenA1
                          obtain ⟨rB0, hrB0In, hrB0Src, _⟩ := hSpec2.2.2.1
                          obtain ⟨_, _, hB1Pres⟩ := hFalsPres sm1b f2 hSpec2.1 hSpec2.2.2.2.2.1
                          obtain ⟨rFin, hrFinIn, hrFinSrc, hrFinSeen, hrFinRep, hrFinNotElim⟩ := hB1Pres rB0 hrB0In
                          have hTotMono : ∀ (xs : List SM1Record) (rx ry : SM1Record) (occ : OccurrenceKey),
                              (xs.map (·.source)).Nodup → (∀ r ∈ xs, r.seenOccurrences.toList.Nodup) →
                              rx ∈ xs → ry ∈ sm1ObserveOccurrence xs rx.source occ false thresh hThresh →
                              ry.source = rx.source → ry.totalDistinctOccurrences ≥ rx.totalDistinctOccurrences := by
                            intro xs rx ry occ hNdx hSx hInX hInY hSy
                            have hSp := sm1ObserveOccurrence_spec (sm1s := xs) (source := rx.source) (occ := occ)
                              (repairIntroduced := false) (threshold := thresh) (hThresh := hThresh) hNdx hSx
                            rcases hSp.2.2.2.2.2.2 ry hInY with hOld | ⟨_, _, hDisj⟩
                            · have hEq := mem_eq_of_map_nodup hNdx hOld hInX hSy
                              subst hEq; exact Nat.le_refl _
                            · rcases hDisj with ⟨hNone, _, _⟩ | ⟨rPrev, hrPrevIn, hrPrevSrc, _, hGe, _⟩
                              · have hbad := List.find?_eq_none.mp hNone rx hInX; simp at hbad
                              · have hEq := mem_eq_of_map_nodup hNdx hrPrevIn hInX hrPrevSrc
                                subst hEq; exact hGe
                          have hB0GeA1 : rB0.totalDistinctOccurrences ≥ rA1.totalDistinctOccurrences := by
                            have hEqS : rA1.source = f2.source := hrA1Src.trans (hrA0Src.trans (hf1s.trans hf2s.symm))
                            have hInB : rB0 ∈ sm1ObserveOccurrence sm1aFals rA1.source f2.attributedChanges false thresh hThresh := by
                              rw [hEqS, ← hrp2]; exact hrB0In
                            exact hTotMono sm1aFals rA1 rB0 f2.attributedChanges hNdA1 hSeenA1 hrA1In hInB (hrB0Src.trans hEqS.symm)
                          have hFinGeB0 : rFin.totalDistinctOccurrences = rB0.totalDistinctOccurrences := by
                            unfold SM1Record.totalDistinctOccurrences; rw [hrFinSeen, hrFinRep]
                          have hA1EqA0 : rA1.totalDistinctOccurrences = rA0.totalDistinctOccurrences := by
                            unfold SM1Record.totalDistinctOccurrences; rw [hrA1Seen, hrA1Rep]
                          have hGe2 : rFin.totalDistinctOccurrences ≥ 2 := by
                            rw [hFinGeB0]
                            cases hF0 : findSM1? s.ledger.sm1 src with
                            | none =>
                              have hNone1 : findSM1? s.ledger.sm1 f1.source = none := by rw [hf1s]; exact hF0
                              have hA0Seen : rA0.seenOccurrences = NonEmptyList.singleton f1.attributedChanges := by
                                unfold sm1ObserveOccurrence at hrA0In
                                rw [hNone1] at hrA0In
                                rcases mem_upsertSM1_iff rA0 hrA0In with rfl | ⟨hOld, _⟩
                                · rfl
                                · have hbad := List.find?_eq_none.mp hNone1 rA0 hOld; simp [hrA0Src] at hbad
                              have hNotCov2 : sm1CoversOccurrence rA1 f2.attributedChanges = false := by
                                unfold sm1CoversOccurrence
                                rw [hrA1Seen, hA0Seen, hf1o, hf2o]
                                simp only [NonEmptyList.any, NonEmptyList.singleton, List.any_nil, Bool.or_false]
                                exact occurrenceCoveredBy_singleton_false hcNe
                              obtain ⟨rB', hrB'In, hrB'Src, hrB'Ge⟩ :=
                                sm1ObserveOccurrence_notCovered_ge2 (thresh := thresh) (hThresh := hThresh) hNdA1 hrA1In hNotCov2
                              have hEqS : rA1.source = f2.source := hrA1Src.trans (hrA0Src.trans (hf1s.trans hf2s.symm))
                              have hInB' : rB' ∈ sm1b := by dsimp only [sm1b]; rw [← hEqS, hrp2]; exact hrB'In
                              have hEqB := mem_eq_of_map_nodup hSpec2.1 hrB0In hInB' (hrB0Src.trans (hEqS.symm.trans hrB'Src.symm))
                              rw [hEqB]; exact hrB'Ge
                            | some r0 =>
                              have hR0Mem := List.mem_of_find?_eq_some hF0
                              have hR0Src : r0.source = src := beq_iff_eq.mp (by simpa using List.find?_some hF0)
                              have hA0GeR0 : rA0.totalDistinctOccurrences ≥ r0.totalDistinctOccurrences := by
                                have hInA : rA0 ∈ sm1ObserveOccurrence s.ledger.sm1 r0.source f1.attributedChanges false thresh hThresh := by
                                  rw [hR0Src, ← hf1s, ← hrp1]; exact hrA0In
                                exact hTotMono s.ledger.sm1 r0 rA0 f1.attributedChanges hInv.sm1SourcesNodup hInv.sm1SeenNodup
                                  hR0Mem hInA (hrA0Src.trans (hf1s.trans hR0Src.symm))
                              rcases hCovPre r0 hF0 with hR0Ge2 | hNotBoth
                              · omega
                              · by_cases hC1 : sm1CoversOccurrence r0 f1.attributedChanges = true
                                · have hC2 : sm1CoversOccurrence r0 f2.attributedChanges = false := by
                                    cases h2 : sm1CoversOccurrence r0 f2.attributedChanges with
                                    | false => rfl
                                    | true => simp [hC1, h2] at hNotBoth
                                  have hSm1aSame : sm1a = s.ledger.sm1 := by
                                    rw [hSm1aEq, ← hR0Src]
                                    exact sm1ObserveOccurrence_same_seen_unchanged hInv.sm1SourcesNodup hR0Mem hC1
                                  have hA0EqR0 : rA0 = r0 :=
                                    mem_eq_of_map_nodup hInv.sm1SourcesNodup (hSm1aSame ▸ hrA0In) hR0Mem (hrA0Src.trans (hf1s.trans hR0Src.symm))
                                  have hNotCov2 : sm1CoversOccurrence rA1 f2.attributedChanges = false := by
                                    unfold sm1CoversOccurrence; rw [hrA1Seen, hA0EqR0]; exact hC2
                                  obtain ⟨rB', hrB'In, hrB'Src, hrB'Ge⟩ :=
                                    sm1ObserveOccurrence_notCovered_ge2 (thresh := thresh) (hThresh := hThresh) hNdA1 hrA1In hNotCov2
                                  have hEqS : rA1.source = f2.source := hrA1Src.trans (hrA0Src.trans (hf1s.trans hf2s.symm))
                                  have hInB' : rB' ∈ sm1b := by dsimp only [sm1b]; rw [← hEqS, hrp2]; exact hrB'In
                                  have hEqB := mem_eq_of_map_nodup hSpec2.1 hrB0In hInB' (hrB0Src.trans (hEqS.symm.trans hrB'Src.symm))
                                  rw [hEqB]; exact hrB'Ge
                                · have hC1F : sm1CoversOccurrence r0 f1.attributedChanges = false := Bool.eq_false_iff.mpr hC1
                                  obtain ⟨rA', hrA'In, hrA'Src, hrA'Ge⟩ :=
                                    sm1ObserveOccurrence_notCovered_ge2 (thresh := thresh) (hThresh := hThresh) hInv.sm1SourcesNodup hR0Mem hC1F
                                  have hInA' : rA' ∈ sm1a := by rw [hSm1aEq, ← hR0Src]; exact hrA'In
                                  have hEqA := mem_eq_of_map_nodup hSpec1.1 hrA0In hInA' (hrA0Src.trans (hf1s.trans (hR0Src.symm.trans hrA'Src.symm)))
                                  rw [hEqA] at hA1EqA0; omega
                          refine ⟨br', d1, d2, rFin, hFind',
                            by rw [hDefEq]; exact List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)),
                            by rw [hDefEq]; exact List.contains_iff_mem.mpr (List.mem_append_right _ List.mem_cons_self),
                            hDidNe, hf1s, hf2s, rfl, rfl, List.contains_iff_mem.mpr hrFinIn,
                            hrFinSrc.trans (hrB0Src.trans hf2s), hGe2, ?_⟩
                          intro r0 bounds cert hR0In hR0Src hR0St _
                          have hR0Mem : r0 ∈ s.ledger.sm1 := List.contains_iff_mem.mp hR0In
                          have hR0SeenList : r0.seenOccurrences.toList = [f1.attributedChanges] := by
                            have hv := (hInv.sm1Valid r0 hR0Mem).2.2.1
                            rw [hR0St] at hv; exact hv.1
                          have hCov1 : sm1CoversOccurrence r0 f1.attributedChanges = true := by
                            unfold sm1CoversOccurrence; rw [nel_any_iff]
                            exact ⟨f1.attributedChanges, by rw [hR0SeenList]; exact List.mem_cons_self, occurrenceCoveredBy_self _⟩
                          have hNotCov2 : sm1CoversOccurrence r0 f2.attributedChanges = false := by
                            cases h2 : sm1CoversOccurrence r0 f2.attributedChanges with
                            | false => rfl
                            | true =>
                              unfold sm1CoversOccurrence at h2
                              obtain ⟨seen, hSeenIn, hCov⟩ := (nel_any_iff _ _).mp h2
                              rw [hR0SeenList, List.mem_singleton] at hSeenIn
                              subst hSeenIn
                              rw [hf1o, hf2o, occurrenceCoveredBy_singleton_false hcNe] at hCov
                              cases hCov
                          have hSm1aSame : sm1a = s.ledger.sm1 := by
                            rw [hSm1aEq, ← hR0Src]
                            exact sm1ObserveOccurrence_same_seen_unchanged hInv.sm1SourcesNodup hR0Mem hCov1
                          have hNoElimA : sm1aFals = s.ledger.sm1 := by
                            dsimp only [sm1aFals]; rw [hSm1aSame]
                            have hF0 : findSM1? s.ledger.sm1 f1.source = some r0 := by
                              unfold findSM1?
                              cases hf : s.ledger.sm1.find? (fun r => r.source == f1.source) with
                              | none => have := List.find?_eq_none.mp hf r0 hR0Mem; simp [hR0Src, hf1s] at this
                              | some x =>
                                have hxIn := List.mem_of_find?_eq_some hf
                                have hxSrc : x.source = f1.source := beq_iff_eq.mp (by simpa using List.find?_some hf)
                                exact congrArg some (mem_eq_of_map_nodup hInv.sm1SourcesNodup hxIn hR0Mem (hxSrc.trans (hf1s.trans hR0Src.symm)))
                            rw [hF0]; dsimp only; rw [hR0St]
                          obtain ⟨rExp, trig, hrExpIn, hrExpSrc, hrExpSt, _⟩ :=
                            sm1ObserveOccurrence_deferred_expires (thresh := thresh) (hThresh := hThresh)
                              hInv.sm1SourcesNodup hR0Mem hR0St hNotCov2
                          have hInB : rExp ∈ sm1b := by
                            dsimp only [sm1b]; rw [hNoElimA, hf2s, hrp2, ← hR0Src]; exact hrExpIn
                          have hRB0Eq : rB0 = rExp :=
                            mem_eq_of_map_nodup hSpec2.1 hrB0In hInB (hrB0Src.trans (hf2s.trans (hR0Src.symm.trans hrExpSrc.symm)))
                          have hFinSt : rFin.state = .deferredExpired bounds trig := by
                            rw [hrFinNotElim (by rw [hRB0Eq, hrExpSt]; intro _ _ _ hc; cases hc), hRB0Eq, hrExpSt]
                          exact ⟨trig, hFinSt⟩

theorem o1_replaySnapshotEquivalence : ReplaySnapshotEquivalence :=
  ⟨replayFull_snapshot_equiv, fun _ _ _ h => applyJournalEntry_seqNo h, witness_o1⟩

theorem o2_noUnattendedOwnerAuthority : NoUnattendedOwnerAuthority :=
  ⟨o2_part1, o2_part2, witness_o2_mint, witness_o2_step⟩

theorem o3_authorFixerSeparation : AuthorFixerSeparation :=
  ⟨o3_part1, o3_part2, o3_part3, o3_part4_repairCommit, witness_o3⟩

theorem o4_irreversibleDeferralExpiry : IrreversibleDeferralExpiry := by
  refine ⟨o4_part1, ?_, witness_o4⟩
  intro ownership s s' nowMs ev cmds r priorBounds trig hReach hRIn hRSt hStep r' b c o hR'In hSrc
  have hPost := step_preserves (coreInv_of_reachable hReach) hStep
  exact hPost.sm1Mono.1 r (List.contains_iff_mem.mp hRIn) priorBounds trig hRSt
    r' (List.contains_iff_mem.mp hR'In) hSrc b c o

theorem o5_falsifiedEliminationNoDefer : FalsifiedEliminationNoDefer := by
  refine ⟨o5_part1, ?_, witness_o5⟩
  intro ownership s s' nowMs ev cmds r priorForms falsifying hReach hRIn hRSt hStep r' b c o hR'In hSrc
  have hPost := step_preserves (coreInv_of_reachable hReach) hStep
  exact hPost.sm1Mono.2 r (List.contains_iff_mem.mp hRIn) priorForms falsifying hRSt
    r' (List.contains_iff_mem.mp hR'In) hSrc b c o

theorem o6_sameChangeSiblingDeadlockFreedom : SameChangeSiblingDeadlockFreedom :=
  ⟨o6_part1, o6_part2, o6_part3_reviewSibling, witness_o6⟩

theorem o7_verifyNoGoZeroFindingSM1Isolation : VerifyNoGoZeroFindingSM1Isolation :=
  ⟨o7_part1, witness_o7⟩

theorem o8_cleanNoSurfaceApprovalClearsVerifyRecheck : CleanNoSurfaceApprovalClearsVerifyRecheck :=
  ⟨o8_part1_approveCleanNoSurface, witness_o8⟩

theorem o9_idempotentEffectSettlement : IdempotentEffectSettlement :=
  ⟨o9_part1, witness_o9⟩

theorem o10_neutralizationFailClosed : NeutralizationFailClosed := by
  refine ⟨o10_part1, ?_, witness_o10⟩
  intro ownership s s' nowMs ev cmds br pol hReach hStep hBrIn hPol hDis spec st fx hCmdIn hSpecRid hTurn
  have hPost := step_preserves (coreInv_of_reachable hReach) hStep
  obtain ⟨br0, hBr0In, hSpecRid0, hFx⟩ := hPost.agentSafe spec (List.contains_iff_mem.mp hCmdIn)
  have hBrEq : br0 = br :=
    mem_eq_of_map_nodup hPost.inv.runIdsNodup hBr0In (List.contains_iff_mem.mp hBrIn) (hSpecRid0.symm.trans hSpecRid)
  subst hBrEq
  obtain ⟨pol0, hPol0, hDis0⟩ := hFx st fx hTurn
  rw [hPol] at hPol0; injection hPol0 with hEq; subst hEq
  rw [hDis] at hDis0; cases hDis0

theorem o11_cleanSetImmunity : CleanSetImmunity :=
  ⟨o11_part1_cleanSetImmunity, witness_o11⟩

theorem o12_nonOwnerProgressWitness : NonOwnerProgressWitness :=
  witness_o12

theorem o13_closedDefectLandingInvariant : ClosedDefectLandingInvariant := by
  refine ⟨?_, ?_, witness_o13⟩
  · intro ownership s br hReach hBrIn hPhase
    have hInv := coreInv_of_reachable hReach
    have hReqCl : requiresClosedDefectsForPhase br.phase = true := by
      cases hph : br.phase with
      | awaitingEffect _ tgt =>
        rw [hph] at hPhase
        cases tgt with
        | afterPublishFacts _ | afterPrePushAttestation _ _ _ | afterPush _ _ _ | afterPublishPR _ => rfl
        | afterCleanup out =>
          cases out with
          | cleanPass _ _ | passedWithClosure _ _ _ => rfl
          | aborted _ _ => exact hPhase.elim
        | _ => exact hPhase.elim
      | awaitingCI _ _ | cleanPass _ _ | passedWithClosure _ _ _ => rfl
      | _ => rw [hph] at hPhase; exact hPhase.elim
    obtain ⟨hStg, hDefs⟩ := (hInv.branchRunsValid br (List.contains_iff_mem.mp hBrIn)).2.2.2.2.2.2.2.2.2.1 hReqCl
    refine ⟨hStg, fun d hd => ?_⟩
    obtain ⟨hCl, hAny⟩ := hDefs d (List.contains_iff_mem.mp hd)
    obtain ⟨r, hrIn, hrEq⟩ := List.any_eq_true.mp hAny
    exact ⟨hCl, r, List.contains_iff_mem.mpr hrIn, beq_iff_eq.mp hrEq⟩
  · intro ownership s s' nowMs ev cmds rid hReach hStep hAnyPub
    have hPost := step_preserves (coreInv_of_reachable hReach) hStep
    have hExtPub := (extraInv_step (extraInv_of_reachable hReach) hStep).2
    have hAny' : cmds.any (isPublishCmdFor rid) = true := hAnyPub
    obtain ⟨br', hBr'In, hBr'Rid, hDefs⟩ := hPost.publishSafe rid hAny'
    obtain ⟨brE, hBrEIn, hBrERid, hBrEStg⟩ := hExtPub rid hAny'
    have hEqBr : br' = brE :=
      mem_eq_of_map_nodup hPost.inv.runIdsNodup hBr'In hBrEIn (hBr'Rid.trans hBrERid.symm)
    subst hEqBr
    refine ⟨br', ?_, hBrEStg, fun d hd => ?_⟩
    · rw [← hBr'Rid]
      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv hBr'In
    · obtain ⟨hCl, r, hrIn, hrSrc, hrStand, hrChurn⟩ := hDefs d (List.contains_iff_mem.mp hd)
      exact ⟨hCl, r, List.contains_iff_mem.mpr hrIn, hrSrc, hrStand, hrChurn⟩

theorem o14_custodyAndPrePushAttestationSafety : CustodyAndPrePushAttestationSafety := by
  refine ⟨?_, ?_, witness_o14⟩
  · intro ownership s s' nowMs ev cmds rid w hReach hStep hCmd
    have hPers : stepPersisted s nowMs (eraseToPersistedEvent ev) = .ok (.appended s' cmds) := by
      unfold step at hStep; dsimp only at hStep
      split at hStep
      · cases hStep
      · exact hStep
    exact stepPersisted_pushWithSafety_O14 (coreInv_of_reachable hReach) hPers (List.contains_iff_mem.mp hCmd)
  · intro ownership s s' nowMs key plan pr cmds hReach hStep
    have hPers : stepPersisted s nowMs (.effectCompleted key (.publishFactsReady plan (some pr))) = .ok (.appended s' cmds) := by
      unfold step at hStep; exact hStep
    exact stepPersisted_publishFactsReady_some_O14 (coreInv_of_reachable hReach) hPers

theorem o15_noPrematureSM1Mutation : NoPrematureSM1Mutation :=
  ⟨o15_part1_noPrematureSM1, witness_o15⟩

theorem o16_multiChangeBatchRecurrence : MultiChangeBatchRecurrence :=
  ⟨o16_part1, o16_part2, o16_part3_reviewBatch, witness_o16⟩

private theorem recordChangeAuthorsInLedger_keys_rework
    (ledger : RepoLedger) (cid : ChangeId) (actors : NonEmptyList ActorId)
    (hMem : ledger.changeAuthors.any (fun p => p.1 == cid) = true) :
    let (led', _) := recordChangeAuthorsInLedger ledger cid actors
    led'.changeAuthors.map (·.1) = ledger.changeAuthors.map (·.1) ∧
    led'.totalFixReworkRounds = ledger.totalFixReworkRounds ∧
    led'.sm1 = ledger.sm1 ∧
    led'.repo = ledger.repo := by
  unfold recordChangeAuthorsInLedger
  cases hf : ledger.changeAuthors.find? (fun p => p.1 == cid) with
  | none =>
    obtain ⟨p, hpIn, hpEq⟩ := List.any_eq_true.mp hMem
    exact absurd hpEq (by simpa using List.find?_eq_none.mp hf p hpIn)
  | some pair =>
    dsimp only
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (ledger.changeAuthors.map (·.1))]
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_def, id_eq]
    split
    · rename_i hEq
      exact (beq_iff_eq.mp hEq).symm
    · rfl

private theorem recordFixerOnChanges_keys_rework
    (ledger : RepoLedger) (fixer : ActorId) (cs : List ChangeRecord)
    (hAll : ∀ c ∈ cs, ledger.changeAuthors.any (fun p => p.1 == c.changeId) = true) :
    let (led', cs') := recordFixerOnChanges ledger fixer cs
    led'.changeAuthors.map (·.1) = ledger.changeAuthors.map (·.1) ∧
    led'.totalFixReworkRounds = ledger.totalFixReworkRounds ∧
    led'.sm1 = ledger.sm1 ∧
    led'.repo = ledger.repo ∧
    cs'.map (·.changeId) = cs.map (·.changeId) := by
  induction cs generalizing ledger with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons c rest ih =>
    unfold recordFixerOnChanges
    dsimp only
    have h1 := recordChangeAuthorsInLedger_keys_rework ledger c.changeId
      (mergeNonEmptyActors c.authorsAndFixers (NonEmptyList.singleton fixer)) (hAll c List.mem_cons_self)
    rcases hR1 : recordChangeAuthorsInLedger ledger c.changeId
      (mergeNonEmptyActors c.authorsAndFixers (NonEmptyList.singleton fixer)) with ⟨led1, merged⟩
    rw [hR1] at h1
    dsimp only at h1 ⊢
    have hAllRest : ∀ x ∈ rest, led1.changeAuthors.any (fun p => p.1 == x.changeId) = true := by
      intro x hx
      have hOld := hAll x (List.mem_cons_of_mem _ hx)
      obtain ⟨p, hpIn, hpEq⟩ := List.any_eq_true.mp hOld
      have hkMem : p.1 ∈ led1.changeAuthors.map (·.1) := by
        rw [h1.1]; exact List.mem_map.mpr ⟨p, hpIn, rfl⟩
      obtain ⟨q, hqIn, hqEq⟩ := List.mem_map.mp hkMem
      exact List.any_eq_true.mpr ⟨q, hqIn, by rw [hqEq]; exact hpEq⟩
    have hRest := ih led1 hAllRest
    rcases hR2 : recordFixerOnChanges led1 fixer rest with ⟨led2, rest'⟩
    rw [hR2] at hRest
    dsimp only at hRest ⊢
    exact ⟨hRest.1.trans h1.1, hRest.2.1.trans h1.2.1, hRest.2.2.1.trans h1.2.2.1,
      hRest.2.2.2.1.trans h1.2.2.2, by simp [hRest.2.2.2.2]⟩

private theorem fold_recordFixerOnRun_keys_rework
    (xs : List ActorId) (ledger : RepoLedger) (br : BranchRunState)
    (hAll : ∀ c ∈ br.changes, ledger.changeAuthors.any (fun p => p.1 == c.changeId) = true) :
    let (led', br') := xs.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (ledger, br)
    led'.changeAuthors.map (·.1) = ledger.changeAuthors.map (·.1) ∧
    led'.totalFixReworkRounds = ledger.totalFixReworkRounds ∧
    led'.sm1 = ledger.sm1 ∧
    led'.repo = ledger.repo ∧
    br'.changes.map (·.changeId) = br.changes.map (·.changeId) ∧
    br'.runId = br.runId ∧ br'.branch = br.branch ∧ br'.policy = br.policy ∧
    br'.resweepSubmittedHeads = br.resweepSubmittedHeads := by
  induction xs generalizing ledger br with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have h1 := recordFixerOnChanges_keys_rework ledger a br.changes hAll
    rcases hR1 : recordFixerOnChanges ledger a br.changes with ⟨led1, cs1⟩
    have hStep1 : recordFixerOnRun ledger br a = (led1, { br with changes := cs1 }) := by
      unfold recordFixerOnRun; rw [hR1]
    rw [hR1] at h1
    rw [hStep1]
    dsimp only at h1 ⊢
    have hAll1 : ∀ c ∈ cs1, led1.changeAuthors.any (fun p => p.1 == c.changeId) = true := by
      intro c hc
      have hcIdMem : c.changeId ∈ br.changes.map (·.changeId) := by
        rw [← h1.2.2.2.2]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
      obtain ⟨c0, hc0In, hc0Eq⟩ := List.mem_map.mp hcIdMem
      obtain ⟨p, hpIn, hpEq⟩ := List.any_eq_true.mp (hAll c0 hc0In)
      have hkMem : p.1 ∈ led1.changeAuthors.map (·.1) := by
        rw [h1.1]; exact List.mem_map.mpr ⟨p, hpIn, rfl⟩
      obtain ⟨q, hqIn, hqEq⟩ := List.mem_map.mp hkMem
      exact List.any_eq_true.mpr ⟨q, hqIn, by rw [hqEq, ← hc0Eq]; exact hpEq⟩
    have hRest := ih led1 { br with changes := cs1 } hAll1
    rcases hR2 : rest.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a)
      (led1, { br with changes := cs1 }) with ⟨led2, br2⟩
    rw [hR2] at hRest ⊢
    dsimp only at hRest ⊢
    exact ⟨hRest.1.trans h1.1, hRest.2.1.trans h1.2.1, hRest.2.2.1.trans h1.2.2.1,
      hRest.2.2.2.1.trans h1.2.2.2.1, hRest.2.2.2.2.1.trans h1.2.2.2.2,
      hRest.2.2.2.2.2.1, hRest.2.2.2.2.2.2.1, hRest.2.2.2.2.2.2.2.1, hRest.2.2.2.2.2.2.2.2⟩

private theorem updateCustodyHead_pipeline_eq
    {cust : Option WorktreeCustodyState} {sub obsHead : CommitSha} {cl : WorktreeCleanliness}
    {wtId : String} {sub' cur : CommitSha} {cl' : WorktreeCleanliness}
    (h : updateCustodyHead cust sub obsHead cl = some (.pipelineOwned wtId sub' cur cl')) :
    cur = obsHead ∧ cl' = cl := by
  cases cust with
  | none => cases h
  | some c =>
    cases c <;> simp [updateCustodyHead] at h
    · exact ⟨h.2.2.1.symm, h.2.2.2.symm⟩
    · exact ⟨h.2.2.1.symm, h.2.2.2.symm⟩
    · exact ⟨h.2.2.1.symm, h.2.2.2.symm⟩

theorem handleAbortRun_resumeResweepPrepare_noCleanup
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {runId : RunId}
    {br : BranchRunState} {rs : NonEmptyList ParkingReason}
    {parkedHead targetHead : CommitSha} {rem : List CheckStep} {repairStep : CheckStep}
    {owner : OwnerAuthorityProof} {reason : String} {cmds : List EffectCommand}
    (hReach : Reachable ownership s)
    (hFind : findBranchRunByRunId? s runId = some br)
    (hPh : br.phase = .parkedForOwner rs (.resumeResweepPrepare parkedHead targetHead rem repairStep))
    (hStep : step s nowMs (.ownerDecided (some runId) (.abortRun owner reason)) = .ok (.appended s' cmds)) :
    cmds = [] ∧
      (∀ rid wtId, cmds.contains (.cleanupWorktree rid wtId) = false) ∧
      ∃ br', findBranchRunByRunId? s' runId = some br' ∧
        br'.phase = .aborted reason parkedHead ∧
        br'.custody = br.custody := by
  have hInv := coreInv_of_reachable hReach
  have hPost := step_preserves hInv hStep
  have hReq : requireBranchRun s runId = .ok br := by unfold requireBranchRun; rw [hFind]
  have hBrRid : br.runId = runId := requireBranchRun_runId hReq
  unfold step at hStep; dsimp only [eraseToPersistedEvent, eraseOwnerDecision] at hStep
  split at hStep
  · cases hStep
  · unfold stepPersisted at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleOwnerDecided at hStep; dsimp only at hStep
      rw [hReq] at hStep; dsimp only at hStep
      unfold handleAbortRun at hStep
      rw [hPh] at hStep; dsimp only at hStep
      split at hStep
      · cases hStep
      · cases hStep
        let brOut : BranchRunState :=
          { br with
            stagedClosures := []
            phase := .aborted reason parkedHead
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        refine ⟨rfl, fun _ _ => rfl, brOut, ?_, rfl, rfl⟩
        have hOutRid : brOut.runId = runId := hBrRid
        rw [← hOutRid]
        exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)

theorem applyEffectFailed_afterResweepWorktree_notClean
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {br : BranchRunState} {pend : PendingEffect} {parkedHead targetHead : CommitSha}
    {rem : List CheckStep} {repairStep : CheckStep} {detail : String} {cmds : List EffectCommand}
    (hReach : Reachable ownership s)
    (hFind : findBranchRunByRunId? s key.runId = some br)
    (hPh : br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep))
    (hUnsettled : br.settledEffects.contains key = false)
    (hStep : step s nowMs (.effectCompleted key (.effectFailed detail)) = .ok (.appended s' cmds)) :
    cmds = [] ∧
      ∃ br' rs rem', findBranchRunByRunId? s' key.runId = some br' ∧
        br'.resweepSubmittedHeads = br.resweepSubmittedHeads ∧
        br'.phase = .parkedForOwner rs (.resumeResweepPrepare parkedHead targetHead rem' repairStep) ∧
        isCleanPipelineCustody br'.custody = false := by
  have hInv := coreInv_of_reachable hReach
  have hPost := step_preserves hInv hStep
  have hReq : requireBranchRun s key.runId = .ok br := by unfold requireBranchRun; rw [hFind]
  have hBrRid : br.runId = key.runId := requireBranchRun_runId hReq
  unfold step eraseToPersistedEvent stepPersisted applyEffectCompleted at hStep
  dsimp only at hStep
  rw [hReq] at hStep; dsimp only at hStep
  simp only [hUnsettled, Bool.false_eq_true, ↓reduceIte] at hStep
  split at hStep
  · cases hStep
  · rw [hPh] at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold applyEffectFailed at hStep; dsimp only at hStep
      cases hStep
      let brSettled : BranchRunState :=
        { br with
          settledEffects := br.settledEffects ++ [key]
          reconcileAttempts := 0
          lastActivityAtMs := nowMs }
      let brOut : BranchRunState :=
        { brSettled with
          verifiedUpstreamCommits := []
          custody := degradeCustodyCleanliness brSettled.custody brSettled.submittedHead
          phase := .parkedForOwner
            (NonEmptyList.singleton (.pushSafetyBlocked s!"author re-sweep worktree prepare failed: {detail}"))
            (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps rem) repairStep)
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }
      refine ⟨rfl, brOut,
        NonEmptyList.singleton (.pushSafetyBlocked s!"author re-sweep worktree prepare failed: {detail}"),
        normalizeCheckSteps rem, ?_, rfl, rfl,
        isCleanPipelineCustody_degradeCustodyCleanliness brSettled.custody brSettled.submittedHead⟩
      have hOutRid : brOut.runId = key.runId := hBrRid
      rw [← hOutRid]
      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)

theorem reconcileResweepObserved_recordsCustody
    {ownership : RepoOwnership} {s s' : KernelState} {nowMs : Nat} {key : IdempotencyKey}
    {br : BranchRunState} {pend : PendingEffect} {parkedHead targetHead obsHead : CommitSha}
    {rem : List CheckStep} {repairStep : CheckStep}
    {cl : WorktreeCleanliness} {mods : List String} {cmds : List EffectCommand}
    (hReach : Reachable ownership s)
    (hFind : findBranchRunByRunId? s key.runId = some br)
    (hPh : br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep))
    (hUnsettled : br.settledEffects.contains key = false)
    (hStep : step s nowMs (.reconcilePendingEffect key (.resweepWorktreeObserved obsHead cl mods)) = .ok (.appended s' cmds)) :
    ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
      ∀ wtId sub cur cl', br'.custody = some (.pipelineOwned wtId sub cur cl') →
        cur = obsHead ∧ cl' = cl := by
  have hInv := coreInv_of_reachable hReach
  have hPost := step_preserves hInv hStep
  have hReq : requireBranchRun s key.runId = .ok br := by unfold requireBranchRun; rw [hFind]
  have hBrIn : br ∈ s.branchRuns := requireBranchRun_mem hReq
  have hBrRid : br.runId = key.runId := requireBranchRun_runId hReq
  obtain ⟨ridC, repoC, branchC, phC, nhC, hCmdEq⟩ :=
    pendingEffect_afterResweep_command_eq (hInv.pendingMetaValid br hBrIn pend _ hPh).2.2.2.1
  have hPreparedCust : ∀ (prepOk : Bool),
      applyEffectCompleted s nowMs key (.resweepWorktreePrepared obsHead cl prepOk mods) = .ok (.appended s' cmds) →
      ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
        ∀ wtId sub cur cl', br'.custody = some (.pipelineOwned wtId sub cur cl') →
          cur = obsHead ∧ cl' = cl := by
    intro prepOk hEff
    unfold applyEffectCompleted at hEff
    rw [hReq] at hEff; dsimp only at hEff
    simp only [hUnsettled, Bool.false_eq_true, ↓reduceIte] at hEff
    split at hEff
    · cases hEff
    · split at hEff
      · rename_i pendingE targetE hPhE
        rw [hPh] at hPhE
        cases hPhE
        dsimp only at hEff
        split at hEff
        · cases hEff
        · unfold applyResweepWorktreePrepared at hEff
          dsimp only at hEff
          split at hEff
          · cases hEff
          · rename_i pol hPol
            split at hEff
            · cases hEff
              let brOut : BranchRunState :=
                { br with
                  settledEffects := br.settledEffects ++ [key]
                  reconcileAttempts := 0
                  stagedClosures := if obsHead != parkedHead then [] else br.stagedClosures
                  verifiedUpstreamCommits := if obsHead != parkedHead then [] else br.verifiedUpstreamCommits
                  custody := updateCustodyHead br.custody br.submittedHead obsHead cl
                  phase := .parkedForOwner
                    (NonEmptyList.singleton (.pushSafetyBlocked s!"author re-sweep worktree prepare unsafe (clean={cl == .clean}, prepareOk={prepOk})"))
                    (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps rem) repairStep)
                  stepStartedAtMs := nowMs
                  lastActivityAtMs := nowMs }
              refine ⟨brOut, ?_, fun wtId sub cur cl' hC => updateCustodyHead_pipeline_eq hC⟩
              have hRid : brOut.runId = key.runId := hBrRid
              rw [← hRid]
              exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
            · rename_i hNotBad
              have hClEq : cl = .clean := by
                cases cl with
                | clean => rfl
                | _ => simp at hNotBad
              subst hClEq
              cases hHM : (obsHead != targetHead) with
              | true => simp only [hHM, ↓reduceIte] at hEff; cases hEff
              | false =>
                have hObsEq : obsHead = targetHead := by simpa [bne_iff_ne] using hHM
                subst hObsEq
                simp only [hHM, Bool.false_eq_true, ↓reduceIte] at hEff
                let brSettled : BranchRunState :=
                  { br with
                    settledEffects := br.settledEffects ++ [key]
                    reconcileAttempts := 0
                    lastActivityAtMs := nowMs }
                let nextResweepHeads :=
                  if brSettled.allSubmittedHeads.contains obsHead then
                    brSettled.resweepSubmittedHeads
                  else
                    brSettled.resweepSubmittedHeads ++ [obsHead]
                have hFinish : ∀ {brCust : BranchRunState},
                    brCust.runId = key.runId →
                    brCust.policy = some pol →
                    brCust.custody = updateCustodyHead br.custody br.submittedHead obsHead .clean →
                    ((match NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                      | some protNel =>
                        Except.ok (finalizeTransition s { s.ledger with totalFixReworkRounds := s.ledger.totalFixReworkRounds + 1 }
                          { brCust with
                            stagedClosures := []
                            phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                              (.resumeSweepStep .rebase obsHead CheckStep.allCore)
                            stepStartedAtMs := nowMs } nowMs [])
                      | none =>
                        if hasReservedSM1Defect s.ledger.sm1 brCust.defects ||
                           !brCust.stagedClosures.all isNonWaivingStagedProposal ||
                           hasUnfixedStagedAtHead brCust.defects brCust.stagedClosures obsHead then
                          let unresolved := collectUnresolvedParkingReasons s.ledger.sm1 brCust.defects
                          let rs := (NonEmptyList.ofList? unresolved).getD
                            (NonEmptyList.singleton (.pushSafetyBlocked "author re-sweep preconditions no longer hold at settlement"))
                          Except.ok (finalizeTransition s { s.ledger with totalFixReworkRounds := s.ledger.totalFixReworkRounds + 1 }
                            { brCust with
                              stagedClosures := []
                              phase := .parkedForOwner rs (.resumeTwoPartClosure obsHead CheckStep.allCore)
                              stepStartedAtMs := nowMs } nowMs [])
                        else
                          match enterSweepStep s.branchRuns { s.ledger with totalFixReworkRounds := s.ledger.totalFixReworkRounds + 1 }
                              (s.seqNo + 1) brCust CheckStep.allCore obsHead nowMs with
                          | .error err => .error err
                          | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)) = .ok (.appended s' cmds)) →
                    ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
                      ∀ wtId sub cur cl', br'.custody = some (.pipelineOwned wtId sub cur cl') →
                        cur = obsHead ∧ cl' = .clean := by
                  intro brCust hCRid hCPol hCCust hT
                  cases hMP : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                  | some protNel =>
                    rw [hMP] at hT; cases hT
                    let brOut : BranchRunState :=
                      { brCust with
                        stagedClosures := []
                        phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                          (.resumeSweepStep .rebase obsHead CheckStep.allCore)
                        stepStartedAtMs := nowMs
                        lastActivityAtMs := nowMs }
                    refine ⟨brOut, ?_, fun wtId sub cur cl' hC => updateCustodyHead_pipeline_eq (hCCust ▸ hC)⟩
                    have hOutRid : brOut.runId = key.runId := hCRid
                    rw [← hOutRid]
                    exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
                  | none =>
                    rw [hMP] at hT; dsimp only at hT
                    split at hT
                    · cases hT
                      let unresolved := collectUnresolvedParkingReasons s.ledger.sm1 brCust.defects
                      let rs := (NonEmptyList.ofList? unresolved).getD
                        (NonEmptyList.singleton (.pushSafetyBlocked "author re-sweep preconditions no longer hold at settlement"))
                      let brOut : BranchRunState :=
                        { brCust with
                          stagedClosures := []
                          phase := .parkedForOwner rs (.resumeTwoPartClosure obsHead CheckStep.allCore)
                          stepStartedAtMs := nowMs
                          lastActivityAtMs := nowMs }
                      refine ⟨brOut, ?_, fun wtId sub cur cl' hC => updateCustodyHead_pipeline_eq (hCCust ▸ hC)⟩
                      have hOutRid : brOut.runId = key.runId := hCRid
                      rw [← hOutRid]
                      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
                    · have hNorm : normalizeCheckSteps CheckStep.allCore = CheckStep.allCore := by decide
                      have hNext : nextSweepStep? CheckStep.allCore = some .rebase := by decide
                      simp only [enterSweepStep, hNorm, hNext, hCPol] at hT
                      cases hT
                      let brOut : BranchRunState :=
                        { brCust with
                          policy := some pol
                          phase := .awaitingEffect
                            (mkPendingEffectAtSeq s.ledger.repo brCust.runId (s.seqNo + 1) .sweepRebase
                              (.runTrustedCommand brCust.runId .rebase
                                (match pol.rebaseStrategy with | .rebase => "git rebase" | .merge => "git merge")))
                            (.afterRebase obsHead CheckStep.allCore)
                          reconcileAttempts := 0
                          stepResumeAttempts := 0
                          stepStartedAtMs := nowMs
                          roundStartedAtMs := nowMs
                          lastActivityAtMs := nowMs }
                      refine ⟨brOut, ?_, fun wtId sub cur cl' hC => updateCustodyHead_pipeline_eq (hCCust ▸ hC)⟩
                      have hOutRid : brOut.runId = key.runId := hCRid
                      rw [← hOutRid]
                      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
                cases repairStep with
                | verify =>
                  exact hFinish (brCust :=
                    { brSettled with
                      verifyRepairRounds := min (brSettled.verifyRepairRounds + 1) pol.verifyMaxFixRounds
                      resweepSubmittedHeads := nextResweepHeads
                      custody := updateCustodyHead brSettled.custody brSettled.submittedHead obsHead .clean
                      verifiedUpstreamCommits := []
                      stepResumeAttempts := 0 }) hBrRid hPol rfl hEff
                | rebase | review | document | lint =>
                  exact hFinish (brCust :=
                    { brSettled with
                      reviewRepairRounds := min (brSettled.reviewRepairRounds + 1) pol.reviewMaxFixRounds
                      resweepSubmittedHeads := nextResweepHeads
                      custody := updateCustodyHead brSettled.custody brSettled.submittedHead obsHead .clean
                      verifiedUpstreamCommits := []
                      stepResumeAttempts := 0 }) hBrRid hPol rfl hEff
      · cases hEff
  have hRetryCust : ∀ (verUp : List CommitSha),
      retryOrParkPendingEffect s
        { br with
          custody := updateCustodyHead br.custody br.submittedHead obsHead cl
          verifiedUpstreamCommits := verUp }
        key pend (.afterResweepWorktree parkedHead targetHead rem repairStep) nowMs =
        .appended s' cmds →
      ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
        ∀ wtId sub cur cl', br'.custody = some (.pipelineOwned wtId sub cur cl') →
          cur = obsHead ∧ cl' = cl := by
    intro verUp hR
    unfold retryOrParkPendingEffect at hR
    rw [hCmdEq] at hR; dsimp only at hR
    split at hR
    · cases hR
      let brOut : BranchRunState :=
        { parkOnReconcileLimit
            { br with custody := updateCustodyHead br.custody br.submittedHead obsHead cl, verifiedUpstreamCommits := verUp }
            key (.afterResweepWorktree parkedHead targetHead rem repairStep) nowMs with
          lastActivityAtMs := nowMs }
      refine ⟨brOut, ?_, fun wtId sub cur cl' hC => updateCustodyHead_pipeline_eq hC⟩
      have hRid : brOut.runId = key.runId := hBrRid
      rw [← hRid]
      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
    · cases hR
      let brOut : BranchRunState :=
        { br with
          custody := updateCustodyHead br.custody br.submittedHead obsHead cl
          verifiedUpstreamCommits := verUp
          reconcileAttempts := br.reconcileAttempts + 1
          lastActivityAtMs := nowMs }
      refine ⟨brOut, ?_, fun wtId sub cur cl' hC => updateCustodyHead_pipeline_eq hC⟩
      have hRid : brOut.runId = key.runId := hBrRid
      rw [← hRid]
      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
  unfold step eraseToPersistedEvent stepPersisted handleReconcilePendingEffect at hStep
  dsimp only at hStep
  rw [hReq] at hStep; dsimp only at hStep
  simp only [hUnsettled, Bool.false_eq_true, ↓reduceIte] at hStep
  split at hStep
  · cases hStep
  · rw [hPh] at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold reconcileResweepObserved at hStep; dsimp only at hStep
      cases hCl : (cl != .clean) with
      | true =>
        simp only [hCl, ↓reduceIte] at hStep
        exact hPreparedCust false hStep
      | false =>
        have hClEq : cl = .clean := by
          cases cl with
          | clean => rfl
          | _ => simp at hCl
        subst hClEq
        simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hHT : (obsHead == targetHead) with
        | true =>
          simp only [hHT, ↓reduceIte] at hStep
          cases hPrep : br.policy.bind (·.commands.prepare) with
          | none =>
            rw [hPrep] at hStep; dsimp only at hStep
            exact hPreparedCust true hStep
          | some _ =>
            rw [hPrep] at hStep; dsimp only at hStep
            exact hRetryCust [] (Except.ok.inj hStep)
        | false =>
          simp only [hHT, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hHP : (obsHead == parkedHead) with
          | true =>
            simp only [hHP, ↓reduceIte] at hStep
            exact hRetryCust br.verifiedUpstreamCommits (Except.ok.inj hStep)
          | false =>
            simp only [hHP, Bool.false_eq_true, ↓reduceIte] at hStep
            exact hPreparedCust false hStep

theorem o17_authorResweepFailClosed : AuthorResweepFailClosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR hF hPh hS => handleAbortRun_resumeResweepPrepare_noCleanup hR hF hPh hS,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ hR hF hPh hUn hS => applyEffectFailed_afterResweepWorktree_notClean hR hF hPh hUn hS,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR hF hPh hUn hS => reconcileResweepObserved_recordsCustody hR hF hPh hUn hS,
    witness_authorResweep⟩
  · intro s nowMs runId br reasons parkedHead newHead rem actors hFind hPh ⟨rBad, hrBadIn, hrBadFalse⟩
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleAuthorResweep requireBranchRun
      rw [hFind]; dsimp only
      cases hPol : br.policy with
      | none => exact ⟨_, rfl⟩
      | some pol =>
        dsimp only
        rw [hPh]; dsimp only
        have hAllFalse : reasons.toList.all ParkingReason.isAuthorResweepable = false := by
          cases hA : reasons.toList.all ParkingReason.isAuthorResweepable with
          | false => rfl
          | true =>
            have hT := List.all_eq_true.mp hA rBad hrBadIn
            rw [hT] at hrBadFalse; cases hrBadFalse
        simp only [hAllFalse, Bool.not_false, ↓reduceIte]
        exact ⟨_, rfl⟩
  · intro s nowMs runId br reasons parkedHead newHead rem actors hFind hPh hSameHead
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleAuthorResweep requireBranchRun
      rw [hFind]; dsimp only
      cases hPol : br.policy with
      | none => exact ⟨_, rfl⟩
      | some pol =>
        dsimp only
        rw [hPh]; dsimp only
        cases hA : reasons.toList.all ParkingReason.isAuthorResweepable with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
        | true =>
          have hHeadTrue : (newHead == parkedHead || br.allSubmittedHeads.contains newHead) = true := by
            rcases hSameHead with rfl | rfl | hIn
            · simp
            · simp [BranchRunState.allSubmittedHeads]
            · simp [BranchRunState.allSubmittedHeads, hIn]
          simp only [Bool.not_true, Bool.false_eq_true, hHeadTrue, ↓reduceIte]
          exact ⟨_, rfl⟩
  · intro s nowMs runId br reasons parkedHead newHead rem actors hFind hPh hResSm1
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleAuthorResweep requireBranchRun
      rw [hFind]; dsimp only
      cases hPol : br.policy with
      | none => exact ⟨_, rfl⟩
      | some pol =>
        dsimp only
        rw [hPh]; dsimp only
        cases hA : reasons.toList.all ParkingReason.isAuthorResweepable with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hEq : (newHead == parkedHead || br.allSubmittedHeads.contains newHead) with
          | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
          | false => simp only [Bool.false_eq_true, hResSm1, ↓reduceIte]; exact ⟨_, rfl⟩
  · intro s nowMs runId br reasons parkedHead newHead rem actors hFind hPh ⟨pBad, hpIn, hpFalse⟩
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleAuthorResweep requireBranchRun
      rw [hFind]; dsimp only
      cases hPol : br.policy with
      | none => exact ⟨_, rfl⟩
      | some pol =>
        dsimp only
        rw [hPh]; dsimp only
        cases hA : reasons.toList.all ParkingReason.isAuthorResweepable with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hEq : (newHead == parkedHead || br.allSubmittedHeads.contains newHead) with
          | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hRes : hasReservedSM1Defect s.ledger.sm1 br.defects with
            | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
            | false =>
              have hStgFalse : br.stagedClosures.all isNonWaivingStagedProposal = false := by
                cases hS : br.stagedClosures.all isNonWaivingStagedProposal with
                | false => rfl
                | true =>
                  have hT := List.all_eq_true.mp hS pBad hpIn
                  rw [hT] at hpFalse; cases hpFalse
              simp only [Bool.false_eq_true, hStgFalse, Bool.not_false, ↓reduceIte]
              exact ⟨_, rfl⟩
  · intro s nowMs runId br reasons parkedHead newHead rem actors hFind hPh hUnfixed
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleAuthorResweep requireBranchRun
      rw [hFind]; dsimp only
      cases hPol : br.policy with
      | none => exact ⟨_, rfl⟩
      | some pol =>
        dsimp only
        rw [hPh]; dsimp only
        cases hA : reasons.toList.all ParkingReason.isAuthorResweepable with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hEq : (newHead == parkedHead || br.allSubmittedHeads.contains newHead) with
          | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hRes : hasReservedSM1Defect s.ledger.sm1 br.defects with
            | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hStg : br.stagedClosures.all isNonWaivingStagedProposal with
              | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
              | true => simp only [Bool.not_true, Bool.false_eq_true, hUnfixed, ↓reduceIte]; exact ⟨_, rfl⟩
  · intro s nowMs runId br reasons parkedHead newHead rem actors hFind hPh hDirtyCust
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleAuthorResweep requireBranchRun
      rw [hFind]; dsimp only
      cases hPol : br.policy with
      | none => exact ⟨_, rfl⟩
      | some pol =>
        dsimp only
        rw [hPh]; dsimp only
        cases hA : reasons.toList.all ParkingReason.isAuthorResweepable with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hEq : (newHead == parkedHead || br.allSubmittedHeads.contains newHead) with
          | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hRes : hasReservedSM1Defect s.ledger.sm1 br.defects with
            | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hStg : br.stagedClosures.all isNonWaivingStagedProposal with
              | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hUnf : hasUnfixedStagedAtHead br.defects br.stagedClosures newHead with
                | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  unfold requireCleanPipelineCustody
                  cases hC : br.custody with
                  | none => exact ⟨_, rfl⟩
                  | some c =>
                    cases c with
                    | pipelineOwned _ _ _ cl =>
                      cases cl with
                      | clean => simp [isCleanPipelineCustody, hC] at hDirtyCust
                      | _ => exact ⟨_, rfl⟩
                    | userOwned _ | pushInProgress _ _ _ _ | strandedRecoverable _ _ _ _ | custodyReturned _ _ =>
                      exact ⟨_, rfl⟩
  · intro ownership s nowMs runId br newHead actors disp hReach hFind hStep
    have hInv := coreInv_of_reachable hReach
    have hStepCopy := hStep
    unfold step eraseToPersistedEvent stepPersisted at hStep
    dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleAuthorResweep at hStep
      have hReq : requireBranchRun s runId = .ok br := by unfold requireBranchRun; rw [hFind]
      have hBrRid : br.runId = runId := requireBranchRun_runId hReq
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
            cases hAllOk : reasons.toList.all ParkingReason.isAuthorResweepable with
            | false => simp only [hAllOk, Bool.not_false, ↓reduceIte] at hStep; cases hStep
            | true =>
              simp only [hAllOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hHeadEq : (newHead == parkedHead || br.allSubmittedHeads.contains newHead) with
              | true => simp only [hHeadEq, ↓reduceIte] at hStep; cases hStep
              | false =>
                simp only [hHeadEq, Bool.false_eq_true, ↓reduceIte] at hStep
                have hHeadNe : newHead ≠ parkedHead := fun hEq => by simp [hEq] at hHeadEq
                have hSubNe : newHead ≠ br.submittedHead := fun hEq => by
                  simp [hEq, BranchRunState.allSubmittedHeads] at hHeadEq
                have hNotPrev : newHead ∉ br.resweepSubmittedHeads := fun hMem => by
                  simp [BranchRunState.allSubmittedHeads, hMem] at hHeadEq
                cases hResSm1 : hasReservedSM1Defect s.ledger.sm1 br.defects with
                | true => simp only [hResSm1, ↓reduceIte] at hStep; cases hStep
                | false =>
                  simp only [hResSm1, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases hStgOk : br.stagedClosures.all isNonWaivingStagedProposal with
                  | false => simp only [hStgOk, Bool.not_false, ↓reduceIte] at hStep; cases hStep
                  | true =>
                    simp only [hStgOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                    cases hUnf : hasUnfixedStagedAtHead br.defects br.stagedClosures newHead with
                    | true => simp only [hUnf, ↓reduceIte] at hStep; cases hStep
                    | false =>
                      simp only [hUnf, Bool.false_eq_true, ↓reduceIte] at hStep
                      cases hCust : requireCleanPipelineCustody br with
                      | error _ => rw [hCust] at hStep; cases hStep
                      | ok _ =>
                        have hCleanCust : isCleanPipelineCustody br.custody = true := by
                          unfold requireCleanPipelineCustody at hCust
                          cases hC : br.custody with
                          | none => rw [hC] at hCust; cases hCust
                          | some c =>
                            rw [hC] at hCust
                            cases c with
                            | pipelineOwned _ _ _ cl =>
                              cases cl with
                              | clean => rfl
                              | _ => cases hCust
                            | userOwned _ | pushInProgress _ _ _ _ | strandedRecoverable _ _ _ _ | custodyReturned _ _ =>
                              cases hCust
                        rw [hCust] at hStep; dsimp only at hStep
                        cases hComp : validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId))
                            (actors.toList.eraseDups.filter fun a => !isActorRecordedOnAllChanges br a) none with
                        | error _ => rw [hComp] at hStep; cases hStep
                        | ok uComp =>
                          cases uComp; rw [hComp] at hStep; dsimp only at hStep
                          have hAllInLed : ∀ c ∈ br.changes, s.ledger.changeAuthors.any (fun p => p.1 == c.changeId) = true := by
                            intro c hc
                            obtain ⟨_, rec, hf, _⟩ := (hInv.branchRunsValid br (requireBranchRun_mem hReq)).2.2.2.1 c (List.mem_append_left _ hc)
                            exact List.any_eq_true.mpr ⟨(c.changeId, rec), List.mem_of_find?_eq_some hf, beq_self_eq_true _⟩
                          have hFold := fold_recordFixerOnRun_keys_rework actors.toList.eraseDups s.ledger br hAllInLed
                          rcases hPair : actors.toList.eraseDups.foldl
                              (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, br) with ⟨ledFix, br1⟩
                          rw [hPair] at hFold hStep
                          dsimp only at hFold hStep
                          obtain ⟨hKeys, _, hSm1, hRepoEq, hChIds, hRid1, hBranchEq, _, hRsh1⟩ := hFold
                          cases hStep
                          have hPost := step_preserves hInv hStepCopy
                          let repairStep := resweepRepairStep reasons rem
                          let normRem := normalizeCheckSteps rem
                          let cmd := EffectCommand.prepareResweepWorktree br1.runId ledFix.repo br1.branch parkedHead newHead
                          let pend := mkPendingEffectAtSeq ledFix.repo br1.runId (s.seqNo + 1) .prepareResweep cmd
                          let brOut : BranchRunState :=
                            { br1 with
                              phase := .awaitingEffect pend (.afterResweepWorktree parkedHead newHead normRem repairStep)
                              reconcileAttempts := 0
                              stepStartedAtMs := nowMs
                              roundStartedAtMs := nowMs
                              lastActivityAtMs := nowMs }
                          refine ⟨_, _, rfl, reasons, parkedHead, rem, rfl, hAllOk, hHeadNe, hSubNe, hNotPrev, rfl, rfl, rfl,
                            hCleanCust, hSm1, hKeys, brOut, pend, normRem, repairStep, ?_, hChIds, hRsh1, ?_, rfl, rfl, ?_⟩
                          · have hOutRid : brOut.runId = runId := hRid1.trans hBrRid
                            rw [← hOutRid]
                            exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
                          · intro a ha c hc
                            have hHas := fold_recordFixerOnRun_has_fixer (led := s.ledger) (br := br)
                              hInv.changeAuthorKeysNodup ((mem_eraseDups_iff actors.toList a).mpr ha)
                            rw [hPair] at hHas
                            exact (hHas.2 c hc).1
                          · simp [pend, cmd, mkPendingEffectAtSeq, hRid1, hBrRid, hRepoEq, hBranchEq]
          | _ => cases hStep
        | _ => rw [hPh] at hStep; cases hStep
  · intro ownership s s' nowMs key br pend parkedHead targetHead obsHead rem repairStep cl prepOk mods cmds
      hReach hFind hPh hUnsettled hStep
    have hInv := coreInv_of_reachable hReach
    have hPost := step_preserves hInv hStep
    unfold step eraseToPersistedEvent stepPersisted applyEffectCompleted at hStep
    have hReq : requireBranchRun s key.runId = .ok br := by unfold requireBranchRun; rw [hFind]
    have hBrRid : br.runId = key.runId := requireBranchRun_runId hReq
    dsimp only at hStep
    rw [hReq] at hStep; dsimp only at hStep
    simp only [hUnsettled, Bool.false_eq_true, ↓reduceIte] at hStep
    split at hStep
    · cases hStep
    · rw [hPh] at hStep; dsimp only at hStep
      split at hStep
      · cases hStep
      · unfold applyResweepWorktreePrepared at hStep
        dsimp only at hStep
        split at hStep
        · cases hStep
        · rename_i pol hPol
          let brSettled : BranchRunState :=
            { br with
              phase := .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep)
              settledEffects := br.settledEffects ++ [key]
              reconcileAttempts := 0
              lastActivityAtMs := nowMs }
          constructor
          · intro hBad
            have hUnsafe : (cl != .clean || !prepOk) = true := by
              rcases hBad with hNe | hFalse
              · have : (cl != .clean) = true := bne_iff_ne.mpr hNe
                simp [this]
              · simp [hFalse]
            simp only [hUnsafe, ↓reduceIte] at hStep
            cases hStep
            refine ⟨rfl, rfl, ?_⟩
            let moved := obsHead != parkedHead
            let reason := ParkingReason.pushSafetyBlocked
              s!"author re-sweep worktree prepare unsafe (clean={cl == .clean}, prepareOk={prepOk})"
            let brOut : BranchRunState :=
              { brSettled with
                stagedClosures := if moved then [] else brSettled.stagedClosures
                verifiedUpstreamCommits := if moved then [] else brSettled.verifiedUpstreamCommits
                custody := updateCustodyHead brSettled.custody brSettled.submittedHead obsHead cl
                phase := .parkedForOwner (NonEmptyList.singleton reason)
                  (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps rem) repairStep)
                stepStartedAtMs := nowMs
                lastActivityAtMs := nowMs }
            refine ⟨brOut, NonEmptyList.singleton reason, normalizeCheckSteps rem, ?_, rfl, rfl⟩
            have hOutRid : brOut.runId = key.runId := hBrRid
            rw [← hOutRid]
            exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
          · intro ⟨hClEq, hPrepTrue⟩
            subst hClEq; subst hPrepTrue
            simp only [bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hHM : (obsHead != targetHead) with
            | true => simp only [hHM, ↓reduceIte] at hStep; cases hStep
            | false =>
              have hObsEq : obsHead = targetHead := by simpa [bne_iff_ne] using hHM
              simp only [hHM, Bool.false_eq_true, ↓reduceIte] at hStep
              let led1 : RepoLedger := { s.ledger with totalFixReworkRounds := s.ledger.totalFixReworkRounds + 1 }
              let nextResweepHeads :=
                if brSettled.allSubmittedHeads.contains targetHead then
                  brSettled.resweepSubmittedHeads
                else
                  brSettled.resweepSubmittedHeads ++ [targetHead]
              have hTargetInNext : (brSettled.submittedHead :: nextResweepHeads).contains targetHead = true := by
                dsimp only [nextResweepHeads]
                cases hC : brSettled.allSubmittedHeads.contains targetHead with
                | true =>
                  simp only [↓reduceIte]
                  exact hC
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
              have hWithCust : ∀ {brCust : BranchRunState},
                  ((match NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                    | some protNel =>
                      Except.ok (finalizeTransition s led1
                        { brCust with
                          stagedClosures := []
                          phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                            (.resumeSweepStep .rebase targetHead CheckStep.allCore)
                          stepStartedAtMs := nowMs } nowMs [])
                    | none =>
                      if hasReservedSM1Defect s.ledger.sm1 brCust.defects ||
                         !brCust.stagedClosures.all isNonWaivingStagedProposal ||
                         hasUnfixedStagedAtHead brCust.defects brCust.stagedClosures targetHead then
                        let unresolved := collectUnresolvedParkingReasons s.ledger.sm1 brCust.defects
                        let rs := (NonEmptyList.ofList? unresolved).getD
                          (NonEmptyList.singleton (.pushSafetyBlocked "author re-sweep preconditions no longer hold at settlement"))
                        Except.ok (finalizeTransition s led1
                          { brCust with
                            stagedClosures := []
                            phase := .parkedForOwner rs (.resumeTwoPartClosure targetHead CheckStep.allCore)
                            stepStartedAtMs := nowMs } nowMs [])
                      else
                        match enterSweepStep s.branchRuns led1 (s.seqNo + 1) brCust CheckStep.allCore targetHead nowMs with
                        | .error err => .error err
                        | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)) = .ok (.appended s' cmds)) →
                  brCust.changes = br.changes → brCust.runId = br.runId → brCust.policy = br.policy →
                  brCust.allSubmittedHeads.contains targetHead = true →
                  obsHead = targetHead ∧
                  s'.ledger.sm1 = s.ledger.sm1 ∧
                  s'.ledger.changeAuthors = s.ledger.changeAuthors ∧
                  s'.ledger.totalFixReworkRounds = s.ledger.totalFixReworkRounds + 1 ∧
                  ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
                    br'.changes = br.changes ∧
                    br'.allSubmittedHeads.contains targetHead = true ∧
                    phasePendingRecheck br'.phase = CheckStep.allCore ∧
                    (∀ pol' protNel,
                      br.policy = some pol' →
                      NonEmptyList.ofList? (matchProtectedPaths pol' mods) = some protNel →
                      br'.phase = .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                        (.resumeSweepStep .rebase targetHead CheckStep.allCore)) := by
                intro brCust hTail hCCh hCRid hCPol hCSub
                cases hMP : NonEmptyList.ofList? (matchProtectedPaths pol mods) with
                | some protNel =>
                  rw [hMP] at hTail; cases hTail
                  let brOut : BranchRunState :=
                    { brCust with
                      stagedClosures := []
                      phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                        (.resumeSweepStep .rebase targetHead CheckStep.allCore)
                      stepStartedAtMs := nowMs
                      lastActivityAtMs := nowMs }
                  refine ⟨hObsEq, rfl, rfl, rfl, brOut, ?_, hCCh, hCSub, rfl, ?_⟩
                  · have hOutRid : brOut.runId = key.runId := hCRid.trans hBrRid
                    rw [← hOutRid]
                    exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
                  · intro pol' protNel' hPol' hProt'
                    have hPolEq : pol' = pol := Option.some.inj (hPol'.symm.trans hPol)
                    subst hPolEq
                    have hProtEq : protNel' = protNel := Option.some.inj (hProt'.symm.trans hMP)
                    subst hProtEq
                    rfl
                | none =>
                  rw [hMP] at hTail; dsimp only at hTail
                  cases hGuard : (hasReservedSM1Defect s.ledger.sm1 brCust.defects ||
                      !brCust.stagedClosures.all isNonWaivingStagedProposal ||
                      hasUnfixedStagedAtHead brCust.defects brCust.stagedClosures targetHead) with
                  | true =>
                    simp only [hGuard, ↓reduceIte] at hTail; cases hTail
                    let unresolved := collectUnresolvedParkingReasons s.ledger.sm1 brCust.defects
                    let rs := (NonEmptyList.ofList? unresolved).getD
                      (NonEmptyList.singleton (.pushSafetyBlocked "author re-sweep preconditions no longer hold at settlement"))
                    let brOut : BranchRunState :=
                      { brCust with
                        stagedClosures := []
                        phase := .parkedForOwner rs (.resumeTwoPartClosure targetHead CheckStep.allCore)
                        stepStartedAtMs := nowMs
                        lastActivityAtMs := nowMs }
                    refine ⟨hObsEq, rfl, rfl, rfl, brOut, ?_, hCCh, hCSub, rfl, ?_⟩
                    · have hOutRid : brOut.runId = key.runId := hCRid.trans hBrRid
                      rw [← hOutRid]
                      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
                    · intro pol' protNel' hPol' hProt'
                      have hPolEq : pol' = pol := Option.some.inj (hPol'.symm.trans hPol)
                      subst hPolEq
                      rw [hMP] at hProt'; cases hProt'
                  | false =>
                    simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hTail
                    have hCustPol : brCust.policy = some pol := hCPol.trans hPol
                    have hEnter : enterSweepStep s.branchRuns led1 (s.seqNo + 1) brCust CheckStep.allCore targetHead nowMs =
                        .ok (led1,
                          { brCust with
                            phase := .awaitingEffect
                              (mkPendingEffectAtSeq led1.repo brCust.runId (s.seqNo + 1) .sweepRebase
                                (.runTrustedCommand brCust.runId .rebase
                                  (match pol.rebaseStrategy with | .rebase => "git rebase" | .merge => "git merge")))
                              (.afterRebase targetHead CheckStep.allCore)
                            reconcileAttempts := 0
                            stepResumeAttempts := 0
                            stepStartedAtMs := nowMs
                            lastActivityAtMs := nowMs },
                          [(mkPendingEffectAtSeq led1.repo brCust.runId (s.seqNo + 1) .sweepRebase
                              (.runTrustedCommand brCust.runId .rebase
                                (match pol.rebaseStrategy with | .rebase => "git rebase" | .merge => "git merge"))).command]) := by
                      have hNorm : normalizeCheckSteps CheckStep.allCore = CheckStep.allCore := by decide
                      have hNext : nextSweepStep? CheckStep.allCore = some .rebase := by decide
                      simp only [enterSweepStep, hNorm, hNext, hCustPol]
                      rfl
                    rw [hEnter] at hTail; cases hTail
                    let brOut : BranchRunState :=
                      { brCust with
                        phase := .awaitingEffect
                          (mkPendingEffectAtSeq led1.repo brCust.runId (s.seqNo + 1) .sweepRebase
                            (.runTrustedCommand brCust.runId .rebase
                              (match pol.rebaseStrategy with | .rebase => "git rebase" | .merge => "git merge")))
                          (.afterRebase targetHead CheckStep.allCore)
                        reconcileAttempts := 0
                        stepResumeAttempts := 0
                        stepStartedAtMs := nowMs
                        roundStartedAtMs := nowMs
                        lastActivityAtMs := nowMs }
                    refine ⟨hObsEq, rfl, rfl, rfl, brOut, ?_, hCCh, hCSub, rfl, ?_⟩
                    · have hOutRid : brOut.runId = key.runId := hCRid.trans hBrRid
                      rw [← hOutRid]
                      exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)
                    · intro pol' protNel' hPol' hProt'
                      have hPolEq : pol' = pol := Option.some.inj (hPol'.symm.trans hPol)
                      subst hPolEq
                      rw [hMP] at hProt'; cases hProt'
              cases repairStep with
              | verify =>
                exact hWithCust (brCust :=
                  { brSettled with
                    verifyRepairRounds := min (brSettled.verifyRepairRounds + 1) pol.verifyMaxFixRounds
                    resweepSubmittedHeads := nextResweepHeads
                    custody := updateCustodyHead brSettled.custody brSettled.submittedHead targetHead .clean
                    verifiedUpstreamCommits := []
                    stepResumeAttempts := 0 }) hStep rfl rfl rfl hTargetInNext
              | rebase | review | document | lint =>
                exact hWithCust (brCust :=
                  { brSettled with
                    reviewRepairRounds := min (brSettled.reviewRepairRounds + 1) pol.reviewMaxFixRounds
                    resweepSubmittedHeads := nextResweepHeads
                    custody := updateCustodyHead brSettled.custody brSettled.submittedHead targetHead .clean
                    verifiedUpstreamCommits := []
                    stepResumeAttempts := 0 }) hStep rfl rfl rfl hTargetInNext

theorem o18_orphanReapFailClosed : OrphanReapFailClosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, witness_orphanReap⟩
  · intro s nowMs req hHeld
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleReapOrphanRun
      cases hReq : requireBranchRun s req.runId with
      | error e => exact ⟨e, rfl⟩
      | ok br =>
        dsimp only
        rw [hHeld]
        exact ⟨_, rfl⟩
  · intro s nowMs req br hFind hNone
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleReapOrphanRun requireBranchRun
      rw [hFind]; dsimp only
      cases req.lockState with
      | held => exact ⟨_, rfl⟩
      | unlockedOrMissing =>
        dsimp only
        rw [hNone]
        exact ⟨_, rfl⟩
  · intro s nowMs req br hFind hBadCust
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleReapOrphanRun requireBranchRun
      rw [hFind]; dsimp only
      cases req.lockState with
      | held => exact ⟨_, rfl⟩
      | unlockedOrMissing =>
        dsimp only
        cases orphanRunKindOfPhase br.phase with
        | none => exact ⟨_, rfl⟩
        | some kind =>
          dsimp only
          have hTrue : (currentHeadOfRun br != br.submittedHead ||
              !isOrphanCleanPersistedCustody br.custody br.submittedHead) = true := by
            rcases hBadCust with hNe | hFalse
            · have : (currentHeadOfRun br != br.submittedHead) = true := bne_iff_ne.mpr hNe
              simp [this]
            · simp [hFalse]
          simp only [hTrue, ↓reduceIte]
          exact ⟨_, rfl⟩
  · intro s nowMs req br hFind hBadWt
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleReapOrphanRun requireBranchRun
      rw [hFind]; dsimp only
      cases req.lockState with
      | held => exact ⟨_, rfl⟩
      | unlockedOrMissing =>
        dsimp only
        cases orphanRunKindOfPhase br.phase with
        | none => exact ⟨_, rfl⟩
        | some kind =>
          dsimp only
          cases hC : (currentHeadOfRun br != br.submittedHead ||
              !isOrphanCleanPersistedCustody br.custody br.submittedHead) with
          | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold orphanWorktreeArchiveRef?
            rcases hBadWt with ⟨h, cl, hEq⟩ | ⟨det, hEq⟩ | ⟨h, a, hEq, hBad⟩ | ⟨a, hEq, hBad⟩ | ⟨hEq, hReqArch⟩
            · rw [hEq]; exact ⟨_, rfl⟩
            · rw [hEq]; exact ⟨_, rfl⟩
            · rw [hEq]; dsimp only
              rcases hBad with hNe | hArchFalse
              · have hBne : (h != br.submittedHead) = true := bne_iff_ne.mpr hNe
                simp only [hBne, ↓reduceIte]; exact ⟨_, rfl⟩
              · by_cases hBne : (h != br.submittedHead) = true
                · simp only [hBne, ↓reduceIte]; exact ⟨_, rfl⟩
                · simp only [hBne, Bool.false_eq_true, hArchFalse, Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
            · rw [hEq]; dsimp only
              simp only [hBad, Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
            · rw [hEq]; dsimp only
              simp only [hReqArch, ↓reduceIte]; exact ⟨_, rfl⟩
  · intro s nowMs req br hFind hParked hNotAbsent
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleReapOrphanRun requireBranchRun
      rw [hFind]; dsimp only
      cases req.lockState with
      | held => exact ⟨_, rfl⟩
      | unlockedOrMissing =>
        dsimp only
        rw [hParked]; dsimp only
        cases hC : (currentHeadOfRun br != br.submittedHead ||
            !isOrphanCleanPersistedCustody br.custody br.submittedHead) with
        | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases orphanWorktreeArchiveRef? br.custody br.submittedHead req.worktreeState with
          | error e => exact ⟨e, rfl⟩
          | ok _ =>
            dsimp only
            have hTrigNone : orphanReapTrigger? .parked req.branchState br.lastActivityAtMs nowMs req.retentionMs = none := by
              unfold orphanReapTrigger?
              have hNe : (req.branchState == .verifiedAbsentLocallyAndRemote) = false := beq_false_of_ne hNotAbsent
              simp [hNe]
            rw [hTrigNone]
            exact ⟨_, rfl⟩
  · intro s nowMs req br hFind hDead hNotAbsent hYoung
    unfold step eraseToPersistedEvent stepPersisted
    dsimp only
    by_cases hTs : nowMs < s.lastTimestampMs
    · simp only [hTs, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hTs, ↓reduceIte]
      unfold handleReapOrphanRun requireBranchRun
      rw [hFind]; dsimp only
      cases req.lockState with
      | held => exact ⟨_, rfl⟩
      | unlockedOrMissing =>
        dsimp only
        rw [hDead]; dsimp only
        cases hC : (currentHeadOfRun br != br.submittedHead ||
            !isOrphanCleanPersistedCustody br.custody br.submittedHead) with
        | true => simp only [↓reduceIte]; exact ⟨_, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases orphanWorktreeArchiveRef? br.custody br.submittedHead req.worktreeState with
          | error e => exact ⟨e, rfl⟩
          | ok _ =>
            dsimp only
            have hTrigNone : orphanReapTrigger? .dead req.branchState br.lastActivityAtMs nowMs req.retentionMs = none := by
              unfold orphanReapTrigger?
              have hNe : (req.branchState == .verifiedAbsentLocallyAndRemote) = false := beq_false_of_ne hNotAbsent
              simp only [hNe, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
              rcases hYoung with hLt | hAge
              · have h1 : decide (nowMs ≥ br.lastActivityAtMs) = false := decide_eq_false (Nat.not_le.mpr hLt)
                simp [h1]
              · have h2 : decide (nowMs - br.lastActivityAtMs ≥ req.retentionMs) = false := decide_eq_false (Nat.not_le.mpr hAge)
                simp [h2]
            rw [hTrigNone]
            exact ⟨_, rfl⟩
  · intro ownership s nowMs req br disp hReach hFind hStep
    have hInv := coreInv_of_reachable hReach
    have hStepCopy := hStep
    unfold step eraseToPersistedEvent stepPersisted at hStep
    dsimp only at hStep
    split at hStep
    · cases hStep
    · unfold handleReapOrphanRun at hStep
      have hReq : requireBranchRun s req.runId = .ok br := by unfold requireBranchRun; rw [hFind]
      have hBrRid : br.runId = req.runId := requireBranchRun_runId hReq
      rw [hReq] at hStep; dsimp only at hStep
      cases hLock : req.lockState with
      | held => rw [hLock] at hStep; cases hStep
      | unlockedOrMissing =>
        rw [hLock] at hStep; dsimp only at hStep
        cases hKind : orphanRunKindOfPhase br.phase with
        | none => rw [hKind] at hStep; cases hStep
        | some kind =>
          rw [hKind] at hStep; dsimp only at hStep
          cases hC : (currentHeadOfRun br != br.submittedHead ||
              !isOrphanCleanPersistedCustody br.custody br.submittedHead) with
          | true => simp only [hC, ↓reduceIte] at hStep; cases hStep
          | false =>
            simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep
            have hHeadEq : currentHeadOfRun br = br.submittedHead := by
              have h1 : (currentHeadOfRun br != br.submittedHead) = false := (Bool.or_eq_false_iff.mp hC).1
              simpa [bne_iff_ne] using h1
            have hCustClean : isOrphanCleanPersistedCustody br.custody br.submittedHead = true := by
              have h2 : (!isOrphanCleanPersistedCustody br.custody br.submittedHead) = false := (Bool.or_eq_false_iff.mp hC).2
              simpa using h2
            cases hWt : orphanWorktreeArchiveRef? br.custody br.submittedHead req.worktreeState with
            | error _ => rw [hWt] at hStep; cases hStep
            | ok archivedRef? =>
              rw [hWt] at hStep; dsimp only at hStep
              cases hTrig : orphanReapTrigger? kind req.branchState br.lastActivityAtMs nowMs req.retentionMs with
              | none => rw [hTrig] at hStep; cases hStep
              | some trig =>
                rw [hTrig] at hStep; dsimp only at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · cases hStep
                    have hPost := step_preserves hInv hStepCopy
                    have hTrigCond : req.branchState = .verifiedAbsentLocallyAndRemote ∨
                        (kind = .dead ∧ nowMs ≥ br.lastActivityAtMs ∧ nowMs - br.lastActivityAtMs ≥ req.retentionMs) := by
                      unfold orphanReapTrigger? at hTrig
                      by_cases hAb : (req.branchState == .verifiedAbsentLocallyAndRemote) = true
                      · exact .inl (beq_iff_eq.mp hAb)
                      · simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hTrig
                        split at hTrig
                        · rename_i hCond
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                          exact .inr ⟨hCond.1.1, hCond.1.2, hCond.2⟩
                        · cases hTrig
                    have hPresentClean : ∀ h a, req.worktreeState = .presentClean h a →
                        h = br.submittedHead ∧ isValidArchiveRef a = true ∧ archivedRef? = some a := by
                      intro h a hEq
                      unfold orphanWorktreeArchiveRef? at hWt
                      rw [hEq] at hWt; dsimp only at hWt
                      split at hWt
                      · cases hWt
                      · split at hWt
                        · cases hWt
                        · cases hWt
                          rename_i h1 h2
                          exact ⟨by simpa [bne_iff_ne] using h1, by simpa using h2, rfl⟩
                    have hReqArch : custodyRequiresOrphanArchiveRef br.custody = true →
                        ∃ a, archivedRef? = some a ∧ isValidArchiveRef a = true := by
                      intro hNeed
                      unfold orphanWorktreeArchiveRef? at hWt
                      cases hWs : req.worktreeState with
                      | presentUnclean _ _ => rw [hWs] at hWt; cases hWt
                      | unreadable _ => rw [hWs] at hWt; cases hWt
                      | presentClean h a =>
                        rw [hWs] at hWt; dsimp only at hWt
                        split at hWt
                        · cases hWt
                        · split at hWt
                          · cases hWt
                          · cases hWt; rename_i _ h2; exact ⟨a, rfl, by simpa using h2⟩
                      | absent optA =>
                        rw [hWs] at hWt; dsimp only at hWt
                        cases optA with
                        | some a =>
                          dsimp only at hWt
                          split at hWt
                          · cases hWt
                          · cases hWt; rename_i h2; exact ⟨a, rfl, by simpa using h2⟩
                        | none =>
                          dsimp only at hWt
                          simp only [hNeed, ↓reduceIte] at hWt
                          cases hWt
                    have hAllArchValid : ∀ a, archivedRef? = some a → isValidArchiveRef a = true := by
                      intro a hEq
                      unfold orphanWorktreeArchiveRef? at hWt
                      cases hWs : req.worktreeState with
                      | presentUnclean _ _ => rw [hWs] at hWt; cases hWt
                      | unreadable _ => rw [hWs] at hWt; cases hWt
                      | presentClean h a0 =>
                        rw [hWs] at hWt; dsimp only at hWt
                        split at hWt
                        · cases hWt
                        · split at hWt
                          · cases hWt
                          · cases hWt; cases hEq; rename_i _ h2; simpa using h2
                      | absent optA =>
                        rw [hWs] at hWt; dsimp only at hWt
                        cases optA with
                        | some a0 =>
                          dsimp only at hWt
                          split at hWt
                          · cases hWt
                          · cases hWt; cases hEq; rename_i h2; simpa using h2
                        | none =>
                          dsimp only at hWt
                          split at hWt
                          · cases hWt
                          · cases hWt; cases hEq
                    let brOut : BranchRunState :=
                      { br with
                        stagedClosures := []
                        custody := some (.custodyReturned br.submittedHead archivedRef?)
                        phase := .aborted (trimStr req.reason) br.submittedHead
                        reconcileAttempts := 0
                        stepResumeAttempts := 0
                        ciPollAttempts := 0
                        stepStartedAtMs := nowMs
                        lastActivityAtMs := nowMs }
                    refine ⟨_, kind, archivedRef?, rfl, rfl, rfl, hHeadEq, hCustClean, hTrigCond,
                      hPresentClean, hReqArch, hAllArchValid, rfl, brOut, ?_, rfl, rfl, rfl, rfl⟩
                    have hOutRid : brOut.runId = req.runId := hBrRid
                    rw [← hOutRid]
                    exact findBranchRunByRunId?_of_mem_coreInv hPost.inv (self_mem_upsertBranchRun _ _)

end

end VandVCore.Proofs
