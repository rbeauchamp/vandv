module

public import VandVCore.Obligations
import all VandVCore.Types
import all VandVCore.Domain
import all VandVCore.Events

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

noncomputable def fromOk {ε α : Type} : (x : Except ε α) → x.isOk = true → α
  | .ok a, _ => a
  | .error _, h => nomatch h

theorem string_toLower_eq_of_toList (s : String) (h : s.toList.map Char.toLower = s.toList) :
    s.toLower = s :=
  String.toList_inj.mp (by rw [String.toLower, String.toList_map, h])

theorem trimNonWordChars_self (s : String)
    (ht : String.ofList ((s.toList.dropWhile (fun c => !isWordTokenChar c)).reverse.dropWhile
      (fun c => !isWordTokenChar c)).reverse = s)
    (hl : s.toList.map Char.toLower = s.toList) :
    trimNonWordChars s = s := by
  unfold trimNonWordChars
  dsimp only
  rw [ht]
  exact string_toLower_eq_of_toList s hl

theorem isNonVacuousProse_auth_token_check :
    isNonVacuousProse "auth token check" maxOwnerIntentBytes = true := by
  unfold isNonVacuousProse
  have h1 : trimStr "auth token check" = "auth token check" := by decide
  have h3 : splitWhitespaceFields "auth token check" = ["auth", "token", "check"] := by decide
  have ha : trimNonWordChars "auth" = "auth" := trimNonWordChars_self "auth" (by decide) (by decide)
  have ht : trimNonWordChars "token" = "token" := trimNonWordChars_self "token" (by decide) (by decide)
  have hc : trimNonWordChars "check" = "check" := trimNonWordChars_self "check" (by decide) (by decide)
  simp only [h1, h3, List.map_cons, List.map_nil, ha, ht, hc]
  decide

noncomputable def wRepo : RepoId := ⟨"r", by decide⟩
noncomputable def wCs1 : ChangeSetId := ⟨"cs1", by decide⟩
noncomputable def wCs2 : ChangeSetId := ⟨"cs2", by decide⟩
noncomputable def wCs3 : ChangeSetId := ⟨"cs3", by decide⟩
noncomputable def wCs4 : ChangeSetId := ⟨"cs4", by decide⟩
noncomputable def wChg1 : ChangeId := ⟨"c1", by decide⟩
noncomputable def wChg2 : ChangeId := ⟨"c2", by decide⟩
noncomputable def wChg3 : ChangeId := ⟨"c3", by decide⟩
noncomputable def wRun1 : RunId := ⟨"run1", by decide⟩
noncomputable def wRun2 : RunId := ⟨"run2", by decide⟩
noncomputable def wRun3 : RunId := ⟨"run3", by decide⟩
noncomputable def wRun4 : RunId := ⟨"run4", by decide⟩
noncomputable def wOwner : ActorId := ⟨"alice", by decide⟩
noncomputable def wAuthor : ActorId := ⟨"dev", by decide⟩
noncomputable def wFixer : ActorId := ⟨"fixer", by decide⟩
noncomputable def wChecker : ActorId := ⟨"chk", by decide⟩
noncomputable def wFind1 : FindingId := ⟨"f1", by decide⟩
noncomputable def wFind2 : FindingId := ⟨"f2", by decide⟩
noncomputable def wDef1 : DefectId := ⟨"def-f1", by decide⟩
noncomputable def wShaA : CommitSha := ⟨"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", by decide⟩
noncomputable def wShaB : CommitSha := ⟨"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", by decide⟩
noncomputable def wDigest : PolicyDigest := ⟨"d", by decide⟩
noncomputable def wBranch1 : BranchRef := ⟨"feat1", "main", by decide, by decide, by decide⟩
noncomputable def wBranch2 : BranchRef := ⟨"feat2", "main", by decide, by decide, by decide⟩
noncomputable def wBranch3 : BranchRef := ⟨"feat3", "main", by decide, by decide, by decide⟩
noncomputable def wBranch4 : BranchRef := ⟨"feat4", "main", by decide, by decide, by decide⟩
noncomputable def wIntent : NonVacuousIntent := ⟨"auth token check", isNonVacuousProse_auth_token_check⟩
noncomputable def wPrRef : PullRequestRef := ⟨"pr-1", by decide⟩
noncomputable def wRootCause : RootCause := ⟨.code, "missing check", by decide⟩
noncomputable def wSrc : DefectSource := ⟨wRepo, .classified .unvalidatedBoundaryInput .repoWide⟩
noncomputable def wOwnership : RepoOwnership :=
  { repo := wRepo, owners := NonEmptyList.singleton wOwner, humanOnlyGovernance := false }
noncomputable def wChange1 : ChangeRecord :=
  { changeId := wChg1, repo := wRepo, intent := wIntent, authorsAndFixers := NonEmptyList.singleton wAuthor }
noncomputable def wChange2 : ChangeRecord :=
  { changeId := wChg2, repo := wRepo, intent := wIntent, authorsAndFixers := NonEmptyList.singleton wAuthor }
noncomputable def wChange3 : ChangeRecord :=
  { changeId := wChg3, repo := wRepo, intent := wIntent, authorsAndFixers := NonEmptyList.singleton wAuthor }

noncomputable def wPolicyDisable : TrustedPolicySnapshot :=
  { repo := wRepo
    trustedDefaultBranch := "main"
    trustedCommitSha := wShaA
    digest := wDigest
    allowRepoCommands := false
    commands := ⟨none, none, none, none⟩
    testsAsEvidence := .allow
    noSurface := .park
    noSurfaceFastPath := ⟨false, [], false⟩
    openClaims := .park
    allowApproveOverFailure := false
    reviewMaxFixRounds := 3
    reviewMaxFixRoundsValid := by decide
    verifyMaxFixRounds := 3
    verifyMaxFixRoundsValid := by decide
    ignorePatterns := []
    pathInstructions := []
    lintCoveredByVerify := false
    prTemplatePath := none
    prBaseBranchOverride := none
    prPublishIntent := true
    prMinimalAppendix := true
    protectedPaths := []
    noCi := true
    disableProjectSettings := true
    rebaseStrategy := .rebase
    autoFixBudgets := ⟨3, 3, 1, 1⟩
    chronicChurnThreshold := 3
    thresholdValid := by decide }

noncomputable def wPolicyAllow : TrustedPolicySnapshot :=
  { wPolicyDisable with disableProjectSettings := false }

theorem wArchiveRun_valid : isValidArchiveRef "refs/vandv/archive/run" = true := by
  unfold isValidArchiveRef archiveRefPrefix
  rw [String.toList_split_char]
  simp [List.splitOn_eq_splitOnP, List.splitOnP_cons_eq_ite_modifyHead]
  decide

theorem wArchiveRunb_valid : isValidArchiveRef "refs/vandv/archive/runb" = true := by
  unfold isValidArchiveRef archiveRefPrefix
  rw [String.toList_split_char]
  simp [List.splitOn_eq_splitOnP, List.splitOnP_cons_eq_ite_modifyHead]
  decide

noncomputable def wPlanA : PrePushSafetyPlan :=
  { proposedHead := wShaA
    expectedRemoteHead := none
    containment := .ancestorOfTarget
    archiveRef := "refs/vandv/archive/run"
    archiveValid := wArchiveRun_valid
    cleanliness := .clean
    isClean := rfl }

noncomputable def wPlanB : PrePushSafetyPlan :=
  { proposedHead := wShaB
    expectedRemoteHead := none
    containment := .ancestorOfTarget
    archiveRef := "refs/vandv/archive/runb"
    archiveValid := wArchiveRunb_valid
    cleanliness := .clean
    isClean := rfl }

noncomputable def wForgePr1 : ForgePRInfo :=
  { prRef := wPrRef, branch := wBranch1.branch, liveBaseBranch := "main" }

noncomputable def wOwnerProof : OwnerAuthorityProof :=
  { repo := wRepo
    actor := wOwner
    isHuman := true
    checkedAuthorsAndFixers := []
    coordinatorDistinct := fun h => nomatch h }

noncomputable def wCheckerProof : IndependentCheckerProof :=
  { repo := wRepo
    actor := wChecker
    origin := .unattendedAutomation
    checkedAuthorsAndFixers := [wAuthor, wFixer]
    checkerDistinct := by decide }

noncomputable def wEntry1 : GateEntryRequest :=
  { repo := wRepo, changeSetId := wCs1, runId := wRun1, branch := wBranch1,
    changes := NonEmptyList.singleton wChange1, ownership := wOwnership, submittedHead := wShaA }

noncomputable def wEntry2 : GateEntryRequest :=
  { repo := wRepo, changeSetId := wCs2, runId := wRun2, branch := wBranch2,
    changes := NonEmptyList.singleton wChange1, ownership := wOwnership, submittedHead := wShaA }

noncomputable def wEntry3 : GateEntryRequest :=
  { repo := wRepo, changeSetId := wCs3, runId := wRun3, branch := wBranch3,
    changes := NonEmptyList.singleton wChange2, ownership := wOwnership, submittedHead := wShaA }

noncomputable def wEntry4 : GateEntryRequest :=
  { repo := wRepo, changeSetId := wCs4, runId := wRun4, branch := wBranch4,
    changes := NonEmptyList.singleton wChange3, ownership := wOwnership, submittedHead := wShaA }

noncomputable def wEntryBatch : GateEntryRequest :=
  { repo := wRepo, changeSetId := wCs1, runId := wRun1, branch := wBranch1,
    changes := ⟨wChange1, [wChange2]⟩, ownership := wOwnership, submittedHead := wShaA }

noncomputable def wFinding (fid : FindingId) (rid : RunId) (cid : ChangeId) (ckey : String) :
    ConfirmedDefectFinding :=
  { findingId := fid
    runId := rid
    source := wSrc
    attributedChanges := OccurrenceKey.normalize (NonEmptyList.singleton cid)
    rootCauses := NonEmptyList.singleton wRootCause
    contentKey := ckey
    description := "missing check"
    repairIntroduced := false }

noncomputable def wRevWith (sha : CommitSha) (fs : List GateFinding) : ReviewStepReport :=
  { headSha := sha
    reviewedPaths := ["a.lean"]
    allChangedPaths := NonEmptyList.singleton "a.lean"
    trustedReviewablePaths := ["a.lean"]
    findings := fs
    coverageComplete := by decide }

noncomputable def wRevClean (sha : CommitSha) : ReviewStepReport :=
  wRevWith sha []

noncomputable def wVerifyNoGo : VerifyStepReport :=
  { headSha := wShaA, verdict := .noGo [], findings := [] }

noncomputable def wVerifyNoSurface : VerifyStepReport :=
  { headSha := wShaA, verdict := .noSurface [], findings := [] }

noncomputable def wVerifyGo (sha : CommitSha) : VerifyStepReport :=
  { headSha := sha, verdict := .go (NonEmptyList.singleton (.pass "ok")) (by rfl), findings := [] }

noncomputable def nextStateOf :
    Except DomainRejection StepJournalDisposition → Option (KernelState × List EffectCommand)
  | .ok (.appended s' cmds) => some (s', cmds)
  | _ => none

theorem option_get_eq_some {α : Type} {o : Option α} (h : o.isSome = true) :
    o = some (o.get h) := by
  cases o with
  | none => cases h
  | some a => rfl

theorem except_fromOk_eq_ok {ε α : Type} {x : Except ε α} (h : x.isOk = true) :
    x = .ok (fromOk x h) := by
  cases x with
  | error _ => cases h
  | ok a => rfl

theorem step_eq_of_nextStateOf_isSome {s : KernelState} {t : Nat} {ev : InputEvent}
    (h : (nextStateOf (step s t ev)).isSome = true) :
    step s t ev =
      .ok (.appended ((nextStateOf (step s t ev)).get h).1 ((nextStateOf (step s t ev)).get h).2) := by
  generalize hs : step s t ev = r at h ⊢
  cases r with
  | error _ => simp [nextStateOf] at h
  | ok d =>
    cases d with
    | idempotentNoOp _ => simp [nextStateOf] at h
    | appended s' cmds => rfl

noncomputable def applyTrace (s : KernelState) : List (Nat × InputEvent) → Option KernelState
  | [] => some s
  | (t, ev) :: rest =>
    match nextStateOf (step s t ev) with
    | some (s', _) => applyTrace s' rest
    | none => none

theorem reachable_of_applyTrace {ownership : RepoOwnership} :
    ∀ (tr : List (Nat × InputEvent)) {s s' : KernelState},
      Reachable ownership s →
      applyTrace s tr = some s' →
      Reachable ownership s'
  | [], _, _, hs, h => by simp [applyTrace] at h; exact h ▸ hs
  | (t, ev) :: rest, s, s', hs, h => by
    unfold applyTrace at h
    cases hst : step s t ev with
    | error _ => simp [nextStateOf, hst] at h
    | ok d =>
      cases d with
      | idempotentNoOp _ => simp [nextStateOf, hst] at h
      | appended s1 cmds =>
        simp only [nextStateOf, hst] at h
        exact reachable_of_applyTrace rest (.step hs hst) h

theorem nonOwnerReachable_of_applyTrace {ownership : RepoOwnership} :
    ∀ (tr : List (Nat × InputEvent)) {s s' : KernelState},
      NonOwnerReachable ownership s →
      (∀ p ∈ tr, isNonOwnerEvent p.2) →
      applyTrace s tr = some s' →
      NonOwnerReachable ownership s'
  | [], _, _, hs, _, h => by simp [applyTrace] at h; exact h ▸ hs
  | (t, ev) :: rest, s, s', hs, hno, h => by
    unfold applyTrace at h
    cases hst : step s t ev with
    | error _ => simp [nextStateOf, hst] at h
    | ok d =>
      cases d with
      | idempotentNoOp _ => simp [nextStateOf, hst] at h
      | appended s1 cmds =>
        simp only [nextStateOf, hst] at h
        exact nonOwnerReachable_of_applyTrace rest
          (.step hs (hno (t, ev) List.mem_cons_self) hst)
          (fun p hp => hno p (List.mem_cons_of_mem _ hp)) h

noncomputable def kDer (rid : RunId) (seq : Nat) (tag : EffectTag) : IdempotencyKey :=
  IdempotencyKey.derive wRepo rid seq tag

noncomputable def enterToReviewEvents (entry : GateEntryRequest) (pol : TrustedPolicySnapshot) (baseSeq : Nat)
    (t0 : Nat) : List (Nat × InputEvent) :=
  [ (t0, .enterChangeSet entry)
  , (t0 + 1, .effectCompleted (kDer entry.runId (baseSeq + 1) .loadPolicy) (.policyLoaded pol))
  , (t0 + 2, .effectCompleted (kDer entry.runId (baseSeq + 2) .prepareWorktree)
      (.worktreePrepared "wt" entry.submittedHead .clean))
  , (t0 + 3, .effectCompleted (kDer entry.runId (baseSeq + 3) .sweepRebase)
      (.rebaseCompleted entry.submittedHead .clean true true [])) ]

noncomputable def cleanTraceToVerify : List (Nat × InputEvent) :=
  enterToReviewEvents wEntry1 wPolicyDisable 0 1 ++
  [ (5, .reviewStepReported wRun1 (wRevClean wShaA))
  , (6, .cleanStepCompleted wRun1 .document wShaA) ]

noncomputable def cleanTraceToPublishFacts : List (Nat × InputEvent) :=
  cleanTraceToVerify ++
  [ (7, .verifyStepReported wRun1 (wVerifyGo wShaA))
  , (8, .cleanStepCompleted wRun1 .lint wShaA) ]

noncomputable def cleanTraceFullPass : List (Nat × InputEvent) :=
  cleanTraceToPublishFacts ++
  [ (9, .effectCompleted (kDer wRun1 8 .preparePublishFacts) (.publishFactsReady wPlanA none))
  , (10, .effectCompleted (kDer wRun1 9 .pushSafety) (.pushSucceeded wShaA))
  , (11, .effectCompleted (kDer wRun1 10 .publishPr)
      (.pullRequestPublished wPrRef "main" wShaA true true))
  , (12, .effectCompleted (kDer wRun1 11 .cleanupWorktree) .worktreeCleaned) ]

noncomputable def o1Entry1 : JournalEntry := ⟨1, wRepo, 1, .enterChangeSet wEntry1⟩
noncomputable def o1Entry2 : JournalEntry :=
  ⟨2, wRepo, 2, .effectCompleted (kDer wRun1 1 .loadPolicy) (.policyLoaded wPolicyDisable)⟩
theorem o1Mid_ok : (replayFull wOwnership [o1Entry1]).isOk = true := by decide
noncomputable def o1Mid : KernelState := fromOk (replayFull wOwnership [o1Entry1]) o1Mid_ok
theorem o1Fin_ok : (replayFull wOwnership [o1Entry1, o1Entry2]).isOk = true := by decide
noncomputable def o1Fin : KernelState := fromOk (replayFull wOwnership [o1Entry1, o1Entry2]) o1Fin_ok

theorem cleanFullPass_ok : (applyTrace (init wOwnership) cleanTraceFullPass).isSome = true := by decide
noncomputable def sCleanFull : KernelState := (applyTrace (init wOwnership) cleanTraceFullPass).get cleanFullPass_ok
theorem sCleanFull_br_ok : (findBranchRunByRunId? sCleanFull wRun1).isSome = true := by decide
noncomputable def brCleanFull : BranchRunState := (findBranchRunByRunId? sCleanFull wRun1).get sCleanFull_br_ok

theorem cleanToVerify_ok : (applyTrace (init wOwnership) cleanTraceToVerify).isSome = true := by decide
noncomputable def sCleanVerify : KernelState := (applyTrace (init wOwnership) cleanTraceToVerify).get cleanToVerify_ok
theorem o7Step_ok :
    (nextStateOf (step sCleanVerify 7 (.verifyStepReported wRun1 wVerifyNoGo))).isSome = true := by decide
noncomputable def o7Pair := (nextStateOf (step sCleanVerify 7 (.verifyStepReported wRun1 wVerifyNoGo))).get o7Step_ok

noncomputable def trToNoSurf : List (Nat × InputEvent) :=
  cleanTraceToVerify ++ [(7, .verifyStepReported wRun1 wVerifyNoSurface)]
theorem trToNoSurf_ok : (applyTrace (init wOwnership) trToNoSurf).isSome = true := by decide
noncomputable def sNoSurf : KernelState := (applyTrace (init wOwnership) trToNoSurf).get trToNoSurf_ok
theorem sNoSurf_br_ok : (findBranchRunByRunId? sNoSurf wRun1).isSome = true := by decide
noncomputable def brNoSurf : BranchRunState := (findBranchRunByRunId? sNoSurf wRun1).get sNoSurf_br_ok
theorem o8Step_ok :
    (nextStateOf (step sNoSurf 8 (.ownerDecided (some wRun1) (.approveCleanNoSurface wOwnerProof)))).isSome = true := by
  decide
noncomputable def o8Pair :=
  (nextStateOf (step sNoSurf 8 (.ownerDecided (some wRun1) (.approveCleanNoSurface wOwnerProof)))).get o8Step_ok

noncomputable def trO9 : List (Nat × InputEvent) :=
  [ (1, .enterChangeSet wEntry1)
  , (2, .effectCompleted (kDer wRun1 1 .loadPolicy) (.policyLoaded wPolicyDisable)) ]
theorem trO9_ok : (applyTrace (init wOwnership) trO9).isSome = true := by decide
noncomputable def sO9 : KernelState := (applyTrace (init wOwnership) trO9).get trO9_ok
noncomputable def kO9 : IdempotencyKey := kDer wRun1 1 .loadPolicy
theorem sO9_br_ok : (findBranchRunByRunId? sO9 kO9.runId).isSome = true := by decide
noncomputable def brO9 : BranchRunState := (findBranchRunByRunId? sO9 kO9.runId).get sO9_br_ok

noncomputable def trO10 : List (Nat × InputEvent) :=
  [ (1, .enterChangeSet wEntry1)
  , (2, .effectCompleted (kDer wRun1 1 .loadPolicy) (.policyLoaded wPolicyDisable))
  , (3, .effectCompleted (kDer wRun1 2 .prepareWorktree) (.worktreePrepared "wt" wShaA .clean)) ]
theorem trO10_ok : (applyTrace (init wOwnership) trO10).isSome = true := by decide
noncomputable def sO10 : KernelState := (applyTrace (init wOwnership) trO10).get trO10_ok
noncomputable def evO10 : InputEvent :=
  .effectCompleted (kDer wRun1 3 .sweepRebase) (.rebaseCompleted wShaA .clean true true [])
theorem o10Step_ok : (nextStateOf (step sO10 4 evO10)).isSome = true := by decide
noncomputable def o10Pair := (nextStateOf (step sO10 4 evO10)).get o10Step_ok
theorem o10Br_ok : (findBranchRunByRunId? o10Pair.1 wRun1).isSome = true := by decide
noncomputable def brO10 : BranchRunState := (findBranchRunByRunId? o10Pair.1 wRun1).get o10Br_ok
noncomputable def firstAgentSpec? : List EffectCommand → Option AgentInvocationSpec
  | .invokeNeutralizedAgent spec :: _ => some spec
  | _ => none
theorem o10Spec_ok : (firstAgentSpec? o10Pair.2).isSome = true := by decide
noncomputable def specO10 : AgentInvocationSpec := (firstAgentSpec? o10Pair.2).get o10Spec_ok

theorem cleanToPub_ok : (applyTrace (init wOwnership) cleanTraceToPublishFacts).isSome = true := by decide
noncomputable def sCleanPub : KernelState := (applyTrace (init wOwnership) cleanTraceToPublishFacts).get cleanToPub_ok
noncomputable def kO14a : IdempotencyKey := kDer wRun1 8 .preparePublishFacts
noncomputable def kO14b : IdempotencyKey := kDer wRun1 9 .prePushAttest
theorem o14Step1_ok :
    (nextStateOf (step sCleanPub 9 (.effectCompleted kO14a (.publishFactsReady wPlanA (some wForgePr1))))).isSome = true := by
  decide
noncomputable def o14Pair1 :=
  (nextStateOf (step sCleanPub 9 (.effectCompleted kO14a (.publishFactsReady wPlanA (some wForgePr1))))).get o14Step1_ok
theorem o14Step2_ok :
    (nextStateOf (step o14Pair1.1 10 (.effectCompleted kO14b (.prePushAttestationWritten wForgePr1.prRef wPlanA.proposedHead)))).isSome = true := by
  decide
noncomputable def o14Pair2 :=
  (nextStateOf (step o14Pair1.1 10 (.effectCompleted kO14b (.prePushAttestationWritten wForgePr1.prRef wPlanA.proposedHead)))).get o14Step2_ok

noncomputable def defProposalDefer : ClosureProposal :=
  { defectId := wDef1
    instanceAction := .fixedBeforeLanding
    systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
    certifier := .independentChecker wCheckerProof
    fixerActor := some wFixer }

noncomputable def defProposalElim : ClosureProposal :=
  { defectId := wDef1
    instanceAction := .fixedBeforeLanding
    systemicAction := .proposeEliminatedUpstream (NonEmptyList.singleton .unrepresentableType) wShaB
    certifier := .independentChecker wCheckerProof
    fixerActor := some wFixer }

noncomputable def traceToDefRCA : List (Nat × InputEvent) :=
  enterToReviewEvents wEntry1 wPolicyAllow 0 1 ++
  [ (5, .reviewStepReported wRun1 (wRevWith wShaA
      [.confirmedDefect (wFinding wFind1 wRun1 wChg1 "k1")])) ]

noncomputable def traceAfterDeferSubmit : List (Nat × InputEvent) :=
  traceToDefRCA ++ [(6, .submitClosureProposals wRun1 (NonEmptyList.singleton defProposalDefer))]

noncomputable def traceDeferToLint : List (Nat × InputEvent) :=
  traceAfterDeferSubmit ++
  [ (7, .effectCompleted (kDer wRun1 6 .repairCommit)
      (.repairCommitLanded wShaB .clean wFixer ["a.lean"]))
  , (8, .effectCompleted (kDer wRun1 7 .sweepRebase) (.rebaseCompleted wShaB .clean true true []))
  , (9, .reviewStepReported wRun1 (wRevClean wShaB))
  , (10, .cleanStepCompleted wRun1 .document wShaB)
  , (11, .verifyStepReported wRun1 (wVerifyGo wShaB)) ]

noncomputable def traceDeferFinished : List (Nat × InputEvent) :=
  traceDeferToLint ++
  [ (12, .cleanStepCompleted wRun1 .lint wShaB)
  , (13, .effectCompleted (kDer wRun1 12 .preparePublishFacts) (.publishFactsReady wPlanB none))
  , (14, .effectCompleted (kDer wRun1 13 .pushSafety) (.pushSucceeded wShaB))
  , (15, .effectCompleted (kDer wRun1 14 .publishPr)
      (.pullRequestPublished wPrRef "main" wShaB true true))
  , (16, .effectCompleted (kDer wRun1 15 .cleanupWorktree) .worktreeCleaned) ]

noncomputable def traceToDeferredExpired : List (Nat × InputEvent) :=
  traceDeferFinished ++
  enterToReviewEvents wEntry3 wPolicyAllow 16 17 ++
  [ (21, .reviewStepReported wRun3 (wRevWith wShaA
      [.confirmedDefect (wFinding wFind2 wRun3 wChg2 "k2")])) ]

noncomputable def traceElimFinished : List (Nat × InputEvent) :=
  traceToDefRCA ++
  [ (6, .submitClosureProposals wRun1 (NonEmptyList.singleton defProposalElim))
  , (7, .effectCompleted (kDer wRun1 6 .verifyUpstreamCommit)
      (.upstreamCommitVerified wShaB true true))
  , (8, .effectCompleted (kDer wRun1 7 .repairCommit)
      (.repairCommitLanded wShaB .clean wFixer ["a.lean"]))
  , (9, .effectCompleted (kDer wRun1 8 .sweepRebase) (.rebaseCompleted wShaB .clean true true []))
  , (10, .reviewStepReported wRun1 (wRevClean wShaB))
  , (11, .cleanStepCompleted wRun1 .document wShaB)
  , (12, .verifyStepReported wRun1 (wVerifyGo wShaB))
  , (13, .cleanStepCompleted wRun1 .lint wShaB)
  , (14, .effectCompleted (kDer wRun1 13 .preparePublishFacts) (.publishFactsReady wPlanB none))
  , (15, .effectCompleted (kDer wRun1 14 .pushSafety) (.pushSucceeded wShaB))
  , (16, .effectCompleted (kDer wRun1 15 .publishPr)
      (.pullRequestPublished wPrRef "main" wShaB true true))
  , (17, .effectCompleted (kDer wRun1 16 .cleanupWorktree) .worktreeCleaned) ]

noncomputable def traceToElimFalsified : List (Nat × InputEvent) :=
  traceElimFinished ++
  enterToReviewEvents wEntry3 wPolicyAllow 17 18 ++
  [ (22, .reviewStepReported wRun3 (wRevWith wShaA
      [.confirmedDefect (wFinding wFind2 wRun3 wChg2 "k2")])) ]

theorem sDefRCA_ok : (applyTrace (init wOwnership) traceToDefRCA).isSome = true := by decide
noncomputable def sDefRCA : KernelState := (applyTrace (init wOwnership) traceToDefRCA).get sDefRCA_ok
theorem brDefRCA_ok : (findBranchRunByRunId? sDefRCA wRun1).isSome = true := by decide
noncomputable def brDefRCA : BranchRunState := (findBranchRunByRunId? sDefRCA wRun1).get brDefRCA_ok
theorem rDefRCA_ok : (findSM1? sDefRCA.ledger.sm1 wSrc).isSome = true := by decide
noncomputable def rDefRCA : SM1Record := (findSM1? sDefRCA.ledger.sm1 wSrc).get rDefRCA_ok
theorem o15Step_ok :
    (nextStateOf (step sDefRCA 6 (.submitClosureProposals wRun1 (NonEmptyList.singleton defProposalDefer)))).isSome = true := by
  decide
noncomputable def o15Pair :=
  (nextStateOf (step sDefRCA 6 (.submitClosureProposals wRun1 (NonEmptyList.singleton defProposalDefer)))).get o15Step_ok

theorem sDeferSubmit_ok : (applyTrace (init wOwnership) traceAfterDeferSubmit).isSome = true := by decide
noncomputable def sDeferSubmit : KernelState := (applyTrace (init wOwnership) traceAfterDeferSubmit).get sDeferSubmit_ok
noncomputable def kO3 : IdempotencyKey := kDer wRun1 6 .repairCommit
theorem o3Step_ok :
    (nextStateOf (step sDeferSubmit 7 (.effectCompleted kO3 (.repairCommitLanded wShaB .clean wFixer ["a.lean"])))).isSome = true := by
  decide
noncomputable def o3Pair :=
  (nextStateOf (step sDeferSubmit 7 (.effectCompleted kO3 (.repairCommitLanded wShaB .clean wFixer ["a.lean"])))).get o3Step_ok

theorem sDeferLint_ok : (applyTrace (init wOwnership) traceDeferToLint).isSome = true := by decide
noncomputable def sDeferLint : KernelState := (applyTrace (init wOwnership) traceDeferToLint).get sDeferLint_ok
theorem o13Step_ok :
    (nextStateOf (step sDeferLint 12 (.cleanStepCompleted wRun1 .lint wShaB))).isSome = true := by decide
noncomputable def o13Pair :=
  (nextStateOf (step sDeferLint 12 (.cleanStepCompleted wRun1 .lint wShaB))).get o13Step_ok
theorem o13Br_ok : (findBranchRunByRunId? o13Pair.1 wRun1).isSome = true := by decide
noncomputable def brO13 : BranchRunState := (findBranchRunByRunId? o13Pair.1 wRun1).get o13Br_ok
theorem o13Def_ok : brO13.defects.head?.isSome = true := by decide
noncomputable def defO13 : ChangeDefect := brO13.defects.head?.get o13Def_ok
theorem o13R_ok : (findSM1? o13Pair.1.ledger.sm1 wSrc).isSome = true := by decide
noncomputable def rO13 : SM1Record := (findSM1? o13Pair.1.ledger.sm1 wSrc).get o13R_ok

noncomputable def trO6 : List (Nat × InputEvent) :=
  traceDeferFinished ++ enterToReviewEvents wEntry2 wPolicyAllow 16 17
theorem sO6_ok : (applyTrace (init wOwnership) trO6).isSome = true := by decide
noncomputable def sO6 : KernelState := (applyTrace (init wOwnership) trO6).get sO6_ok
theorem brO6_ok : (findBranchRunByRunId? sO6 wRun2).isSome = true := by decide
noncomputable def brO6 : BranchRunState := (findBranchRunByRunId? sO6 wRun2).get brO6_ok
theorem rO6_ok : (findSM1? sO6.ledger.sm1 wSrc).isSome = true := by decide
noncomputable def rO6 : SM1Record := (findSM1? sO6.ledger.sm1 wSrc).get rO6_ok
noncomputable def fO6 : ConfirmedDefectFinding := wFinding wFind2 wRun2 wChg1 "k-sib"
noncomputable def repO6 : ReviewStepReport := wRevWith wShaA [.confirmedDefect fO6]
theorem o6Step_ok : (nextStateOf (step sO6 21 (.reviewStepReported wRun2 repO6))).isSome = true := by decide
noncomputable def o6Pair := (nextStateOf (step sO6 21 (.reviewStepReported wRun2 repO6))).get o6Step_ok

theorem sO4_ok : (applyTrace (init wOwnership) traceToDeferredExpired).isSome = true := by decide
noncomputable def sO4 : KernelState := (applyTrace (init wOwnership) traceToDeferredExpired).get sO4_ok
theorem rO4_ok : (findSM1? sO4.ledger.sm1 wSrc).isSome = true := by decide
noncomputable def rO4 : SM1Record := (findSM1? sO4.ledger.sm1 wSrc).get rO4_ok

noncomputable def trO11 : List (Nat × InputEvent) :=
  traceToDeferredExpired ++
  enterToReviewEvents wEntry4 wPolicyAllow 21 22 ++
  [ (26, .reviewStepReported wRun4 (wRevClean wShaA))
  , (27, .cleanStepCompleted wRun4 .document wShaA)
  , (28, .verifyStepReported wRun4 (wVerifyGo wShaA)) ]
theorem sO11_ok : (applyTrace (init wOwnership) trO11).isSome = true := by decide
noncomputable def sO11 : KernelState := (applyTrace (init wOwnership) trO11).get sO11_ok
theorem brO11_ok : (findBranchRunByRunId? sO11 wRun4).isSome = true := by decide
noncomputable def brO11 : BranchRunState := (findBranchRunByRunId? sO11 wRun4).get brO11_ok
theorem rO11_ok : (findSM1? sO11.ledger.sm1 wSrc).isSome = true := by decide
noncomputable def rO11 : SM1Record := (findSM1? sO11.ledger.sm1 wSrc).get rO11_ok

theorem sO5_ok : (applyTrace (init wOwnership) traceToElimFalsified).isSome = true := by decide
noncomputable def sO5 : KernelState := (applyTrace (init wOwnership) traceToElimFalsified).get sO5_ok
theorem rO5_ok : (findSM1? sO5.ledger.sm1 wSrc).isSome = true := by decide
noncomputable def rO5 : SM1Record := (findSM1? sO5.ledger.sm1 wSrc).get rO5_ok

noncomputable def trO16 : List (Nat × InputEvent) := enterToReviewEvents wEntryBatch wPolicyAllow 0 1
theorem sO16_ok : (applyTrace (init wOwnership) trO16).isSome = true := by decide
noncomputable def sO16 : KernelState := (applyTrace (init wOwnership) trO16).get sO16_ok
theorem brO16_ok : (findBranchRunByRunId? sO16 wRun1).isSome = true := by decide
noncomputable def brO16 : BranchRunState := (findBranchRunByRunId? sO16 wRun1).get brO16_ok
noncomputable def fO16a : ConfirmedDefectFinding := wFinding wFind1 wRun1 wChg1 "k1"
noncomputable def fO16b : ConfirmedDefectFinding := wFinding wFind2 wRun1 wChg2 "k2"
noncomputable def repO16 : ReviewStepReport := wRevWith wShaA [.confirmedDefect fO16a, .confirmedDefect fO16b]
theorem o16Step_ok : (nextStateOf (step sO16 5 (.reviewStepReported wRun1 repO16))).isSome = true := by decide
noncomputable def o16Pair := (nextStateOf (step sO16 5 (.reviewStepReported wRun1 repO16))).get o16Step_ok

noncomputable def wPolicyWithCi : TrustedPolicySnapshot :=
  { wPolicyDisable with noCi := false }

noncomputable def trToAwaitingCI : List (Nat × InputEvent) :=
  enterToReviewEvents wEntry1 wPolicyWithCi 0 1 ++
  [ (5, .reviewStepReported wRun1 (wRevClean wShaA))
  , (6, .cleanStepCompleted wRun1 .document wShaA)
  , (7, .verifyStepReported wRun1 (wVerifyGo wShaA))
  , (8, .cleanStepCompleted wRun1 .lint wShaA)
  , (9, .effectCompleted (kDer wRun1 8 .preparePublishFacts) (.publishFactsReady wPlanA none))
  , (10, .effectCompleted (kDer wRun1 9 .pushSafety) (.pushSucceeded wShaA))
  , (11, .effectCompleted (kDer wRun1 10 .publishPr)
      (.pullRequestPublished wPrRef "main" wShaA true true)) ]

theorem sAwaitingCI_ok : (applyTrace (init wOwnership) trToAwaitingCI).isSome = true := by decide
noncomputable def sAwaitingCI : KernelState := (applyTrace (init wOwnership) trToAwaitingCI).get sAwaitingCI_ok
theorem brAwaitingCI_ok : (findBranchRunByRunId? sAwaitingCI wRun1).isSome = true := by decide
noncomputable def brAwaitingCI : BranchRunState := (findBranchRunByRunId? sAwaitingCI wRun1).get brAwaitingCI_ok

noncomputable def trToEmptyExhausted : List (Nat × InputEvent) :=
  trToAwaitingCI ++
  [ (12, .forgeCIReported wRun1 (.emptyChecksRefused wShaA))
  , (13, .forgeCIReported wRun1 (.emptyChecksRefused wShaA))
  , (14, .forgeCIReported wRun1 (.emptyChecksRefused wShaA)) ]

theorem sEmptyExhausted_ok : (applyTrace (init wOwnership) trToEmptyExhausted).isSome = true := by decide
noncomputable def sEmptyExhausted : KernelState :=
  (applyTrace (init wOwnership) trToEmptyExhausted).get sEmptyExhausted_ok
theorem brEmptyExhausted_ok : (findBranchRunByRunId? sEmptyExhausted wRun1).isSome = true := by decide
noncomputable def brEmptyExhausted : BranchRunState :=
  (findBranchRunByRunId? sEmptyExhausted wRun1).get brEmptyExhausted_ok

noncomputable def wPolicyZeroReviewAutoFix : TrustedPolicySnapshot :=
  { wPolicyAllow with autoFixBudgets := { wPolicyAllow.autoFixBudgets with review := 0 } }

noncomputable def trToAutoFixExhausted : List (Nat × InputEvent) :=
  enterToReviewEvents wEntry1 wPolicyZeroReviewAutoFix 0 1 ++
  [ (5, .reviewStepReported wRun1 (wRevWith wShaA
      [.confirmedDefect (wFinding wFind1 wRun1 wChg1 "k1")]))
  , (6, .submitClosureProposals wRun1 (NonEmptyList.singleton defProposalDefer)) ]

theorem sAutoFixParked_ok : (applyTrace (init wOwnership) trToAutoFixExhausted).isSome = true := by decide
noncomputable def sAutoFixParked : KernelState :=
  (applyTrace (init wOwnership) trToAutoFixExhausted).get sAutoFixParked_ok
theorem brAutoFixParked_ok : (findBranchRunByRunId? sAutoFixParked wRun1).isSome = true := by decide
noncomputable def brAutoFixParked : BranchRunState :=
  (findBranchRunByRunId? sAutoFixParked wRun1).get brAutoFixParked_ok
theorem resweepStep_ok :
    (nextStateOf (step sAutoFixParked 7 (.authorResweep wRun1 wShaB (NonEmptyList.singleton wAuthor)))).isSome = true := by
  decide
noncomputable def resweepPair :=
  (nextStateOf (step sAutoFixParked 7 (.authorResweep wRun1 wShaB (NonEmptyList.singleton wAuthor)))).get resweepStep_ok
theorem brAutoFixResweepWait_ok : (findBranchRunByRunId? resweepPair.1 wRun1).isSome = true := by decide
noncomputable def brAutoFixResweepWait : BranchRunState :=
  (findBranchRunByRunId? resweepPair.1 wRun1).get brAutoFixResweepWait_ok
noncomputable def resweepPend : PendingEffect :=
  mkPendingEffectAtSeq wRepo wRun1 (sAutoFixParked.seqNo + 1) .prepareResweep
    (.prepareResweepWorktree wRun1 wRepo wBranch1 wShaA wShaB)
theorem resweepSettle_ok :
    (nextStateOf (step resweepPair.1 8
      (.effectCompleted resweepPend.idempotencyKey (.resweepWorktreePrepared wShaB .clean true [])))).isSome = true := by
  decide
noncomputable def resweepSettlePair :=
  (nextStateOf (step resweepPair.1 8
    (.effectCompleted resweepPend.idempotencyKey (.resweepWorktreePrepared wShaB .clean true [])))).get resweepSettle_ok
theorem brAutoFixResweepSettled_ok : (findBranchRunByRunId? resweepSettlePair.1 wRun1).isSome = true := by decide
noncomputable def brAutoFixResweepSettled : BranchRunState :=
  (findBranchRunByRunId? resweepSettlePair.1 wRun1).get brAutoFixResweepSettled_ok
theorem o8Br_ok : (findBranchRunByRunId? o8Pair.1 wRun1).isSome = true := by decide
noncomputable def brO8 : BranchRunState := (findBranchRunByRunId? o8Pair.1 wRun1).get o8Br_ok
theorem sDeferLint_br_ok : (findBranchRunByRunId? sDeferLint wRun1).isSome = true := by decide
noncomputable def brDeferLint : BranchRunState := (findBranchRunByRunId? sDeferLint wRun1).get sDeferLint_br_ok

noncomputable def wOwnershipHumanOnly : RepoOwnership :=
  { wOwnership with humanOnlyGovernance := true }

noncomputable def wEntryHumanOnly : GateEntryRequest :=
  { wEntry1 with ownership := wOwnershipHumanOnly }

noncomputable def trToHumanOnlyParked : List (Nat × InputEvent) :=
  enterToReviewEvents wEntryHumanOnly wPolicyZeroReviewAutoFix 0 1 ++
  [ (5, .reviewStepReported wRun1 (wRevWith wShaA
      [.confirmedDefect (wFinding wFind1 wRun1 wChg1 "k1")]))
  , (6, .submitClosureProposals wRun1 (NonEmptyList.singleton defProposalDefer)) ]

theorem sHumanOnlyParked_ok : (applyTrace (init wOwnershipHumanOnly) trToHumanOnlyParked).isSome = true := by decide
noncomputable def sHumanOnlyParked : KernelState :=
  (applyTrace (init wOwnershipHumanOnly) trToHumanOnlyParked).get sHumanOnlyParked_ok
theorem brHumanOnlyParked_ok : (findBranchRunByRunId? sHumanOnlyParked wRun1).isSome = true := by decide
noncomputable def brHumanOnlyParked : BranchRunState :=
  (findBranchRunByRunId? sHumanOnlyParked wRun1).get brHumanOnlyParked_ok

noncomputable def trToDeadRun : List (Nat × InputEvent) :=
  enterToReviewEvents wEntry1 wPolicyAllow 0 1

theorem sDeadRun_ok : (applyTrace (init wOwnership) trToDeadRun).isSome = true := by decide
noncomputable def sDeadRun : KernelState :=
  (applyTrace (init wOwnership) trToDeadRun).get sDeadRun_ok
theorem brDeadRun_ok : (findBranchRunByRunId? sDeadRun wRun1).isSome = true := by decide
noncomputable def brDeadRun : BranchRunState :=
  (findBranchRunByRunId? sDeadRun wRun1).get brDeadRun_ok

noncomputable def wOrphanReq1 : OrphanReapRequest :=
  { runId := wRun1
    lockState := .unlockedOrMissing
    branchState := .verifiedAbsentLocallyAndRemote
    worktreeState := .presentClean wShaA "refs/vandv/archive/run"
    retentionMs := 604800000
    reason := "orphan-gc-branch-deleted" }

noncomputable def wOrphanReq2 : OrphanReapRequest :=
  { runId := wRun1
    lockState := .unlockedOrMissing
    branchState := .unverifiable
    worktreeState := .presentClean wShaA "refs/vandv/archive/run"
    retentionMs := 1000
    reason := "orphan-gc-dead-past-retention" }

noncomputable def brOrphan1After : BranchRunState :=
  { brHumanOnlyParked with
    stagedClosures := []
    custody := some (.custodyReturned wShaA (some "refs/vandv/archive/run"))
    phase := .aborted "orphan-gc-branch-deleted" wShaA
    reconcileAttempts := 0
    stepResumeAttempts := 0
    ciPollAttempts := 0
    stepStartedAtMs := 7
    lastActivityAtMs := 7 }

noncomputable def sOrphan1After : KernelState :=
  { ledger := sHumanOnlyParked.ledger
    seqNo := sHumanOnlyParked.seqNo + 1
    lastTimestampMs := 7
    branchRuns := upsertBranchRun sHumanOnlyParked.branchRuns brOrphan1After }

noncomputable def brOrphan2After : BranchRunState :=
  { brDeadRun with
    stagedClosures := []
    custody := some (.custodyReturned wShaA (some "refs/vandv/archive/run"))
    phase := .aborted "orphan-gc-dead-past-retention" wShaA
    reconcileAttempts := 0
    stepResumeAttempts := 0
    ciPollAttempts := 0
    stepStartedAtMs := 2000
    lastActivityAtMs := 2000 }

noncomputable def sOrphan2After : KernelState :=
  { ledger := sDeadRun.ledger
    seqNo := sDeadRun.seqNo + 1
    lastTimestampMs := 2000
    branchRuns := upsertBranchRun sDeadRun.branchRuns brOrphan2After }

theorem orphanReap1_step_eq :
    step sHumanOnlyParked 7 (.reapOrphanRun wOrphanReq1) = .ok (.appended sOrphan1After []) := by
  have hTs : ¬ (7 < sHumanOnlyParked.lastTimestampMs) := by decide
  have hFind : findBranchRunByRunId? sHumanOnlyParked wRun1 = some brHumanOnlyParked :=
    option_get_eq_some brHumanOnlyParked_ok
  have hReq : requireBranchRun sHumanOnlyParked wRun1 = .ok brHumanOnlyParked := by
    unfold requireBranchRun; rw [hFind]
  have hKind : orphanRunKindOfPhase brHumanOnlyParked.phase = some .parked := by decide
  have hSub : brHumanOnlyParked.submittedHead = wShaA := by decide
  have hCustOk : (currentHeadOfRun brHumanOnlyParked != brHumanOnlyParked.submittedHead ||
      !isOrphanCleanPersistedCustody brHumanOnlyParked.custody brHumanOnlyParked.submittedHead) = false := by
    decide
  have hWtOk : orphanWorktreeArchiveRef? brHumanOnlyParked.custody brHumanOnlyParked.submittedHead
      wOrphanReq1.worktreeState = .ok (some "refs/vandv/archive/run") := by
    unfold orphanWorktreeArchiveRef? wOrphanReq1
    simp [hSub, wArchiveRun_valid]
  have hTrig : orphanReapTrigger? .parked wOrphanReq1.branchState brHumanOnlyParked.lastActivityAtMs 7
      wOrphanReq1.retentionMs = some .branchDeleted := by decide
  have hTrim : trimStr wOrphanReq1.reason = "orphan-gc-branch-deleted" := by decide
  have hCtrl : hasForbiddenControl wOrphanReq1.reason false = false := by decide
  unfold step eraseToPersistedEvent stepPersisted
  simp only [hTs, ↓reduceIte]
  unfold handleReapOrphanRun
  simp only [wOrphanReq1, hReq, hKind, hCustOk, Bool.false_eq_true, ↓reduceIte]
  rw [show orphanWorktreeArchiveRef? brHumanOnlyParked.custody brHumanOnlyParked.submittedHead
      (.presentClean wShaA "refs/vandv/archive/run") = .ok (some "refs/vandv/archive/run") from hWtOk]
  dsimp only
  rw [show orphanReapTrigger? .parked .verifiedAbsentLocallyAndRemote brHumanOnlyParked.lastActivityAtMs 7 604800000 =
      some .branchDeleted from hTrig]
  dsimp only
  have hTrim' : trimStr "orphan-gc-branch-deleted" = "orphan-gc-branch-deleted" := hTrim
  have hEmpty' : ("orphan-gc-branch-deleted" : String).isEmpty = false := by decide
  have hCtrl' : hasForbiddenControl "orphan-gc-branch-deleted" false = false := hCtrl
  simp only [hTrim', hEmpty', hCtrl', Bool.false_eq_true, ↓reduceIte, finalizeTransition,
    sOrphan1After, brOrphan1After, hSub]

theorem orphanReap2_step_eq :
    step sDeadRun 2000 (.reapOrphanRun wOrphanReq2) = .ok (.appended sOrphan2After []) := by
  have hTs : ¬ (2000 < sDeadRun.lastTimestampMs) := by decide
  have hFind : findBranchRunByRunId? sDeadRun wRun1 = some brDeadRun :=
    option_get_eq_some brDeadRun_ok
  have hReq : requireBranchRun sDeadRun wRun1 = .ok brDeadRun := by
    unfold requireBranchRun; rw [hFind]
  have hKind : orphanRunKindOfPhase brDeadRun.phase = some .dead := by decide
  have hSub : brDeadRun.submittedHead = wShaA := by decide
  have hCustOk : (currentHeadOfRun brDeadRun != brDeadRun.submittedHead ||
      !isOrphanCleanPersistedCustody brDeadRun.custody brDeadRun.submittedHead) = false := by
    decide
  have hWtOk : orphanWorktreeArchiveRef? brDeadRun.custody brDeadRun.submittedHead
      wOrphanReq2.worktreeState = .ok (some "refs/vandv/archive/run") := by
    unfold orphanWorktreeArchiveRef? wOrphanReq2
    simp [hSub, wArchiveRun_valid]
  have hTrig : orphanReapTrigger? .dead wOrphanReq2.branchState brDeadRun.lastActivityAtMs 2000
      wOrphanReq2.retentionMs = some .deadPastRetention := by decide
  have hTrim : trimStr wOrphanReq2.reason = "orphan-gc-dead-past-retention" := by decide
  have hCtrl : hasForbiddenControl wOrphanReq2.reason false = false := by decide
  unfold step eraseToPersistedEvent stepPersisted
  simp only [hTs, ↓reduceIte]
  unfold handleReapOrphanRun
  simp only [wOrphanReq2, hReq, hKind, hCustOk, Bool.false_eq_true, ↓reduceIte]
  rw [show orphanWorktreeArchiveRef? brDeadRun.custody brDeadRun.submittedHead
      (.presentClean wShaA "refs/vandv/archive/run") = .ok (some "refs/vandv/archive/run") from hWtOk]
  dsimp only
  rw [show orphanReapTrigger? .dead .unverifiable brDeadRun.lastActivityAtMs 2000 1000 =
      some .deadPastRetention from hTrig]
  dsimp only
  have hTrim' : trimStr "orphan-gc-dead-past-retention" = "orphan-gc-dead-past-retention" := hTrim
  have hEmpty' : ("orphan-gc-dead-past-retention" : String).isEmpty = false := by decide
  have hCtrl' : hasForbiddenControl "orphan-gc-dead-past-retention" false = false := hCtrl
  simp only [hTrim', hEmpty', hCtrl', Bool.false_eq_true, ↓reduceIte, finalizeTransition,
    sOrphan2After, brOrphan2After, hSub]

noncomputable def wObsFind : FindingId := ⟨"f-obs-doc", by decide⟩

noncomputable def wDocObs : GateFinding :=
  .nonBlockingObservation wObsFind wRun1 "minor doc formatting suggestion"

noncomputable def cleanTraceToDocument : List (Nat × InputEvent) :=
  enterToReviewEvents wEntry1 wPolicyDisable 0 1 ++
  [ (5, .reviewStepReported wRun1 (wRevClean wShaA)) ]

theorem cleanToDoc_ok : (applyTrace (init wOwnership) cleanTraceToDocument).isSome = true := by decide
noncomputable def sCleanDoc : KernelState :=
  (applyTrace (init wOwnership) cleanTraceToDocument).get cleanToDoc_ok
theorem sCleanDoc_br_ok : (findBranchRunByRunId? sCleanDoc wRun1).isSome = true := by decide
noncomputable def brCleanDoc : BranchRunState :=
  (findBranchRunByRunId? sCleanDoc wRun1).get sCleanDoc_br_ok

noncomputable def wDocDef1 : ConfirmedDefectFinding := wFinding wFind1 wRun1 wChg1 "doc-drift-1"
noncomputable def wDocDef2 : ConfirmedDefectFinding := wFinding wFind2 wRun1 wChg1 "doc-drift-2"

theorem pass1MultiDocStep_ok :
    (nextStateOf (step sCleanDoc 6
      (.pass1AutoEditReported wRun1 .document .documentFactualDefect wShaA [] none
        [wDocDef1, wDocDef2] [wDocObs]))).isSome = true := by decide
noncomputable def pass1MultiDocPair :=
  (nextStateOf (step sCleanDoc 6
    (.pass1AutoEditReported wRun1 .document .documentFactualDefect wShaA [] none
      [wDocDef1, wDocDef2] [wDocObs]))).get pass1MultiDocStep_ok
theorem pass1MultiDocBr_ok :
    (findBranchRunByRunId? pass1MultiDocPair.1 wRun1).isSome = true := by decide
noncomputable def brPass1MultiDoc : BranchRunState :=
  (findBranchRunByRunId? pass1MultiDocPair.1 wRun1).get pass1MultiDocBr_ok

noncomputable def wFlakeFind : FindingId := ⟨"f-flake-lint", by decide⟩

noncomputable def wLintFlake : GateFinding :=
  .infrastructureFlake wFlakeFind wRun1 "upstream-lint-service" "transient flake during lint pass"

noncomputable def cleanTraceToLint : List (Nat × InputEvent) :=
  cleanTraceToVerify ++
  [ (7, .verifyStepReported wRun1 (wVerifyGo wShaA)) ]

theorem cleanToLint_ok : (applyTrace (init wOwnership) cleanTraceToLint).isSome = true := by decide
noncomputable def sCleanLint : KernelState :=
  (applyTrace (init wOwnership) cleanTraceToLint).get cleanToLint_ok
theorem sCleanLint_br_ok : (findBranchRunByRunId? sCleanLint wRun1).isSome = true := by decide
noncomputable def brCleanLint : BranchRunState :=
  (findBranchRunByRunId? sCleanLint wRun1).get sCleanLint_br_ok

theorem pass1FlakeStep_ok :
    (nextStateOf (step sCleanLint 8
      (.pass1AutoEditReported wRun1 .lint .deterministicMechanicalFormat wShaA [] none
        [] [wLintFlake]))).isSome = true := by decide
noncomputable def pass1FlakePair :=
  (nextStateOf (step sCleanLint 8
    (.pass1AutoEditReported wRun1 .lint .deterministicMechanicalFormat wShaA [] none
      [] [wLintFlake]))).get pass1FlakeStep_ok
theorem pass1FlakeBr_ok :
    (findBranchRunByRunId? pass1FlakePair.1 wRun1).isSome = true := by decide
noncomputable def brPass1Flake : BranchRunState :=
  (findBranchRunByRunId? pass1FlakePair.1 wRun1).get pass1FlakeBr_ok

public section

theorem witness_o1 :
    ∃ (ownership : RepoOwnership) (prefixLog tailLog : List JournalEntry)
      (midState finalState : KernelState),
      prefixLog ≠ [] ∧ tailLog ≠ [] ∧
      replayFull ownership prefixLog = .ok midState ∧
      replaySnapshot ownership (takeSnapshot midState) tailLog = .ok finalState ∧
      replayFull ownership (prefixLog ++ tailLog) = .ok finalState :=
  ⟨wOwnership, [o1Entry1], [o1Entry2], o1Mid, o1Fin,
    by simp, by simp,
    except_fromOk_eq_ok o1Mid_ok,
    rfl,
    except_fromOk_eq_ok o1Fin_ok⟩

theorem witness_o12 : NonOwnerProgressWitness :=
  ⟨wOwnership, sCleanFull, brCleanFull, wShaA, some wPrRef,
    nonOwnerReachable_of_applyTrace cleanTraceFullPass .init (by
      intro p hp
      simp only [cleanTraceFullPass, cleanTraceToPublishFacts, cleanTraceToVerify,
        enterToReviewEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((h1 | h2) | h3) | h4
      · rcases h1 with rfl | rfl | rfl | rfl <;> exact trivial
      · rcases h2 with rfl | rfl <;> exact trivial
      · rcases h3 with rfl | rfl <;> exact trivial
      · rcases h4 with rfl | rfl | rfl | rfl <;> exact trivial) (option_get_eq_some cleanFullPass_ok),
    by decide, by decide⟩

theorem witness_o7 :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (report : VerifyStepReport) (claims : List VerifyClaimStatus),
      Reachable ownership s ∧
      report.verdict = .noGo claims ∧
      (report.findings.any GateFinding.isConfirmedDefect) = false ∧
      step s nowMs (.verifyStepReported runId report) = .ok (.appended s' []) := by
  have hstep := step_eq_of_nextStateOf_isSome o7Step_ok
  have hcmds : o7Pair.2 = [] := by decide
  change step sCleanVerify 7 (.verifyStepReported wRun1 wVerifyNoGo) = .ok (.appended o7Pair.1 o7Pair.2) at hstep
  rw [hcmds] at hstep
  exact ⟨wOwnership, sCleanVerify, o7Pair.1, 7, wRun1, wVerifyNoGo, [],
    reachable_of_applyTrace cleanTraceToVerify .init (option_get_eq_some cleanToVerify_ok),
    rfl, rfl, hstep⟩

theorem witness_o8 :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (cmds : List EffectCommand) (br : BranchRunState) (rs : NonEmptyList ParkingReason)
      (headSha : CommitSha) (rem : List CheckStep) (owner : OwnerAuthorityProof),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase = .parkedForOwner rs (.clearVerifyNoSurface headSha rem) ∧
      step s nowMs (.ownerDecided (some runId) (.approveCleanNoSurface owner)) = .ok (.appended s' cmds) :=
  ⟨wOwnership, sNoSurf, o8Pair.1, 8, wRun1, o8Pair.2, brNoSurf,
    NonEmptyList.singleton (.cleanVerifyNoSurface "verify reported clean no-surface under verify.no_surface: park"),
    wShaA, [.verify, .lint], wOwnerProof,
    reachable_of_applyTrace trToNoSurf .init (option_get_eq_some trToNoSurf_ok),
    option_get_eq_some sNoSurf_br_ok,
    by decide,
    step_eq_of_nextStateOf_isSome o8Step_ok⟩

theorem witness_o2_mint :
    ∃ (ownership : RepoOwnership) (actor : ActorId) (proof : OwnerAuthorityProof),
      AuthorityProof.mintOwner ownership actor .humanOwner .explicitInteractive [] = .ok proof :=
  ⟨wOwnership, wOwner, wOwnerProof, rfl⟩

theorem witness_o2_step :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (rid? : Option RunId)
      (dec : OwnerDecision) (cmds : List EffectCommand),
      Reachable ownership s ∧
      (ownerDecisionAuthorityRecord (eraseOwnerDecision dec)).origin = .explicitInteractive ∧
      step s nowMs (.ownerDecided rid? dec) = .ok (.appended s' cmds) := by
  obtain ⟨own, s, s', nowMs, rid, cmds, _, _, _, _, owner, hR, _, _, hstep⟩ := witness_o8
  exact ⟨own, s, s', nowMs, some rid, .approveCleanNoSurface owner, cmds, hR, rfl, hstep⟩

theorem witness_o9 :
    ∃ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState) (key : IdempotencyKey)
      (outcome : EffectOutcome) (observed : ObservedExternalFact),
      Reachable ownership s ∧
      findBranchRunByRunId? s key.runId = some br ∧
      br.settledEffects.contains key = true ∧
      step s s.lastTimestampMs (.effectCompleted key outcome) = .ok (.idempotentNoOp s) ∧
      step s s.lastTimestampMs (.reconcilePendingEffect key observed) = .ok (.idempotentNoOp s) := by
  have hfind : findBranchRunByRunId? sO9 kO9.runId = some brO9 := option_get_eq_some sO9_br_ok
  have hset : brO9.settledEffects.contains kO9 = true := by decide
  have h1 : step sO9 sO9.lastTimestampMs (.effectCompleted kO9 (.policyLoaded wPolicyDisable)) =
      .ok (.idempotentNoOp sO9) := by
    change applyEffectCompleted sO9 sO9.lastTimestampMs kO9 (.policyLoaded wPolicyDisable) =
      .ok (.idempotentNoOp sO9)
    unfold applyEffectCompleted requireBranchRun
    rw [hfind]
    simp only [hset, ↓reduceIte]
  have h2 : step sO9 sO9.lastTimestampMs (.reconcilePendingEffect kO9 (.policyObserved wPolicyDisable)) =
      .ok (.idempotentNoOp sO9) := by
    change handleReconcilePendingEffect sO9 sO9.lastTimestampMs kO9 (.policyObserved wPolicyDisable) =
      .ok (.idempotentNoOp sO9)
    unfold handleReconcilePendingEffect requireBranchRun
    rw [hfind]
    simp only [hset, ↓reduceIte]
  exact ⟨wOwnership, sO9, brO9, kO9, .policyLoaded wPolicyDisable, .policyObserved wPolicyDisable,
    reachable_of_applyTrace trO9 .init (option_get_eq_some trO9_ok),
    hfind, hset, h1, h2⟩

theorem witness_o10 :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (br : BranchRunState) (pol : TrustedPolicySnapshot)
      (spec : AgentInvocationSpec),
      Reachable ownership s ∧
      step s nowMs ev = .ok (.appended s' cmds) ∧
      s'.branchRuns.contains br = true ∧
      br.policy = some pol ∧
      pol.disableProjectSettings = true ∧
      cmds.contains (.invokeNeutralizedAgent spec) = true ∧
      spec.runId = br.runId :=
  ⟨wOwnership, sO10, o10Pair.1, 4, evO10, o10Pair.2, brO10, wPolicyDisable, specO10,
    reachable_of_applyTrace trO10 .init (option_get_eq_some trO10_ok),
    step_eq_of_nextStateOf_isSome o10Step_ok,
    by decide, by decide, by decide, by decide, by decide⟩

theorem witness_o14 :
    ∃ (ownership : RepoOwnership) (s s1 s2 : KernelState) (t1 t2 : Nat)
      (k1 k2 : IdempotencyKey) (plan : PrePushSafetyPlan) (pr : ForgePRInfo)
      (cmds1 cmds2 : List EffectCommand) (w : PushSafetyWitness),
      Reachable ownership s ∧
      step s t1 (.effectCompleted k1 (.publishFactsReady plan (some pr))) = .ok (.appended s1 cmds1) ∧
      cmds1 ≠ [] ∧
      step s1 t2 (.effectCompleted k2 (.prePushAttestationWritten pr.prRef plan.proposedHead)) = .ok (.appended s2 cmds2) ∧
      cmds2.contains (.pushWithSafety k2.runId w) = true ∧
      w.existingPr = some pr.prRef ∧
      w.prePushAttested = true :=
  ⟨wOwnership, sCleanPub, o14Pair1.1, o14Pair2.1, 9, 10, kO14a, kO14b, wPlanA, wForgePr1,
    o14Pair1.2, o14Pair2.2, PushSafetyWitness.afterVerifiedAttestation wPlanA wForgePr1.prRef,
    reachable_of_applyTrace cleanTraceToPublishFacts .init (option_get_eq_some cleanToPub_ok),
    step_eq_of_nextStateOf_isSome o14Step1_ok,
    by decide,
    step_eq_of_nextStateOf_isSome o14Step2_ok,
    by decide, rfl, rfl⟩

theorem witness_o15 :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (props : NonEmptyList ClosureProposal) (cmds : List EffectCommand)
      (ids : NonEmptyList DefectId) (rem : List CheckStep) (headSha : CommitSha) (r : SM1Record),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase = .firstPrinciplesRCA ids rem headSha ∧
      props.all (fun p => p.certifier.asOwner?.isNone) = true ∧
      s.ledger.sm1.contains r = true ∧
      r.state = .defectDetected ∧
      step s nowMs (.submitClosureProposals runId props) = .ok (.appended s' cmds) :=
  ⟨wOwnership, sDefRCA, o15Pair.1, 6, wRun1, brDefRCA, NonEmptyList.singleton defProposalDefer,
    o15Pair.2, NonEmptyList.singleton wDef1, [.review, .document, .verify, .lint], wShaA, rDefRCA,
    reachable_of_applyTrace traceToDefRCA .init (option_get_eq_some sDefRCA_ok),
    option_get_eq_some brDefRCA_ok,
    by decide, rfl, by decide, by decide,
    step_eq_of_nextStateOf_isSome o15Step_ok⟩

theorem witness_o3 :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
      (newHead : CommitSha) (fixer : ActorId) (mods : List String) (cmds : List EffectCommand),
      Reachable ownership s ∧
      step s nowMs (.effectCompleted key (.repairCommitLanded newHead .clean fixer mods)) = .ok (.appended s' cmds) :=
  ⟨wOwnership, sDeferSubmit, o3Pair.1, 7, kO3, wShaB, wFixer, ["a.lean"], o3Pair.2,
    reachable_of_applyTrace traceAfterDeferSubmit .init (option_get_eq_some sDeferSubmit_ok),
    step_eq_of_nextStateOf_isSome o3Step_ok⟩

theorem witness_o13 :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (rid : RunId) (br' : BranchRunState) (d : ChangeDefect) (r : SM1Record),
      Reachable ownership s ∧
      step s nowMs ev = .ok (.appended s' cmds) ∧
      cmds.any (fun
        | .preparePublishFacts rr _ _ _ => rr == rid
        | .writePrePushAttestation rr _ _ => rr == rid
        | .pushWithSafety rr _ => rr == rid
        | _ => false) = true ∧
      findBranchRunByRunId? s' rid = some br' ∧
      br'.defects.contains d = true ∧
      d.isClosed = true ∧
      s'.ledger.sm1.contains r = true ∧
      r.source = d.source ∧
      r.state.isStandingValidForLanding = true ∧
      r.isChronicChurnActive = false :=
  ⟨wOwnership, sDeferLint, o13Pair.1, 12, .cleanStepCompleted wRun1 .lint wShaB, o13Pair.2,
    wRun1, brO13, defO13, rO13,
    reachable_of_applyTrace traceDeferToLint .init (option_get_eq_some sDeferLint_ok),
    step_eq_of_nextStateOf_isSome o13Step_ok,
    by decide, option_get_eq_some o13Br_ok,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem witness_o6 :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (report : ReviewStepReport) (f : ConfirmedDefectFinding)
      (r0 : SM1Record) (bounds : NonEmptyList DeferralBound) (cert : PersistedAuthorityRecord)
      (originOcc : OccurrenceKey) (cmds : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      s.ledger.sm1.contains r0 = true ∧
      r0.source = f.source ∧
      r0.state = .deferredActive bounds cert originOcc ∧
      f.repairIntroduced = false ∧
      f.attributedChanges = originOcc ∧
      r0.seenOccurrences.contains originOcc = true ∧
      report.findings = [.confirmedDefect f] ∧
      step s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds) :=
  ⟨wOwnership, sO6, o6Pair.1, 21, wRun2, brO6, repO6, fO6, rO6,
    NonEmptyList.singleton .proportionality, wCheckerProof.toAuditRecord,
    OccurrenceKey.normalize (NonEmptyList.singleton wChg1), o6Pair.2,
    reachable_of_applyTrace trO6 .init (option_get_eq_some sO6_ok),
    option_get_eq_some brO6_ok,
    by decide, by decide, by decide, rfl, rfl, by decide, by decide,
    step_eq_of_nextStateOf_isSome o6Step_ok⟩

theorem witness_o4 :
    ∃ (ownership : RepoOwnership) (s : KernelState) (r : SM1Record)
      (priorBounds : NonEmptyList DeferralBound) (trig : DeferralExpiryTrigger),
      Reachable ownership s ∧
      s.ledger.sm1.contains r = true ∧
      r.state = .deferredExpired priorBounds trig :=
  ⟨wOwnership, sO4, rO4, NonEmptyList.singleton .proportionality,
    .recurrenceOnDistinctChange (OccurrenceKey.normalize (NonEmptyList.singleton wChg2)),
    reachable_of_applyTrace traceToDeferredExpired .init (option_get_eq_some sO4_ok),
    by decide, by decide⟩

theorem witness_o11 :
    ∃ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState) (pol : TrustedPolicySnapshot)
      (headSha : CommitSha) (nowMs : Nat) (rDebt : SM1Record),
      Reachable ownership s ∧
      s.ledger.sm1.contains rDebt = true ∧
      rDebt.state.isReservedOwnerState = true ∧
      s.branchRuns.contains br = true ∧
      br.policy = some pol ∧
      br.defects = [] ∧
      br.stagedClosures = [] ∧
      br.phase = .sweeping .lint [.lint] headSha ∧
      s.lastTimestampMs <= nowMs :=
  ⟨wOwnership, sO11, brO11, wPolicyAllow, wShaA, 29, rO11,
    reachable_of_applyTrace trO11 .init (option_get_eq_some sO11_ok),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem witness_o5 :
    ∃ (ownership : RepoOwnership) (s : KernelState) (r : SM1Record)
      (priorForms : NonEmptyList EliminationForm) (falsifying : OccurrenceKey),
      Reachable ownership s ∧
      s.ledger.sm1.contains r = true ∧
      r.state = .eliminationFalsified priorForms falsifying :=
  ⟨wOwnership, sO5, rO5, NonEmptyList.singleton .unrepresentableType,
    OccurrenceKey.normalize (NonEmptyList.singleton wChg2),
    reachable_of_applyTrace traceToElimFalsified .init (option_get_eq_some sO5_ok),
    by decide, by decide⟩

theorem witness_o16 :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (report : ReviewStepReport) (f1 f2 : ConfirmedDefectFinding)
      (src : DefectSource) (c1 c2 : ChangeId) (cmds : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      c1 ≠ c2 ∧
      f1.source = src ∧ f2.source = src ∧
      f1.attributedChanges = OccurrenceKey.normalize (NonEmptyList.singleton c1) ∧
      f2.attributedChanges = OccurrenceKey.normalize (NonEmptyList.singleton c2) ∧
      f1.repairIntroduced = false ∧ f2.repairIntroduced = false ∧
      br.defects.all (fun d =>
        d.source != src || (d.attributedChanges != f1.attributedChanges && d.attributedChanges != f2.attributedChanges)) = true ∧
      report.findings = [.confirmedDefect f1, .confirmedDefect f2] ∧
      step s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds) :=
  ⟨wOwnership, sO16, o16Pair.1, 5, wRun1, brO16, repO16, fO16a, fO16b, wSrc, wChg1, wChg2, o16Pair.2,
    reachable_of_applyTrace trO16 .init (option_get_eq_some sO16_ok),
    option_get_eq_some brO16_ok,
    by decide, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide,
    step_eq_of_nextStateOf_isSome o16Step_ok⟩

theorem witness_emptyChecksRefused_grace :
    ∃ (ownership : RepoOwnership) (s : KernelState) (nowMs : Nat)
      (runId : RunId) (br : BranchRunState) (headSha : CommitSha) (prRef : PullRequestRef),
      Reachable ownership s ∧
      s.lastTimestampMs ≤ nowMs ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase = .awaitingCI headSha prRef ∧
      br.ciPollAttempts + 1 < defaultMaxEmptyCIPollAttempts :=
  ⟨wOwnership, sAwaitingCI, 12, wRun1, brAwaitingCI, wShaA, wPrRef,
    reachable_of_applyTrace trToAwaitingCI .init (option_get_eq_some sAwaitingCI_ok),
    by decide, option_get_eq_some brAwaitingCI_ok, by decide, by decide⟩

theorem witness_emptyChecksRefused_exhausted :
    ∃ (ownership : RepoOwnership) (s : KernelState) (nowMs : Nat)
      (runId : RunId) (br : BranchRunState) (headSha : CommitSha) (prRef : PullRequestRef),
      Reachable ownership s ∧
      s.lastTimestampMs ≤ nowMs ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase = .awaitingCI headSha prRef ∧
      br.ciPollAttempts + 1 ≥ defaultMaxEmptyCIPollAttempts :=
  ⟨wOwnership, sEmptyExhausted, 15, wRun1, brEmptyExhausted, wShaA, wPrRef,
    reachable_of_applyTrace trToEmptyExhausted .init (option_get_eq_some sEmptyExhausted_ok),
    by decide, option_get_eq_some brEmptyExhausted_ok, by decide, by decide⟩

theorem witness_authorResweep :
    ∃ (ownership : RepoOwnership) (s s1 s2 : KernelState) (t1 t2 : Nat) (runId : RunId)
      (br br1 : BranchRunState) (parkedHead newHead : CommitSha) (rem rem' : List CheckStep)
      (repairStep : CheckStep) (actors : NonEmptyList ActorId) (pend : PendingEffect)
      (cmds1 cmds2 : List EffectCommand),
      NonOwnerReachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase = .parkedForOwner (NonEmptyList.singleton (.autoFixBudgetExhausted .review))
        (.resumeTwoPartClosure parkedHead rem) ∧
      newHead ≠ parkedHead ∧
      step s t1 (.authorResweep runId newHead actors) = .ok (.appended s1 cmds1) ∧
      findBranchRunByRunId? s1 runId = some br1 ∧
      br1.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead newHead rem' repairStep) ∧
      step s1 t2 (.effectCompleted pend.idempotencyKey (.resweepWorktreePrepared newHead .clean true [])) = .ok (.appended s2 cmds2) ∧
      s2.ledger.totalFixReworkRounds = s.ledger.totalFixReworkRounds + 1 :=
  ⟨wOwnership, sAutoFixParked, resweepPair.1, resweepSettlePair.1, 7, 8, wRun1,
    brAutoFixParked, brAutoFixResweepWait, wShaA, wShaB,
    [.review, .document, .verify, .lint], [.review, .document, .verify, .lint], .review,
    NonEmptyList.singleton wAuthor, resweepPend, resweepPair.2, resweepSettlePair.2,
    nonOwnerReachable_of_applyTrace trToAutoFixExhausted .init (by
      intro p hp
      simp only [trToAutoFixExhausted, enterToReviewEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h1 | h2
      · rcases h1 with rfl | rfl | rfl | rfl <;> exact trivial
      · rcases h2 with rfl | rfl
        · exact trivial
        · unfold isNonOwnerEvent; decide) (option_get_eq_some sAutoFixParked_ok),
    option_get_eq_some brAutoFixParked_ok,
    by decide,
    by decide,
    step_eq_of_nextStateOf_isSome resweepStep_ok,
    option_get_eq_some brAutoFixResweepWait_ok,
    by decide,
    step_eq_of_nextStateOf_isSome resweepSettle_ok,
    by decide⟩

theorem witness_orphanReap :
    ∃ (ownership1 ownership2 : RepoOwnership)
      (s1 s1' s2 s2' : KernelState) (t1 t2 : Nat)
      (req1 req2 : OrphanReapRequest) (br1 br1' br2 br2' : BranchRunState) (arch1 : String),
      ownership1.humanOnlyGovernance = true ∧
      NonOwnerReachable ownership1 s1 ∧
      findBranchRunByRunId? s1 req1.runId = some br1 ∧
      orphanRunKindOfPhase br1.phase = some .parked ∧
      req1.branchState = .verifiedAbsentLocallyAndRemote ∧
      req1.worktreeState = .presentClean br1.submittedHead arch1 ∧
      isValidArchiveRef arch1 = true ∧
      step s1 t1 (.reapOrphanRun req1) = .ok (.appended s1' []) ∧
      s1'.ledger = s1.ledger ∧
      findBranchRunByRunId? s1' req1.runId = some br1' ∧
      br1'.phase = .aborted (trimStr req1.reason) br1.submittedHead ∧
      br1'.custody = some (.custodyReturned br1.submittedHead (some arch1)) ∧
      NonOwnerReachable ownership2 s2 ∧
      findBranchRunByRunId? s2 req2.runId = some br2 ∧
      orphanRunKindOfPhase br2.phase = some .dead ∧
      req2.branchState = .unverifiable ∧
      t2 ≥ br2.lastActivityAtMs ∧
      t2 - br2.lastActivityAtMs ≥ req2.retentionMs ∧
      step s2 t2 (.reapOrphanRun req2) = .ok (.appended s2' []) ∧
      s2'.ledger = s2.ledger ∧
      findBranchRunByRunId? s2' req2.runId = some br2' ∧
      br2'.phase = .aborted (trimStr req2.reason) br2.submittedHead :=
  ⟨wOwnershipHumanOnly, wOwnership,
    sHumanOnlyParked, sOrphan1After, sDeadRun, sOrphan2After,
    7, 2000, wOrphanReq1, wOrphanReq2,
    brHumanOnlyParked, brOrphan1After, brDeadRun, brOrphan2After,
    "refs/vandv/archive/run",
    rfl,
    nonOwnerReachable_of_applyTrace trToHumanOnlyParked .init (by
      intro p hp
      simp only [trToHumanOnlyParked, enterToReviewEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h1 | h2
      · rcases h1 with rfl | rfl | rfl | rfl <;> exact trivial
      · rcases h2 with rfl | rfl
        · exact trivial
        · unfold isNonOwnerEvent; decide) (option_get_eq_some sHumanOnlyParked_ok),
    option_get_eq_some brHumanOnlyParked_ok,
    by decide,
    rfl,
    by have hSub : brHumanOnlyParked.submittedHead = wShaA := by decide
       rw [hSub]; rfl,
    wArchiveRun_valid,
    orphanReap1_step_eq,
    rfl,
    by decide,
    by decide,
    by decide,
    nonOwnerReachable_of_applyTrace trToDeadRun .init (by
      intro p hp
      simp only [trToDeadRun, enterToReviewEvents, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact trivial) (option_get_eq_some sDeadRun_ok),
    option_get_eq_some brDeadRun_ok,
    by decide,
    rfl,
    by decide,
    by decide,
    orphanReap2_step_eq,
    rfl,
    by decide,
    by decide⟩

theorem witness_roundTimer :
    (∃ (ownership : RepoOwnership) (s s1 s2 : KernelState) (t1 t2 : Nat) (runId : RunId)
      (br br1 br2 : BranchRunState) (newHead : CommitSha)
      (actors : NonEmptyList ActorId) (pend : PendingEffect)
      (cmds1 cmds2 : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase.isParked = true ∧
      br.roundStartedAtMs < t1 ∧
      t1 < t2 ∧
      step s t1 (.authorResweep runId newHead actors) = .ok (.appended s1 cmds1) ∧
      findBranchRunByRunId? s1 runId = some br1 ∧
      br1.phase.isWorking = true ∧
      br1.roundStartedAtMs = t1 ∧
      step s1 t2 (.effectCompleted pend.idempotencyKey (.resweepWorktreePrepared newHead .clean true [])) =
        .ok (.appended s2 cmds2) ∧
      findBranchRunByRunId? s2 runId = some br2 ∧
      br2.phase.isWorking = true ∧
      br2.roundStartedAtMs = t2) ∧
    (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br br' : BranchRunState) (owner : OwnerAuthorityProof) (cmds : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase.isParked = true ∧
      br.roundStartedAtMs < nowMs ∧
      step s nowMs (.ownerDecided (some runId) (.approveCleanNoSurface owner)) = .ok (.appended s' cmds) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      br'.phase.isWorking = true ∧
      br'.roundStartedAtMs = nowMs) ∧
    (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br br' : BranchRunState) (headSha : CommitSha) (cmds : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      br.phase = .sweeping .lint [.lint] headSha ∧
      br.roundStartedAtMs < nowMs ∧
      step s nowMs (.cleanStepCompleted runId .lint headSha) = .ok (.appended s' cmds) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      br'.phase.isWorking = true ∧
      br'.roundStartedAtMs = br.roundStartedAtMs) :=
  ⟨⟨wOwnership, sAutoFixParked, resweepPair.1, resweepSettlePair.1, 7, 8, wRun1,
      brAutoFixParked, brAutoFixResweepWait, brAutoFixResweepSettled, wShaB,
      NonEmptyList.singleton wAuthor, resweepPend, resweepPair.2, resweepSettlePair.2,
      reachable_of_applyTrace trToAutoFixExhausted .init (option_get_eq_some sAutoFixParked_ok),
      option_get_eq_some brAutoFixParked_ok,
      by decide, by decide, by decide,
      step_eq_of_nextStateOf_isSome resweepStep_ok,
      option_get_eq_some brAutoFixResweepWait_ok,
      by decide, by decide,
      step_eq_of_nextStateOf_isSome resweepSettle_ok,
      option_get_eq_some brAutoFixResweepSettled_ok,
      by decide, by decide⟩,
    ⟨wOwnership, sNoSurf, o8Pair.1, 8, wRun1, brNoSurf, brO8, wOwnerProof, o8Pair.2,
      reachable_of_applyTrace trToNoSurf .init (option_get_eq_some trToNoSurf_ok),
      option_get_eq_some sNoSurf_br_ok,
      by decide, by decide,
      step_eq_of_nextStateOf_isSome o8Step_ok,
      option_get_eq_some o8Br_ok,
      by decide, by decide⟩,
    ⟨wOwnership, sDeferLint, o13Pair.1, 12, wRun1, brDeferLint, brO13, wShaB, o13Pair.2,
      reachable_of_applyTrace traceDeferToLint .init (option_get_eq_some sDeferLint_ok),
      option_get_eq_some sDeferLint_br_ok,
      by decide, by decide,
      step_eq_of_nextStateOf_isSome o13Step_ok,
      option_get_eq_some o13Br_ok,
      by decide, by decide⟩⟩

theorem witness_pass1_multiDefect_readOnly :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br br' : BranchRunState) (headSha : CommitSha)
      (f1 f2 : ConfirmedDefectFinding) (obs : GateFinding)
      (openIds : NonEmptyList DefectId) (rem : List CheckStep) (cmds : List EffectCommand),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      step s nowMs (.pass1AutoEditReported runId .document .documentFactualDefect headSha [] none [f1, f2] [obs]) =
        .ok (.appended s' cmds) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      br'.defects.length = 2 ∧
      br'.phase = .firstPrinciplesRCA openIds rem headSha ∧
      openIds.length = 2 ∧
      s'.ledger.totalConfirmedDefectsObserved = 2 ∧
      s'.ledger.totalNonBlockingObservations = 1 ∧
      s'.ledger.changeAuthors = s.ledger.changeAuthors := by
  refine ⟨wOwnership, sCleanDoc, pass1MultiDocPair.1, 6, wRun1, brCleanDoc, brPass1MultiDoc, wShaA,
    wDocDef1, wDocDef2, wDocObs, ?_, ?_, pass1MultiDocPair.2,
    reachable_of_applyTrace cleanTraceToDocument .init (option_get_eq_some cleanToDoc_ok),
    option_get_eq_some sCleanDoc_br_ok,
    step_eq_of_nextStateOf_isSome pass1MultiDocStep_ok,
    option_get_eq_some pass1MultiDocBr_ok,
    by decide, ?_, ?_, by decide, by decide, by decide⟩
  · exact
      match brPass1MultiDoc.phase with
      | .firstPrinciplesRCA ids _ _ => ids
      | _ => NonEmptyList.singleton wDef1
  · exact
      match brPass1MultiDoc.phase with
      | .firstPrinciplesRCA _ rem _ => rem
      | _ => []
  · decide
  · decide

theorem witness_pass1_flake_parks :
    ∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br br' : BranchRunState) (headSha : CommitSha) (flake : GateFinding)
      (fsrc : String) (rem : List CheckStep),
      Reachable ownership s ∧
      findBranchRunByRunId? s runId = some br ∧
      step s nowMs (.pass1AutoEditReported runId .lint .deterministicMechanicalFormat headSha [] none [] [flake]) =
        .ok (.appended s' []) ∧
      findBranchRunByRunId? s' runId = some br' ∧
      br'.phase = .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake .lint fsrc))
        (.resumeSweepStep .lint headSha rem) :=
  ⟨wOwnership, sCleanLint, pass1FlakePair.1, 8, wRun1, brCleanLint, brPass1Flake, wShaA,
    wLintFlake, "upstream-lint-service", [.lint],
    reachable_of_applyTrace cleanTraceToLint .init (option_get_eq_some cleanToLint_ok),
    option_get_eq_some sCleanLint_br_ok,
    step_eq_of_nextStateOf_isSome pass1FlakeStep_ok,
    option_get_eq_some pass1FlakeBr_ok,
    by decide⟩

end

end VandVCore.Proofs
