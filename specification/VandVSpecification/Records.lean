module

public import LeanIntent.Record
public import VandVCore.Events

@[expose] public section

namespace VandVSpecification.Records

open LeanIntent
open VandVCore

abbrev KernelStepFn : Type :=
  KernelState → Nat → InputEvent → Except DomainRejection StepJournalDisposition

abbrev ReplaySnapshotFn : Type :=
  RepoOwnership → Snapshot → List JournalEntry → Except RehydrationError KernelState

def specInit (ownership : RepoOwnership) : KernelState :=
  { ledger :=
      { repo := ownership.repo
        ownership := ownership
        sm1 := []
        changeAuthors := []
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 0
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    seqNo := 0
    lastTimestampMs := 0
    branchRuns := [] }

def specFindBranchRunByRunId? (s : KernelState) (rid : RunId) : Option BranchRunState :=
  s.branchRuns.find? fun br => br.runId == rid

def specFindSM1? (sm1s : List SM1Record) (src : DefectSource) : Option SM1Record :=
  sm1s.find? fun r => r.source == src

def specOccurrenceCoveredBy (container sub : OccurrenceKey) : Bool :=
  sub.changes.all fun c => container.contains c

def specSm1CoversOccurrence (r : SM1Record) (occ : OccurrenceKey) : Bool :=
  r.seenOccurrences.any fun seen => specOccurrenceCoveredBy seen occ

def specIsCleanPipelineCustody (custody : Option WorktreeCustodyState) : Bool :=
  match custody with
  | some (.pipelineOwned _ _ _ .clean) => true
  | _ => false

def specIsNonWaivingStagedProposal (p : PersistedClosureProposal) : Bool :=
  p.instanceAction == .fixedBeforeLanding &&
  p.churnAck.isNone &&
  match p.systemicAction with
  | .requestOwnerAcceptedRisk _ => false
  | .keepStanding | .proposeEliminatedUpstream _ _ | .proposeDeferredWithinBounds _ => true

def specHasReservedSM1Defect (sm1s : List SM1Record) (defects : List ChangeDefect) : Bool :=
  defects.any fun d =>
    match specFindSM1? sm1s d.source with
    | some sm => sm.requiresOwnerResolution
    | none => false

def specHasUnfixedStagedAtHead
    (defects : List ChangeDefect)
    (staged : List PersistedClosureProposal)
    (newHead : CommitSha) : Bool :=
  staged.any fun p =>
    p.instanceAction == .fixedBeforeLanding &&
    match defects.find? (fun d => d.defectId == p.defectId) with
    | some d => d.detectedAtHead == newHead
    | none => false

def specCurrentHeadOfRun (br : BranchRunState) : CommitSha :=
  match br.phase with
  | .sweeping _ _ h => h
  | .firstPrinciplesRCA _ _ h => h
  | .awaitingCI h _ => h
  | .cleanPass h _ => h
  | .passedWithClosure h _ _ => h
  | .aborted _ h => h
  | .awaitingEffect _ (.afterResweepWorktree h _ _ _) => h
  | .awaitingEffect _ (.afterRebase h _) => h
  | .awaitingEffect _ (.afterRepairCommit h _ _) => h
  | .awaitingEffect _ (.afterVerifyUpstreamCommit _ _ _ _ _ h _) => h
  | .awaitingEffect _ (.afterPublishFacts h) => h
  | .awaitingEffect _ (.afterPrePushAttestation plan _ _) => plan.proposedHead
  | .awaitingEffect _ (.afterPush h _ _) => h
  | .awaitingEffect _ (.afterPublishPR h) => h
  | .awaitingEffect _ (.afterCleanup out) => out.headSha
  | .parkedForOwner _ (.clearVerifyNoSurface h _) => h
  | .parkedForOwner _ (.resumeWorktreePrepare h) => h
  | .parkedForOwner _ (.resumeResweepPrepare h _ _ _) => h
  | .parkedForOwner _ (.resumeTwoPartClosure h _) => h
  | .parkedForOwner _ (.resumeSweepStep _ h _) => h
  | .parkedForOwner _ (.resumePublish h) => h
  | .parkedForOwner _ (.resumeCI h _) => h
  | .parkedForOwner _ (.resumeCleanup out) => out.headSha
  | .awaitingEffect _ .afterPolicyLoad | .awaitingEffect _ .afterWorktreePrepare =>
    match br.custody with
    | some (.pipelineOwned _ _ h _) => h
    | some (.pushInProgress _ h _ _) => h
    | some (.userOwned h) => h
    | some (.custodyReturned h _) => h
    | some (.strandedRecoverable _ h _ _) => h
    | none => br.submittedHead

def specOrphanRunKindOfPhase : SM2Phase → Option OrphanRunKind
  | .cleanPass _ _ | .passedWithClosure _ _ _ | .aborted _ _ => none
  | .awaitingEffect _ (.afterCleanup out) =>
    if out.isPublishedPass then none else some .dead
  | .parkedForOwner _ (.resumeCleanup out) =>
    if out.isPublishedPass then none else some .parked
  | .awaitingEffect _ _ | .sweeping _ _ _ | .firstPrinciplesRCA _ _ _ | .awaitingCI _ _ =>
    some .dead
  | .parkedForOwner _ _ =>
    some .parked

def specIsOrphanCleanPersistedCustody
    (custody : Option WorktreeCustodyState)
    (submittedHead : CommitSha) : Bool :=
  match custody with
  | some (.userOwned localHead) => localHead == submittedHead
  | some (.pipelineOwned _ subHead curHead .clean) =>
    subHead == submittedHead && curHead == submittedHead
  | some (.pushInProgress _ proposedHead _ _) =>
    proposedHead == submittedHead
  | _ => false

def specCustodyRequiresOrphanArchiveRef (custody : Option WorktreeCustodyState) : Bool :=
  match custody with
  | some (.pipelineOwned _ _ _ _) | some (.pushInProgress _ _ _ _) => true
  | _ => false

def specTakeSnapshot (s : KernelState) : Snapshot :=
  { schemaVersion := currentSchemaVersion
    repo := s.ledger.repo
    snapshotSeq := s.seqNo
    state := s }

def specPhasePendingRecheck : SM2Phase → List CheckStep
  | .awaitingEffect _ (.afterResweepWorktree _ _ rem _) => rem
  | .awaitingEffect _ (.afterRebase _ rem) => rem
  | .awaitingEffect _ (.afterRepairCommit _ rem _) => rem
  | .awaitingEffect _ (.afterVerifyUpstreamCommit _ _ _ _ _ _ rem) => rem
  | .sweeping _ rem _ => rem
  | .firstPrinciplesRCA _ rem _ => rem
  | .parkedForOwner _ (.clearVerifyNoSurface _ rem) => rem
  | .parkedForOwner _ (.resumeResweepPrepare _ _ rem _) => rem
  | .parkedForOwner _ (.resumeSweepStep _ _ rem) => rem
  | .parkedForOwner _ (.resumeTwoPartClosure _ rem) => rem
  | _ => []

def specIsNonOwnerEvent : InputEvent → Prop
  | .ownerDecided _ _ => False
  | .submitClosureProposals _ props => props.all (fun p => p.certifier.asOwner?.isNone) = true
  | _ => True

def specOwnerDecisionAuthorityRecord : PersistedOwnerDecision → PersistedAuthorityRecord
  | .approveCleanNoSurface rec => rec
  | .approveScopedShippedException rec _ _ => rec
  | .acceptSystemicRisk rec _ _ => rec
  | .reopenAcceptedRisk rec _ _ => rec
  | .certifyOwnerElimination rec _ _ _ _ => rec
  | .directRepair rec _ _ _ => rec
  | .resumeAfterExternalFix rec _ _ _ _ _ => rec
  | .retryParkedStep rec => rec
  | .retryCleanup rec => rec
  | .overrideBlockingCI rec _ => rec
  | .approveProtectedPathModification rec _ => rec
  | .abortRun rec _ => rec

inductive StepReachable (f : KernelStepFn) (ownership : RepoOwnership) : KernelState → Prop where
  | init : StepReachable f ownership (specInit ownership)
  | step {s s' : KernelState} {nowMs : Nat} {ev : InputEvent} {cmds : List EffectCommand} :
      StepReachable f ownership s →
      f s nowMs ev = .ok (.appended s' cmds) →
      StepReachable f ownership s'

inductive StepNonOwnerReachable (f : KernelStepFn) (ownership : RepoOwnership) :
    KernelState → Prop where
  | init : StepNonOwnerReachable f ownership (specInit ownership)
  | step {s s' : KernelState} {nowMs : Nat} {ev : InputEvent} {cmds : List EffectCommand} :
      StepNonOwnerReachable f ownership s →
      specIsNonOwnerEvent ev →
      f s nowMs ev = .ok (.appended s' cmds) →
      StepNonOwnerReachable f ownership s'

def specIsPublishCmdFor (rid : RunId) : EffectCommand → Bool
  | .preparePublishFacts r _ _ _ => r == rid
  | .writePrePushAttestation r _ _ => r == rid
  | .pushWithSafety r _ => r == rid
  | _ => false

def specPhaseRequiresClosed : SM2Phase → Prop
  | .awaitingEffect _ (.afterPublishFacts _)
  | .awaitingEffect _ (.afterPrePushAttestation _ _ _)
  | .awaitingEffect _ (.afterPush _ _ _)
  | .awaitingEffect _ (.afterPublishPR _)
  | .awaitingEffect _ (.afterCleanup (.cleanPass _ _))
  | .awaitingEffect _ (.afterCleanup (.passedWithClosure _ _ _))
  | .awaitingCI _ _
  | .cleanPass _ _
  | .passedWithClosure _ _ _ => True
  | _ => False

def SpecNoUnattendedOwnerAuthority (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (actor : ActorId) (principal : Principal)
      (authors : List ActorId),
    AuthorityProof.mintOwner ownership actor principal .unattendedAutomation authors =
      .error .unattendedOwnerForbidden) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (rid? : Option RunId)
      (dec : OwnerDecision) (cmds : List EffectCommand),
    StepReachable f ownership s ∧
    (specOwnerDecisionAuthorityRecord (eraseOwnerDecision dec)).origin = .explicitInteractive ∧
    f s nowMs (.ownerDecided rid? dec) = .ok (.appended s' cmds))

def SpecAuthorFixerSeparation (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
      (newHead : CommitSha) (fixer : ActorId) (mods : List String) (cmds : List EffectCommand),
    StepReachable f ownership s →
    f s nowMs (.effectCompleted key (.repairCommitLanded newHead .clean fixer mods)) =
      .ok (.appended s' cmds) →
    ∃ br', specFindBranchRunByRunId? s' key.runId = some br' ∧
      br'.changes.all (fun c =>
        c.authorsAndFixers.contains fixer &&
        match s'.ledger.changeAuthors.find? (fun p => p.1 == c.changeId) with
        | some (_, recorded) => recorded.contains fixer
        | none => false) = true) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
      (newHead : CommitSha) (fixer : ActorId) (mods : List String) (cmds : List EffectCommand),
    StepReachable f ownership s ∧
    f s nowMs (.effectCompleted key (.repairCommitLanded newHead .clean fixer mods)) =
      .ok (.appended s' cmds))

def SpecIrreversibleDeferralExpiry (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (r : SM1Record) (priorBounds : NonEmptyList DeferralBound)
      (trig : DeferralExpiryTrigger),
    StepReachable f ownership s →
    s.ledger.sm1.contains r = true →
    r.state = .deferredExpired priorBounds trig →
    f s nowMs ev = .ok (.appended s' cmds) →
    ∀ r' b c o, s'.ledger.sm1.contains r' = true → r'.source = r.source →
      r'.state ≠ .deferredActive b c o) ∧
  (∃ (ownership : RepoOwnership) (s : KernelState) (r : SM1Record)
      (priorBounds : NonEmptyList DeferralBound) (trig : DeferralExpiryTrigger),
    StepReachable f ownership s ∧
    s.ledger.sm1.contains r = true ∧
    r.state = .deferredExpired priorBounds trig)

def SpecFalsifiedEliminationNoDefer (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (r : SM1Record) (priorForms : NonEmptyList EliminationForm)
      (falsifying : OccurrenceKey),
    StepReachable f ownership s →
    s.ledger.sm1.contains r = true →
    r.state = .eliminationFalsified priorForms falsifying →
    f s nowMs ev = .ok (.appended s' cmds) →
    ∀ r' b c o, s'.ledger.sm1.contains r' = true → r'.source = r.source →
      r'.state ≠ .deferredActive b c o) ∧
  (∃ (ownership : RepoOwnership) (s : KernelState) (r : SM1Record)
      (priorForms : NonEmptyList EliminationForm) (falsifying : OccurrenceKey),
    StepReachable f ownership s ∧
    s.ledger.sm1.contains r = true ∧
    r.state = .eliminationFalsified priorForms falsifying)

def SpecSameChangeSiblingDeadlockFreedom (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (report : ReviewStepReport) (cf : ConfirmedDefectFinding)
      (r0 : SM1Record) (bounds : NonEmptyList DeferralBound) (cert : PersistedAuthorityRecord)
      (originOcc : OccurrenceKey) (cmds : List EffectCommand),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s runId = some br →
    s.ledger.sm1.contains r0 = true →
    r0.source = cf.source →
    r0.state = .deferredActive bounds cert originOcc →
    cf.repairIntroduced = false →
    report.findings = [.confirmedDefect cf] →
    f s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds) →
    (cf.attributedChanges = originOcc →
      r0.seenOccurrences.contains originOcc = true →
      s'.ledger.sm1 = s.ledger.sm1) ∧
    (specSm1CoversOccurrence r0 cf.attributedChanges = false →
      br.defects.all (fun d => d.source != cf.source || d.attributedChanges != cf.attributedChanges) = true →
      ∃ r' trig, s'.ledger.sm1.contains r' = true ∧ r'.source = cf.source ∧
        r'.state = .deferredExpired bounds trig)) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (report : ReviewStepReport) (cf : ConfirmedDefectFinding)
      (r0 : SM1Record) (bounds : NonEmptyList DeferralBound) (cert : PersistedAuthorityRecord)
      (originOcc : OccurrenceKey) (cmds : List EffectCommand),
    StepReachable f ownership s ∧
    specFindBranchRunByRunId? s runId = some br ∧
    s.ledger.sm1.contains r0 = true ∧
    r0.source = cf.source ∧
    r0.state = .deferredActive bounds cert originOcc ∧
    cf.repairIntroduced = false ∧
    cf.attributedChanges = originOcc ∧
    r0.seenOccurrences.contains originOcc = true ∧
    report.findings = [.confirmedDefect cf] ∧
    f s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds))

def SpecVerifyNoGoZeroFindingSM1Isolation (f : KernelStepFn) : Prop :=
  (∀ (s s' : KernelState) (nowMs : Nat) (runId : RunId) (cmds : List EffectCommand)
      (report : VerifyStepReport) (claims : List VerifyClaimStatus),
    report.verdict = .noGo claims →
    (report.findings.any GateFinding.isConfirmedDefect) = false →
    f s nowMs (.verifyStepReported runId report) = .ok (.appended s' cmds) →
    s'.ledger.sm1 = s.ledger.sm1 ∧
      ∃ br' rs tgt, specFindBranchRunByRunId? s' runId = some br' ∧
        br'.phase = .parkedForOwner rs tgt) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (report : VerifyStepReport) (claims : List VerifyClaimStatus),
    StepReachable f ownership s ∧
    report.verdict = .noGo claims ∧
    (report.findings.any GateFinding.isConfirmedDefect) = false ∧
    f s nowMs (.verifyStepReported runId report) = .ok (.appended s' []))

def SpecCleanNoSurfaceApprovalClearsVerifyRecheck (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (cmds : List EffectCommand) (br : BranchRunState) (rs : NonEmptyList ParkingReason)
      (headSha : CommitSha) (rem : List CheckStep) (owner : OwnerAuthorityProof),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner rs (.clearVerifyNoSurface headSha rem) →
    f s nowMs (.ownerDecided (some runId) (.approveCleanNoSurface owner)) = .ok (.appended s' cmds) →
    ∃ br', specFindBranchRunByRunId? s' runId = some br' ∧
      (specPhasePendingRecheck br'.phase).contains .verify = false ∧
      (∀ rs' h' r', br'.phase ≠ .parkedForOwner rs' (.resumeSweepStep .verify h' r'))) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (cmds : List EffectCommand) (br : BranchRunState) (rs : NonEmptyList ParkingReason)
      (headSha : CommitSha) (rem : List CheckStep) (owner : OwnerAuthorityProof),
    StepReachable f ownership s ∧
    specFindBranchRunByRunId? s runId = some br ∧
    br.phase = .parkedForOwner rs (.clearVerifyNoSurface headSha rem) ∧
    f s nowMs (.ownerDecided (some runId) (.approveCleanNoSurface owner)) = .ok (.appended s' cmds))

def SpecIdempotentEffectSettlement (f : KernelStepFn) : Prop :=
  (∀ (s : KernelState) (nowMs : Nat) (br : BranchRunState) (key : IdempotencyKey)
      (outcome : EffectOutcome) (observed : ObservedExternalFact),
    specFindBranchRunByRunId? s key.runId = some br →
    br.settledEffects.contains key = true →
    f s nowMs (.effectCompleted key outcome) = .ok (.idempotentNoOp s) ∧
    f s nowMs (.reconcilePendingEffect key observed) = .ok (.idempotentNoOp s)) ∧
  (∃ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState) (key : IdempotencyKey)
      (outcome : EffectOutcome) (observed : ObservedExternalFact),
    StepReachable f ownership s ∧
    specFindBranchRunByRunId? s key.runId = some br ∧
    br.settledEffects.contains key = true ∧
    f s s.lastTimestampMs (.effectCompleted key outcome) = .ok (.idempotentNoOp s) ∧
    f s s.lastTimestampMs (.reconcilePendingEffect key observed) = .ok (.idempotentNoOp s))

def SpecNeutralizationFailClosed (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (br : BranchRunState) (pol : TrustedPolicySnapshot),
    StepReachable f ownership s →
    f s nowMs ev = .ok (.appended s' cmds) →
    s'.branchRuns.contains br = true →
    br.policy = some pol →
    pol.disableProjectSettings = true →
    ∀ spec st fx,
      cmds.contains (.invokeNeutralizedAgent spec) = true →
      spec.runId = br.runId →
      spec.turnKind ≠ .fixerRepair st fx) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (br : BranchRunState) (pol : TrustedPolicySnapshot)
      (spec : AgentInvocationSpec),
    StepReachable f ownership s ∧
    f s nowMs ev = .ok (.appended s' cmds) ∧
    s'.branchRuns.contains br = true ∧
    br.policy = some pol ∧
    pol.disableProjectSettings = true ∧
    cmds.contains (.invokeNeutralizedAgent spec) = true ∧
    spec.runId = br.runId)

def SpecCleanSetImmunity (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState)
      (pol : TrustedPolicySnapshot) (headSha : CommitSha) (nowMs : Nat),
    StepReachable f ownership s →
    s.branchRuns.contains br = true →
    br.policy = some pol →
    br.defects = [] →
    br.stagedClosures = [] →
    br.phase = .sweeping .lint [.lint] headSha →
    s.lastTimestampMs ≤ nowMs →
    ∃ s' cmds br' pend,
      f s nowMs (.cleanStepCompleted br.runId .lint headSha) = .ok (.appended s' cmds) ∧
      specFindBranchRunByRunId? s' br.runId = some br' ∧
      br'.phase = .awaitingEffect pend (.afterPublishFacts headSha)) ∧
  (∃ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState)
      (pol : TrustedPolicySnapshot) (headSha : CommitSha) (nowMs : Nat) (rDebt : SM1Record),
    StepReachable f ownership s ∧
    s.ledger.sm1.contains rDebt = true ∧
    rDebt.state.isReservedOwnerState = true ∧
    s.branchRuns.contains br = true ∧
    br.policy = some pol ∧
    br.defects = [] ∧
    br.stagedClosures = [] ∧
    br.phase = .sweeping .lint [.lint] headSha ∧
    s.lastTimestampMs ≤ nowMs)

def SpecNonOwnerProgressWitness (f : KernelStepFn) : Prop :=
  ∃ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState)
      (headSha : CommitSha) (prRef : Option PullRequestRef),
    StepNonOwnerReachable f ownership s ∧
    s.branchRuns.contains br = true ∧
    br.phase = .cleanPass headSha prRef

def SpecClosedDefectLandingInvariant (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState),
    StepReachable f ownership s →
    s.branchRuns.contains br = true →
    specPhaseRequiresClosed br.phase →
    br.stagedClosures = [] ∧
    (∀ d, br.defects.contains d = true →
      d.isClosed = true ∧
      ∃ r, s.ledger.sm1.contains r = true ∧ r.source = d.source)) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (rid : RunId),
    StepReachable f ownership s →
    f s nowMs ev = .ok (.appended s' cmds) →
    cmds.any (specIsPublishCmdFor rid) = true →
    ∃ br', specFindBranchRunByRunId? s' rid = some br' ∧
      br'.stagedClosures = [] ∧
      (∀ d, br'.defects.contains d = true →
        d.isClosed = true ∧
        ∃ r, s'.ledger.sm1.contains r = true ∧ r.source = d.source ∧
          r.state.isStandingValidForLanding = true ∧ r.isChronicChurnActive = false)) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (rid : RunId) (br' : BranchRunState) (d : ChangeDefect)
      (r : SM1Record),
    StepReachable f ownership s ∧
    f s nowMs ev = .ok (.appended s' cmds) ∧
    cmds.any (specIsPublishCmdFor rid) = true ∧
    specFindBranchRunByRunId? s' rid = some br' ∧
    br'.defects.contains d = true ∧
    d.isClosed = true ∧
    s'.ledger.sm1.contains r = true ∧
    r.source = d.source ∧
    r.state.isStandingValidForLanding = true ∧
    r.isChronicChurnActive = false)

def SpecCustodyAndPrePushAttestationSafety (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
      (cmds : List EffectCommand) (rid : RunId) (w : PushSafetyWitness),
    StepReachable f ownership s →
    f s nowMs ev = .ok (.appended s' cmds) →
    cmds.contains (.pushWithSafety rid w) = true →
    ∃ br' pend base wtId,
      specFindBranchRunByRunId? s' rid = some br' ∧
      br'.phase = .awaitingEffect pend (.afterPush w.plan.proposedHead base w.existingPr) ∧
      pend.command = .pushWithSafety rid w ∧
      br'.custody = some (.pushInProgress wtId w.plan.proposedHead w.plan.archiveRef w.prePushAttested) ∧
      !w.plan.archiveRef.isEmpty ∧
      w.plan.cleanliness = .clean ∧
      (∀ prRef, w.existingPr = some prRef →
        w.prePushAttested = true ∧
        (∃ k, br'.settledEffects.contains k = true ∧
          k.repo = s'.ledger.repo ∧ k.runId = rid ∧ k.tag = .prePushAttest) ∧
        (∃ br, specFindBranchRunByRunId? s rid = some br ∧
          ((∃ prevPend, br.phase = .awaitingEffect prevPend (.afterPrePushAttestation w.plan prRef base) ∧
              prevPend.command = .writePrePushAttestation rid prRef w.plan.proposedHead ∧
              br'.settledEffects.contains prevPend.idempotencyKey = true) ∨
            br.phase = .awaitingEffect pend (.afterPush w.plan.proposedHead base (some prRef)))))) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat)
      (key : IdempotencyKey) (plan : PrePushSafetyPlan) (pr : ForgePRInfo)
      (cmds : List EffectCommand),
    StepReachable f ownership s →
    f s nowMs (.effectCompleted key (.publishFactsReady plan (some pr))) = .ok (.appended s' cmds) →
    ∃ br', specFindBranchRunByRunId? s' key.runId = some br' ∧
      pr.branch = br'.branch.branch ∧
      (cmds ≠ [] →
        ∃ pend base,
          br'.phase = .awaitingEffect pend (.afterPrePushAttestation plan pr.prRef base) ∧
          pend.command = .writePrePushAttestation key.runId pr.prRef plan.proposedHead ∧
          pend.idempotencyKey.tag = .prePushAttest)) ∧
  (∃ (ownership : RepoOwnership) (s s1 s2 : KernelState) (t1 t2 : Nat)
      (k1 k2 : IdempotencyKey) (plan : PrePushSafetyPlan) (pr : ForgePRInfo)
      (cmds1 cmds2 : List EffectCommand) (w : PushSafetyWitness),
    StepReachable f ownership s ∧
    f s t1 (.effectCompleted k1 (.publishFactsReady plan (some pr))) = .ok (.appended s1 cmds1) ∧
    cmds1 ≠ [] ∧
    f s1 t2 (.effectCompleted k2 (.prePushAttestationWritten pr.prRef plan.proposedHead)) =
      .ok (.appended s2 cmds2) ∧
    cmds2.contains (.pushWithSafety k2.runId w) = true ∧
    w.existingPr = some pr.prRef ∧
    w.prePushAttested = true)

def SpecNoPrematureSM1Mutation (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (props : NonEmptyList ClosureProposal) (cmds : List EffectCommand)
      (rem : List CheckStep) (headSha : CommitSha),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s runId = some br →
    ((∃ ids, br.phase = .firstPrinciplesRCA ids rem headSha) ∨
     (∃ rs, br.phase = .parkedForOwner rs (.resumeTwoPartClosure headSha rem))) →
    props.all (fun p => p.certifier.asOwner?.isNone) = true →
    f s nowMs (.submitClosureProposals runId props) = .ok (.appended s' cmds) →
    ∀ r r', s.ledger.sm1.contains r = true → s'.ledger.sm1.contains r' = true →
      r.source = r'.source → r.state = .defectDetected →
      (∀ forms cert sha, r'.state ≠ .eliminatedUpstream forms cert sha) ∧
      (∀ bounds cert occ, r'.state ≠ .deferredActive bounds cert occ)) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (props : NonEmptyList ClosureProposal) (cmds : List EffectCommand)
      (ids : NonEmptyList DefectId) (rem : List CheckStep) (headSha : CommitSha) (r : SM1Record),
    StepReachable f ownership s ∧
    specFindBranchRunByRunId? s runId = some br ∧
    br.phase = .firstPrinciplesRCA ids rem headSha ∧
    props.all (fun p => p.certifier.asOwner?.isNone) = true ∧
    s.ledger.sm1.contains r = true ∧
    r.state = .defectDetected ∧
    f s nowMs (.submitClosureProposals runId props) = .ok (.appended s' cmds))

def SpecMultiChangeBatchRecurrence (f : KernelStepFn) : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (report : ReviewStepReport) (f1 f2 : ConfirmedDefectFinding)
      (src : DefectSource) (c1 c2 : ChangeId) (cmds : List EffectCommand),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s runId = some br →
    c1 ≠ c2 →
    f1.source = src → f2.source = src →
    f1.attributedChanges = OccurrenceKey.normalize (NonEmptyList.singleton c1) →
    f2.attributedChanges = OccurrenceKey.normalize (NonEmptyList.singleton c2) →
    f1.repairIntroduced = false → f2.repairIntroduced = false →
    (∀ r0, specFindSM1? s.ledger.sm1 src = some r0 →
      r0.totalDistinctOccurrences ≥ 2 ∨
        !(specSm1CoversOccurrence r0 f1.attributedChanges && specSm1CoversOccurrence r0 f2.attributedChanges)) →
    br.defects.all (fun d =>
      d.source != src || (d.attributedChanges != f1.attributedChanges && d.attributedChanges != f2.attributedChanges)) = true →
    report.findings = [.confirmedDefect f1, .confirmedDefect f2] →
    f s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds) →
    ∃ br' d1 d2 r,
      specFindBranchRunByRunId? s' runId = some br' ∧
      br'.defects.contains d1 = true ∧ br'.defects.contains d2 = true ∧
      d1.defectId ≠ d2.defectId ∧
      d1.source = src ∧ d2.source = src ∧
      d1.attributedChanges = f1.attributedChanges ∧
      d2.attributedChanges = f2.attributedChanges ∧
      s'.ledger.sm1.contains r = true ∧ r.source = src ∧
      r.totalDistinctOccurrences ≥ 2 ∧
      (∀ r0 bounds cert,
        s.ledger.sm1.contains r0 = true →
        r0.source = src →
        r0.state = .deferredActive bounds cert f1.attributedChanges →
        r0.seenOccurrences.contains f2.attributedChanges = false →
        ∃ trig, r.state = .deferredExpired bounds trig)) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (report : ReviewStepReport) (f1 f2 : ConfirmedDefectFinding)
      (src : DefectSource) (c1 c2 : ChangeId) (cmds : List EffectCommand),
    StepReachable f ownership s ∧
    specFindBranchRunByRunId? s runId = some br ∧
    c1 ≠ c2 ∧
    f1.source = src ∧ f2.source = src ∧
    f1.attributedChanges = OccurrenceKey.normalize (NonEmptyList.singleton c1) ∧
    f2.attributedChanges = OccurrenceKey.normalize (NonEmptyList.singleton c2) ∧
    f1.repairIntroduced = false ∧ f2.repairIntroduced = false ∧
    br.defects.all (fun d =>
      d.source != src || (d.attributedChanges != f1.attributedChanges && d.attributedChanges != f2.attributedChanges)) = true ∧
    report.findings = [.confirmedDefect f1, .confirmedDefect f2] ∧
    f s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds))

def SpecAuthorResweepFailClosed (f : KernelStepFn) : Prop :=
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
      (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
      (rem : List CheckStep) (actors : NonEmptyList ActorId),
    specFindBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    (∃ r ∈ reasons.toList, r.isAuthorResweepable = false) →
    ∃ rej, f s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
      (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
      (rem : List CheckStep) (actors : NonEmptyList ActorId),
    specFindBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    (newHead = parkedHead ∨ newHead = br.submittedHead ∨ newHead ∈ br.resweepSubmittedHeads) →
    ∃ rej, f s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
      (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
      (rem : List CheckStep) (actors : NonEmptyList ActorId),
    specFindBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    specHasReservedSM1Defect s.ledger.sm1 br.defects = true →
    ∃ rej, f s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
      (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
      (rem : List CheckStep) (actors : NonEmptyList ActorId),
    specFindBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    (∃ p ∈ br.stagedClosures, specIsNonWaivingStagedProposal p = false) →
    ∃ rej, f s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
      (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
      (rem : List CheckStep) (actors : NonEmptyList ActorId),
    specFindBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    specHasUnfixedStagedAtHead br.defects br.stagedClosures newHead = true →
    ∃ rej, f s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
      (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
      (rem : List CheckStep) (actors : NonEmptyList ActorId),
    specFindBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    specIsCleanPipelineCustody br.custody = false →
    ∃ rej, f s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (ownership : RepoOwnership) (s : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (newHead : CommitSha) (actors : NonEmptyList ActorId)
      (disp : StepJournalDisposition),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s runId = some br →
    f s nowMs (.authorResweep runId newHead actors) = .ok disp →
    ∃ s' cmds, disp = .appended s' cmds ∧
      (∃ reasons parkedHead rem,
        br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) ∧
        reasons.toList.all ParkingReason.isAuthorResweepable = true ∧
        newHead ≠ parkedHead ∧
        newHead ≠ br.submittedHead ∧
        newHead ∉ br.resweepSubmittedHeads ∧
        specHasReservedSM1Defect s.ledger.sm1 br.defects = false ∧
        br.stagedClosures.all specIsNonWaivingStagedProposal = true ∧
        specHasUnfixedStagedAtHead br.defects br.stagedClosures newHead = false ∧
        specIsCleanPipelineCustody br.custody = true ∧
        s'.ledger.sm1 = s.ledger.sm1 ∧
        s'.ledger.changeAuthors.map (·.1) = s.ledger.changeAuthors.map (·.1) ∧
        ∃ br' pend rem' repairStep,
          specFindBranchRunByRunId? s' runId = some br' ∧
          br'.changes.map (·.changeId) = br.changes.map (·.changeId) ∧
          br'.resweepSubmittedHeads = br.resweepSubmittedHeads ∧
          (∀ a ∈ actors.toList, ∀ c ∈ br'.changes, c.authorsAndFixers.contains a = true) ∧
          br'.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead newHead rem' repairStep) ∧
          cmds = [pend.command] ∧
          pend.command = .prepareResweepWorktree runId s.ledger.repo br.branch parkedHead newHead)) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
      (br : BranchRunState) (pend : PendingEffect) (parkedHead targetHead obsHead : CommitSha)
      (rem : List CheckStep) (repairStep : CheckStep)
      (cl : WorktreeCleanliness) (prepOk : Bool) (mods : List String) (cmds : List EffectCommand),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s key.runId = some br →
    br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep) →
    br.settledEffects.contains key = false →
    f s nowMs (.effectCompleted key (.resweepWorktreePrepared obsHead cl prepOk mods)) = .ok (.appended s' cmds) →
    ((cl ≠ .clean ∨ prepOk = false) →
      s'.ledger.totalFixReworkRounds = s.ledger.totalFixReworkRounds ∧
      cmds = [] ∧
      ∃ br' rs rem', specFindBranchRunByRunId? s' key.runId = some br' ∧
        br'.resweepSubmittedHeads = br.resweepSubmittedHeads ∧
        br'.phase = .parkedForOwner rs (.resumeResweepPrepare parkedHead targetHead rem' repairStep)) ∧
    ((cl = .clean ∧ prepOk = true) →
      obsHead = targetHead ∧
      s'.ledger.sm1 = s.ledger.sm1 ∧
      s'.ledger.changeAuthors = s.ledger.changeAuthors ∧
      s'.ledger.totalFixReworkRounds = s.ledger.totalFixReworkRounds + 1 ∧
      ∃ br', specFindBranchRunByRunId? s' key.runId = some br' ∧
        br'.changes = br.changes ∧
        (br'.submittedHead :: br'.resweepSubmittedHeads).contains targetHead = true ∧
        specPhasePendingRecheck br'.phase = CheckStep.allCore)) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
      (br : BranchRunState) (rs : NonEmptyList ParkingReason)
      (parkedHead targetHead : CommitSha) (rem : List CheckStep) (repairStep : CheckStep)
      (owner : OwnerAuthorityProof) (reason : String) (cmds : List EffectCommand),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner rs (.resumeResweepPrepare parkedHead targetHead rem repairStep) →
    f s nowMs (.ownerDecided (some runId) (.abortRun owner reason)) = .ok (.appended s' cmds) →
    cmds = [] ∧
      (∀ rid wtId, cmds.contains (.cleanupWorktree rid wtId) = false) ∧
      ∃ br', specFindBranchRunByRunId? s' runId = some br' ∧
        br'.phase = .aborted reason parkedHead ∧
        br'.custody = br.custody) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
      (br : BranchRunState) (pend : PendingEffect) (parkedHead targetHead : CommitSha)
      (rem : List CheckStep) (repairStep : CheckStep) (detail : String) (cmds : List EffectCommand),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s key.runId = some br →
    br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep) →
    br.settledEffects.contains key = false →
    f s nowMs (.effectCompleted key (.effectFailed detail)) = .ok (.appended s' cmds) →
    cmds = [] ∧
      ∃ br' rs rem', specFindBranchRunByRunId? s' key.runId = some br' ∧
        br'.resweepSubmittedHeads = br.resweepSubmittedHeads ∧
        br'.phase = .parkedForOwner rs (.resumeResweepPrepare parkedHead targetHead rem' repairStep) ∧
        specIsCleanPipelineCustody br'.custody = false) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
      (br : BranchRunState) (pend : PendingEffect) (parkedHead targetHead obsHead : CommitSha)
      (rem : List CheckStep) (repairStep : CheckStep)
      (cl : WorktreeCleanliness) (mods : List String) (cmds : List EffectCommand),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s key.runId = some br →
    br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep) →
    br.settledEffects.contains key = false →
    f s nowMs (.reconcilePendingEffect key (.resweepWorktreeObserved obsHead cl mods)) = .ok (.appended s' cmds) →
    ∃ br', specFindBranchRunByRunId? s' key.runId = some br' ∧
      ∀ wtId sub cur cl', br'.custody = some (.pipelineOwned wtId sub cur cl') →
        cur = obsHead ∧ cl' = cl) ∧
  (∃ (ownership : RepoOwnership) (s s1 s2 : KernelState) (t1 t2 : Nat) (runId : RunId)
      (br br1 : BranchRunState) (parkedHead newHead : CommitSha) (rem rem' : List CheckStep)
      (repairStep : CheckStep) (actors : NonEmptyList ActorId) (pend : PendingEffect)
      (cmds1 cmds2 : List EffectCommand),
    StepNonOwnerReachable f ownership s ∧
    specFindBranchRunByRunId? s runId = some br ∧
    br.phase = .parkedForOwner (NonEmptyList.singleton (.autoFixBudgetExhausted .review))
      (.resumeTwoPartClosure parkedHead rem) ∧
    newHead ≠ parkedHead ∧
    f s t1 (.authorResweep runId newHead actors) = .ok (.appended s1 cmds1) ∧
    specFindBranchRunByRunId? s1 runId = some br1 ∧
    br1.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead newHead rem' repairStep) ∧
    f s1 t2 (.effectCompleted pend.idempotencyKey (.resweepWorktreePrepared newHead .clean true [])) = .ok (.appended s2 cmds2) ∧
    s2.ledger.totalFixReworkRounds = s.ledger.totalFixReworkRounds + 1)

def SpecOrphanReapFailClosed (f : KernelStepFn) : Prop :=
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest),
    req.lockState = .held →
    ∃ rej, f s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    specFindBranchRunByRunId? s req.runId = some br →
    specOrphanRunKindOfPhase br.phase = none →
    ∃ rej, f s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    specFindBranchRunByRunId? s req.runId = some br →
    (specCurrentHeadOfRun br ≠ br.submittedHead ∨
      specIsOrphanCleanPersistedCustody br.custody br.submittedHead = false) →
    ∃ rej, f s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    specFindBranchRunByRunId? s req.runId = some br →
    ((∃ h cl, req.worktreeState = .presentUnclean h cl) ∨
      (∃ det, req.worktreeState = .unreadable det) ∨
      (∃ h a, req.worktreeState = .presentClean h a ∧ (h ≠ br.submittedHead ∨ isValidArchiveRef a = false)) ∨
      (∃ a, req.worktreeState = .absent (some a) ∧ isValidArchiveRef a = false) ∨
      (req.worktreeState = .absent none ∧ specCustodyRequiresOrphanArchiveRef br.custody = true)) →
    ∃ rej, f s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    specFindBranchRunByRunId? s req.runId = some br →
    specOrphanRunKindOfPhase br.phase = some .parked →
    req.branchState ≠ .verifiedAbsentLocallyAndRemote →
    ∃ rej, f s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    specFindBranchRunByRunId? s req.runId = some br →
    specOrphanRunKindOfPhase br.phase = some .dead →
    req.branchState ≠ .verifiedAbsentLocallyAndRemote →
    (nowMs < br.lastActivityAtMs ∨ nowMs - br.lastActivityAtMs < req.retentionMs) →
    ∃ rej, f s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (ownership : RepoOwnership) (s : KernelState) (nowMs : Nat)
      (req : OrphanReapRequest) (br : BranchRunState) (disp : StepJournalDisposition),
    StepReachable f ownership s →
    specFindBranchRunByRunId? s req.runId = some br →
    f s nowMs (.reapOrphanRun req) = .ok disp →
    ∃ s' kind archRef?,
      disp = .appended s' [] ∧
      req.lockState = .unlockedOrMissing ∧
      specOrphanRunKindOfPhase br.phase = some kind ∧
      specCurrentHeadOfRun br = br.submittedHead ∧
      specIsOrphanCleanPersistedCustody br.custody br.submittedHead = true ∧
      (req.branchState = .verifiedAbsentLocallyAndRemote ∨
        (kind = .dead ∧ nowMs ≥ br.lastActivityAtMs ∧ nowMs - br.lastActivityAtMs ≥ req.retentionMs)) ∧
      (∀ h a, req.worktreeState = .presentClean h a →
        h = br.submittedHead ∧ isValidArchiveRef a = true ∧ archRef? = some a) ∧
      (specCustodyRequiresOrphanArchiveRef br.custody = true →
        ∃ a, archRef? = some a ∧ isValidArchiveRef a = true) ∧
      (∀ a, archRef? = some a → isValidArchiveRef a = true) ∧
      s'.ledger = s.ledger ∧
      ∃ br', specFindBranchRunByRunId? s' req.runId = some br' ∧
        br'.phase = .aborted (trimStr req.reason) br.submittedHead ∧
        br'.stagedClosures = [] ∧
        br'.defects = br.defects ∧
        br'.custody = some (.custodyReturned br.submittedHead archRef?)) ∧
  (∃ (ownership1 ownership2 : RepoOwnership)
      (s1 s1' s2 s2' : KernelState) (t1 t2 : Nat)
      (req1 req2 : OrphanReapRequest) (br1 br1' br2 br2' : BranchRunState) (arch1 : String),
    ownership1.humanOnlyGovernance = true ∧
    StepNonOwnerReachable f ownership1 s1 ∧
    specFindBranchRunByRunId? s1 req1.runId = some br1 ∧
    specOrphanRunKindOfPhase br1.phase = some .parked ∧
    req1.branchState = .verifiedAbsentLocallyAndRemote ∧
    req1.worktreeState = .presentClean br1.submittedHead arch1 ∧
    isValidArchiveRef arch1 = true ∧
    f s1 t1 (.reapOrphanRun req1) = .ok (.appended s1' []) ∧
    s1'.ledger = s1.ledger ∧
    specFindBranchRunByRunId? s1' req1.runId = some br1' ∧
    br1'.phase = .aborted (trimStr req1.reason) br1.submittedHead ∧
    br1'.custody = some (.custodyReturned br1.submittedHead (some arch1)) ∧
    StepNonOwnerReachable f ownership2 s2 ∧
    specFindBranchRunByRunId? s2 req2.runId = some br2 ∧
    specOrphanRunKindOfPhase br2.phase = some .dead ∧
    req2.branchState = .unverifiable ∧
    t2 ≥ br2.lastActivityAtMs ∧
    t2 - br2.lastActivityAtMs ≥ req2.retentionMs ∧
    f s2 t2 (.reapOrphanRun req2) = .ok (.appended s2' []) ∧
    s2'.ledger = s2.ledger ∧
    specFindBranchRunByRunId? s2' req2.runId = some br2' ∧
    br2'.phase = .aborted (trimStr req2.reason) br2.submittedHead)

def kernelStepRecord : IntentRecord KernelStepFn where
  shape := .function KernelState (fun _ => Nat → InputEvent → Except DomainRejection StepJournalDisposition)
  dom := []
  props :=
    [ ⟨"o2_no_unattended_owner_authority", SpecNoUnattendedOwnerAuthority⟩
    , ⟨"o3_author_fixer_separation", SpecAuthorFixerSeparation⟩
    , ⟨"o4_irreversible_deferral_expiry", SpecIrreversibleDeferralExpiry⟩
    , ⟨"o5_falsified_elimination_no_defer", SpecFalsifiedEliminationNoDefer⟩
    , ⟨"o6_same_change_sibling_deadlock_freedom", SpecSameChangeSiblingDeadlockFreedom⟩
    , ⟨"o7_verify_nogo_zero_finding_sm1_isolation", SpecVerifyNoGoZeroFindingSM1Isolation⟩
    , ⟨"o8_clean_nosurface_approval_clears_verify_recheck", SpecCleanNoSurfaceApprovalClearsVerifyRecheck⟩
    , ⟨"o9_idempotent_effect_settlement", SpecIdempotentEffectSettlement⟩
    , ⟨"o10_neutralization_fail_closed", SpecNeutralizationFailClosed⟩
    , ⟨"o11_clean_set_immunity", SpecCleanSetImmunity⟩
    , ⟨"o12_non_owner_progress_witness", SpecNonOwnerProgressWitness⟩
    , ⟨"o13_closed_defect_landing_invariant", SpecClosedDefectLandingInvariant⟩
    , ⟨"o14_custody_and_prepush_attestation_safety", SpecCustodyAndPrePushAttestationSafety⟩
    , ⟨"o15_no_premature_sm1_mutation", SpecNoPrematureSM1Mutation⟩
    , ⟨"o16_multi_change_batch_recurrence", SpecMultiChangeBatchRecurrence⟩
    , ⟨"o17_author_resweep_fail_closed", SpecAuthorResweepFailClosed⟩
    , ⟨"o18_orphan_reap_fail_closed", SpecOrphanReapFailClosed⟩ ]
  vocab :=
    [ ⟨"IsInitState", RepoOwnership × KernelState, fun p => p.2 = specInit p.1⟩
    , ⟨"PhaseRequiresClosed", SM2Phase, specPhaseRequiresClosed⟩
    , ⟨"IsNonOwnerEvent", InputEvent, specIsNonOwnerEvent⟩ ]

def SpecInitSnapshotRoundtrip (f : ReplaySnapshotFn) : Prop :=
  ∀ ownership, f ownership (specTakeSnapshot (specInit ownership)) [] = .ok (specInit ownership)

def SpecRejectsCorruptSnapshotHeader (f : ReplaySnapshotFn) : Prop :=
  ∀ ownership snap tail,
    (snap.schemaVersion ≠ currentSchemaVersion ∨
      snap.repo ≠ ownership.repo ∨
      snap.state.ledger.repo ≠ ownership.repo ∨
      snap.state.ledger.ownership ≠ ownership ∨
      snap.state.seqNo ≠ snap.snapshotSeq) →
    ∃ err, f ownership snap tail = .error err

def SpecRejectsCorruptTailHead (f : ReplaySnapshotFn) : Prop :=
  ∀ ownership entry rest,
    (entry.repo ≠ ownership.repo ∨ entry.seqNo ≠ 1) →
    ∃ err, f ownership (specTakeSnapshot (specInit ownership)) (entry :: rest) = .error err

def SpecTailReplayAdvancesSeq (f : ReplaySnapshotFn) : Prop :=
  ∀ ownership tail s',
    f ownership (specTakeSnapshot (specInit ownership)) tail = .ok s' →
    s'.seqNo = tail.length ∧ s'.ledger.repo = ownership.repo

def SpecMultiStepReplayWitness (f : ReplaySnapshotFn) : Prop :=
  ∃ ownership prefixLog tailLog mid fin,
    prefixLog ≠ [] ∧ tailLog ≠ [] ∧
    f ownership (specTakeSnapshot (specInit ownership)) prefixLog = .ok mid ∧
    f ownership (specTakeSnapshot mid) tailLog = .ok fin ∧
    f ownership (specTakeSnapshot (specInit ownership)) (prefixLog ++ tailLog) = .ok fin

def replaySnapshotRecord : IntentRecord ReplaySnapshotFn where
  shape := .function RepoOwnership (fun _ => Snapshot → List JournalEntry → Except RehydrationError KernelState)
  dom := []
  props :=
    [ ⟨"o1_init_snapshot_roundtrip", SpecInitSnapshotRoundtrip⟩
    , ⟨"o1_rejects_corrupt_snapshot_header", SpecRejectsCorruptSnapshotHeader⟩
    , ⟨"o1_rejects_corrupt_tail_head", SpecRejectsCorruptTailHead⟩
    , ⟨"o1_tail_replay_advances_seq", SpecTailReplayAdvancesSeq⟩
    , ⟨"o1_multi_step_replay_witness", SpecMultiStepReplayWitness⟩ ]
  vocab :=
    [ ⟨"ValidInitSnapshot", RepoOwnership × Snapshot, fun p => p.2 = specTakeSnapshot (specInit p.1)⟩
    , ⟨"CorruptSnapshotSchema", Snapshot, fun snap => snap.schemaVersion ≠ currentSchemaVersion⟩ ]

end VandVSpecification.Records
