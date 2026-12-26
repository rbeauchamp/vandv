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

def specTakeSnapshot (s : KernelState) : Snapshot :=
  { schemaVersion := currentSchemaVersion
    repo := s.ledger.repo
    snapshotSeq := s.seqNo
    state := s }

def specPhasePendingRecheck : SM2Phase → List CheckStep
  | .awaitingEffect _ (.afterRebase _ rem) => rem
  | .awaitingEffect _ (.afterRepairCommit _ rem _) => rem
  | .awaitingEffect _ (.afterVerifyUpstreamCommit _ _ _ _ _ _ rem) => rem
  | .sweeping _ rem _ => rem
  | .firstPrinciplesRCA _ rem _ => rem
  | .parkedForOwner _ (.clearVerifyNoSurface _ rem) => rem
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
    , ⟨"o16_multi_change_batch_recurrence", SpecMultiChangeBatchRecurrence⟩ ]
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
