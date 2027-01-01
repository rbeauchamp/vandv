module

public import VandVCore.Step.Kernel

namespace VandVCore.Obligations

@[expose] public section

inductive Reachable (ownership : RepoOwnership) : KernelState → Prop where
  | init : Reachable ownership (init ownership)
  | step {s s' : KernelState} {nowMs : Nat} {ev : InputEvent} {cmds : List EffectCommand} :
      Reachable ownership s →
      step s nowMs ev = .ok (.appended s' cmds) →
      Reachable ownership s'

def isNonOwnerEvent : InputEvent → Prop
  | .ownerDecided _ _ => False
  | .submitClosureProposals _ props => props.all (fun p => p.certifier.asOwner?.isNone) = true
  | _ => True

inductive NonOwnerReachable (ownership : RepoOwnership) : KernelState → Prop where
  | init : NonOwnerReachable ownership (init ownership)
  | step {s s' : KernelState} {nowMs : Nat} {ev : InputEvent} {cmds : List EffectCommand} :
      NonOwnerReachable ownership s →
      isNonOwnerEvent ev →
      step s nowMs ev = .ok (.appended s' cmds) →
      NonOwnerReachable ownership s'

def phasePendingRecheck : SM2Phase → List CheckStep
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

def ownerDecisionAuthorityRecord : PersistedOwnerDecision → PersistedAuthorityRecord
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

def ReplaySnapshotEquivalence : Prop :=
  (∀ (ownership : RepoOwnership) (prefixLog tailLog : List JournalEntry) (midState : KernelState),
    replayFull ownership prefixLog = .ok midState →
    replaySnapshot ownership (takeSnapshot midState) tailLog = replayFull ownership (prefixLog ++ tailLog)) ∧
  (∀ (s s' : KernelState) (entry : JournalEntry),
    applyJournalEntry s entry = .ok s' → s'.seqNo = s.seqNo + 1) ∧
  (∃ (ownership : RepoOwnership) (prefixLog tailLog : List JournalEntry) (midState finalState : KernelState),
    prefixLog ≠ [] ∧ tailLog ≠ [] ∧
    replayFull ownership prefixLog = .ok midState ∧
    replaySnapshot ownership (takeSnapshot midState) tailLog = .ok finalState ∧
    replayFull ownership (prefixLog ++ tailLog) = .ok finalState)

def NoUnattendedOwnerAuthority : Prop :=
  (∀ (ownership : RepoOwnership) (actor : ActorId) (principal : Principal)
    (authors : List ActorId),
    AuthorityProof.mintOwner ownership actor principal .unattendedAutomation authors =
      .error .unattendedOwnerForbidden) ∧
  (∀ (s : KernelState) (nowMs : Nat) (rid? : Option RunId)
    (dec : PersistedOwnerDecision),
    (ownerDecisionAuthorityRecord dec).origin = .unattendedAutomation →
    ∃ rej, stepPersisted s nowMs (.ownerDecided rid? dec) = .error rej) ∧
  (∃ (ownership : RepoOwnership) (actor : ActorId) (proof : OwnerAuthorityProof),
    AuthorityProof.mintOwner ownership actor .humanOwner .explicitInteractive [] = .ok proof) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (rid? : Option RunId)
    (dec : OwnerDecision) (cmds : List EffectCommand),
    Reachable ownership s ∧
    (ownerDecisionAuthorityRecord (eraseOwnerDecision dec)).origin = .explicitInteractive ∧
    step s nowMs (.ownerDecided rid? dec) = .ok (.appended s' cmds))

def AuthorFixerSeparation : Prop :=
  (∀ (ownership : RepoOwnership) (actor : ActorId) (authors : List ActorId),
    authors.contains actor = true →
    ∃ err, AuthorityProof.mintOwner ownership actor .authorizedOwnerCoordinator .explicitInteractive authors = .error err) ∧
  (∀ (repo : RepoId) (actor : ActorId) (origin : ResponseOrigin) (authors : List ActorId),
    authors.contains actor = true →
    ∃ err, AuthorityProof.mintIndependentChecker repo actor .independentChecker origin authors = .error err) ∧
  (∀ (proof : OwnerAuthorityProof) (authors : List ActorId),
    authors.contains proof.actor = true →
    ∃ err, proof.validateForEliminationCertification proof.repo authors = .error err) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
    (newHead : CommitSha) (fixer : ActorId) (mods : List String) (cmds : List EffectCommand),
    Reachable ownership s →
    step s nowMs (.effectCompleted key (.repairCommitLanded newHead .clean fixer mods)) = .ok (.appended s' cmds) →
    ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
      br'.changes.all (fun c =>
        c.authorsAndFixers.contains fixer &&
        match s'.ledger.changeAuthors.find? (fun p => p.1 == c.changeId) with
        | some (_, recorded) => recorded.contains fixer
        | none => false) = true) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
    (newHead : CommitSha) (fixer : ActorId) (mods : List String) (cmds : List EffectCommand),
    Reachable ownership s ∧
    step s nowMs (.effectCompleted key (.repairCommitLanded newHead .clean fixer mods)) = .ok (.appended s' cmds))

def IrreversibleDeferralExpiry : Prop :=
  (∀ (r : SM1Record) (priorBounds : NonEmptyList DeferralBound) (trig : DeferralExpiryTrigger)
    (occ : OccurrenceKey) (repair : Bool) (bounds : NonEmptyList DeferralBound)
    (cert : PersistedAuthorityRecord),
    r.state = .deferredExpired priorBounds trig →
    sm1ApplyDeferredWithinBounds r occ repair bounds cert =
      .error (.irreversibleDeferralExpiry r.source.render)) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
    (cmds : List EffectCommand) (r : SM1Record) (priorBounds : NonEmptyList DeferralBound)
    (trig : DeferralExpiryTrigger),
    Reachable ownership s →
    s.ledger.sm1.contains r = true →
    r.state = .deferredExpired priorBounds trig →
    step s nowMs ev = .ok (.appended s' cmds) →
    ∀ r' b c o, s'.ledger.sm1.contains r' = true → r'.source = r.source →
      r'.state ≠ .deferredActive b c o) ∧
  (∃ (ownership : RepoOwnership) (s : KernelState) (r : SM1Record)
    (priorBounds : NonEmptyList DeferralBound) (trig : DeferralExpiryTrigger),
    Reachable ownership s ∧
    s.ledger.sm1.contains r = true ∧
    r.state = .deferredExpired priorBounds trig)

def FalsifiedEliminationNoDefer : Prop :=
  (∀ (r : SM1Record) (priorForms : NonEmptyList EliminationForm) (falsifying : OccurrenceKey)
    (occ : OccurrenceKey) (repair : Bool) (bounds : NonEmptyList DeferralBound)
    (cert : PersistedAuthorityRecord),
    r.state = .eliminationFalsified priorForms falsifying →
    sm1ApplyDeferredWithinBounds r occ repair bounds cert =
      .error (.falsifiedEliminationCannotDefer r.source.render)) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
    (cmds : List EffectCommand) (r : SM1Record) (priorForms : NonEmptyList EliminationForm)
    (falsifying : OccurrenceKey),
    Reachable ownership s →
    s.ledger.sm1.contains r = true →
    r.state = .eliminationFalsified priorForms falsifying →
    step s nowMs ev = .ok (.appended s' cmds) →
    ∀ r' b c o, s'.ledger.sm1.contains r' = true → r'.source = r.source →
      r'.state ≠ .deferredActive b c o) ∧
  (∃ (ownership : RepoOwnership) (s : KernelState) (r : SM1Record)
    (priorForms : NonEmptyList EliminationForm) (falsifying : OccurrenceKey),
    Reachable ownership s ∧
    s.ledger.sm1.contains r = true ∧
    r.state = .eliminationFalsified priorForms falsifying)

def SameChangeSiblingDeadlockFreedom : Prop :=
  (∀ (sm1s : List SM1Record) (r : SM1Record) (bounds : NonEmptyList DeferralBound)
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
      .ok (r, .deferredWithinBounds r.source bounds cert)) ∧
  (∀ (sm1s : List SM1Record) (r : SM1Record) (bounds : NonEmptyList DeferralBound)
    (cert : PersistedAuthorityRecord) (originOcc otherOcc : OccurrenceKey)
    (hThresh : r.churnThreshold >= 2),
    sm1s = [r] →
    r.state = .deferredActive bounds cert originOcc →
    sm1CoversOccurrence r otherOcc = false →
    ∃ r' trig,
      sm1ObserveOccurrence sm1s r.source otherOcc false r.churnThreshold hThresh = [r'] ∧
      r'.state = .deferredExpired bounds trig) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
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
        r'.state = .deferredExpired bounds trig)) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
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
    step s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds))

def VerifyNoGoZeroFindingSM1Isolation : Prop :=
  (∀ (s s' : KernelState) (nowMs : Nat) (runId : RunId) (cmds : List EffectCommand)
    (report : VerifyStepReport) (claims : List VerifyClaimStatus),
    report.verdict = .noGo claims →
    (report.findings.any GateFinding.isConfirmedDefect) = false →
    step s nowMs (.verifyStepReported runId report) = .ok (.appended s' cmds) →
    s'.ledger.sm1 = s.ledger.sm1 ∧
      ∃ br' rs tgt, findBranchRunByRunId? s' runId = some br' ∧ br'.phase = .parkedForOwner rs tgt) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
    (report : VerifyStepReport) (claims : List VerifyClaimStatus),
    Reachable ownership s ∧
    report.verdict = .noGo claims ∧
    (report.findings.any GateFinding.isConfirmedDefect) = false ∧
    step s nowMs (.verifyStepReported runId report) = .ok (.appended s' []))

def CleanNoSurfaceApprovalClearsVerifyRecheck : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
    (cmds : List EffectCommand) (br : BranchRunState) (rs : NonEmptyList ParkingReason)
    (headSha : CommitSha) (rem : List CheckStep) (owner : OwnerAuthorityProof),
    Reachable ownership s →
    findBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner rs (.clearVerifyNoSurface headSha rem) →
    step s nowMs (.ownerDecided (some runId) (.approveCleanNoSurface owner)) = .ok (.appended s' cmds) →
    ∃ br', findBranchRunByRunId? s' runId = some br' ∧
      (phasePendingRecheck br'.phase).contains .verify = false ∧
      (∀ rs' h' r', br'.phase ≠ .parkedForOwner rs' (.resumeSweepStep .verify h' r'))) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
    (cmds : List EffectCommand) (br : BranchRunState) (rs : NonEmptyList ParkingReason)
    (headSha : CommitSha) (rem : List CheckStep) (owner : OwnerAuthorityProof),
    Reachable ownership s ∧
    findBranchRunByRunId? s runId = some br ∧
    br.phase = .parkedForOwner rs (.clearVerifyNoSurface headSha rem) ∧
    step s nowMs (.ownerDecided (some runId) (.approveCleanNoSurface owner)) = .ok (.appended s' cmds))

def IdempotentEffectSettlement : Prop :=
  (∀ (s : KernelState) (nowMs : Nat) (br : BranchRunState) (key : IdempotencyKey)
    (outcome : EffectOutcome) (observed : ObservedExternalFact),
    findBranchRunByRunId? s key.runId = some br →
    br.settledEffects.contains key = true →
    step s nowMs (.effectCompleted key outcome) = .ok (.idempotentNoOp s) ∧
    step s nowMs (.reconcilePendingEffect key observed) = .ok (.idempotentNoOp s)) ∧
  (∃ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState) (key : IdempotencyKey)
    (outcome : EffectOutcome) (observed : ObservedExternalFact),
    Reachable ownership s ∧
    findBranchRunByRunId? s key.runId = some br ∧
    br.settledEffects.contains key = true ∧
    step s s.lastTimestampMs (.effectCompleted key outcome) = .ok (.idempotentNoOp s) ∧
    step s s.lastTimestampMs (.reconcilePendingEffect key observed) = .ok (.idempotentNoOp s))

def NeutralizationFailClosed : Prop :=
  (∀ (probe : RawAgentNeutralizationProbe),
    probe.disableProjectSettings = true →
    ((∃ st fx, probe.turnKind = .fixerRepair st fx) ∨
      probe.cwdInsideTargetRepo = true ∨ probe.ancestorHasWorkspaceMarker = true ∨
      probe.usesCheckoutOverlay = true ∨ probe.isResumedSession = true ∨
      probe.hasNonAllowlistedFlag = true) →
    ∃ err, decideAgentNeutralization probe = .error err) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
    (cmds : List EffectCommand) (br : BranchRunState) (pol : TrustedPolicySnapshot),
    Reachable ownership s →
    step s nowMs ev = .ok (.appended s' cmds) →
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
    Reachable ownership s ∧
    step s nowMs ev = .ok (.appended s' cmds) ∧
    s'.branchRuns.contains br = true ∧
    br.policy = some pol ∧
    pol.disableProjectSettings = true ∧
    cmds.contains (.invokeNeutralizedAgent spec) = true ∧
    spec.runId = br.runId)

def CleanSetImmunity : Prop :=
  (∀ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState) (pol : TrustedPolicySnapshot)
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
      br'.phase = .awaitingEffect pend (.afterPublishFacts headSha)) ∧
  (∃ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState) (pol : TrustedPolicySnapshot)
    (headSha : CommitSha) (nowMs : Nat) (rDebt : SM1Record),
    Reachable ownership s ∧
    s.ledger.sm1.contains rDebt = true ∧
    rDebt.state.isReservedOwnerState = true ∧
    s.branchRuns.contains br = true ∧
    br.policy = some pol ∧
    br.defects = [] ∧
    br.stagedClosures = [] ∧
    br.phase = .sweeping .lint [.lint] headSha ∧
    s.lastTimestampMs <= nowMs)

def NonOwnerProgressWitness : Prop :=
  ∃ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState)
    (headSha : CommitSha) (prRef : Option PullRequestRef),
    NonOwnerReachable ownership s ∧
    s.branchRuns.contains br = true ∧
    br.phase = .cleanPass headSha prRef

def ClosedDefectLandingInvariant : Prop :=
  (∀ (ownership : RepoOwnership) (s : KernelState) (br : BranchRunState),
    Reachable ownership s →
    s.branchRuns.contains br = true →
    (match br.phase with
     | .awaitingEffect _ (.afterPublishFacts _)
     | .awaitingEffect _ (.afterPrePushAttestation _ _ _)
     | .awaitingEffect _ (.afterPush _ _ _)
     | .awaitingEffect _ (.afterPublishPR _)
     | .awaitingEffect _ (.afterCleanup (.cleanPass _ _))
     | .awaitingEffect _ (.afterCleanup (.passedWithClosure _ _ _))
     | .awaitingCI _ _
     | .cleanPass _ _
     | .passedWithClosure _ _ _ => True
     | _ => False) →
    br.stagedClosures = [] ∧
    (∀ d, br.defects.contains d = true →
      d.isClosed = true ∧
      ∃ r, s.ledger.sm1.contains r = true ∧ r.source = d.source)) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
    (cmds : List EffectCommand) (rid : RunId),
    Reachable ownership s →
    step s nowMs ev = .ok (.appended s' cmds) →
    cmds.any (fun
      | .preparePublishFacts r _ _ _ => r == rid
      | .writePrePushAttestation r _ _ => r == rid
      | .pushWithSafety r _ => r == rid
      | _ => false) = true →
    ∃ br', findBranchRunByRunId? s' rid = some br' ∧
      br'.stagedClosures = [] ∧
      (∀ d, br'.defects.contains d = true →
        d.isClosed = true ∧
        ∃ r, s'.ledger.sm1.contains r = true ∧ r.source = d.source ∧
          r.state.isStandingValidForLanding = true ∧ r.isChronicChurnActive = false)) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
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
    r.isChronicChurnActive = false)

def CustodyAndPrePushAttestationSafety : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (ev : InputEvent)
    (cmds : List EffectCommand) (rid : RunId) (w : PushSafetyWitness),
    Reachable ownership s →
    step s nowMs ev = .ok (.appended s' cmds) →
    cmds.contains (.pushWithSafety rid w) = true →
    ∃ br' pend base wtId,
      findBranchRunByRunId? s' rid = some br' ∧
      br'.phase = .awaitingEffect pend (.afterPush w.plan.proposedHead base w.existingPr) ∧
      pend.command = .pushWithSafety rid w ∧
      br'.custody = some (.pushInProgress wtId w.plan.proposedHead w.plan.archiveRef w.prePushAttested) ∧
      !w.plan.archiveRef.isEmpty ∧
      w.plan.cleanliness = .clean ∧
      (∀ prRef, w.existingPr = some prRef →
        w.prePushAttested = true ∧
        (∃ k, br'.settledEffects.contains k = true ∧
          k.repo = s'.ledger.repo ∧ k.runId = rid ∧ k.tag = .prePushAttest) ∧
        (∃ br, findBranchRunByRunId? s rid = some br ∧
          ((∃ prevPend, br.phase = .awaitingEffect prevPend (.afterPrePushAttestation w.plan prRef base) ∧
              prevPend.command = .writePrePushAttestation rid prRef w.plan.proposedHead ∧
              br'.settledEffects.contains prevPend.idempotencyKey = true) ∨
            br.phase = .awaitingEffect pend (.afterPush w.plan.proposedHead base (some prRef)))))) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat)
    (key : IdempotencyKey) (plan : PrePushSafetyPlan) (pr : ForgePRInfo)
    (cmds : List EffectCommand),
    Reachable ownership s →
    step s nowMs (.effectCompleted key (.publishFactsReady plan (some pr))) = .ok (.appended s' cmds) →
    ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
      pr.branch = br'.branch.branch ∧
      (cmds ≠ [] →
        ∃ pend base,
          br'.phase = .awaitingEffect pend (.afterPrePushAttestation plan pr.prRef base) ∧
          pend.command = .writePrePushAttestation key.runId pr.prRef plan.proposedHead ∧
          pend.idempotencyKey.tag = .prePushAttest)) ∧
  (∃ (ownership : RepoOwnership) (s s1 s2 : KernelState) (t1 t2 : Nat)
    (k1 k2 : IdempotencyKey) (plan : PrePushSafetyPlan) (pr : ForgePRInfo)
    (cmds1 cmds2 : List EffectCommand) (w : PushSafetyWitness),
    Reachable ownership s ∧
    step s t1 (.effectCompleted k1 (.publishFactsReady plan (some pr))) = .ok (.appended s1 cmds1) ∧
    cmds1 ≠ [] ∧
    step s1 t2 (.effectCompleted k2 (.prePushAttestationWritten pr.prRef plan.proposedHead)) = .ok (.appended s2 cmds2) ∧
    cmds2.contains (.pushWithSafety k2.runId w) = true ∧
    w.existingPr = some pr.prRef ∧
    w.prePushAttested = true)

def NoPrematureSM1Mutation : Prop :=
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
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
      (∀ b c o, r'.state ≠ .deferredActive b c o)) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
    (br : BranchRunState) (props : NonEmptyList ClosureProposal) (cmds : List EffectCommand)
    (ids : NonEmptyList DefectId) (rem : List CheckStep) (headSha : CommitSha) (r : SM1Record),
    Reachable ownership s ∧
    findBranchRunByRunId? s runId = some br ∧
    br.phase = .firstPrinciplesRCA ids rem headSha ∧
    props.all (fun p => p.certifier.asOwner?.isNone) = true ∧
    s.ledger.sm1.contains r = true ∧
    r.state = .defectDetected ∧
    step s nowMs (.submitClosureProposals runId props) = .ok (.appended s' cmds))

def MultiChangeBatchRecurrence : Prop :=
  (∀ (sm1s : List SM1Record) (src : DefectSource) (c1 c2 : ChangeId)
    (thresh : Nat) (hThresh : thresh >= 2),
    c1 ≠ c2 →
    let occ1 := OccurrenceKey.normalize (NonEmptyList.singleton c1)
    let occ2 := OccurrenceKey.normalize (NonEmptyList.singleton c2)
    (∀ r0, findSM1? sm1s src = some r0 →
      r0.totalDistinctOccurrences >= 2 ∨ !(sm1CoversOccurrence r0 occ1 && sm1CoversOccurrence r0 occ2)) →
    let sm1a := sm1ObserveOccurrence sm1s src occ1 false thresh hThresh
    let sm1b := sm1ObserveOccurrence sm1a src occ2 false thresh hThresh
    ∃ r, sm1b.contains r = true ∧ r.source = src ∧ r.totalDistinctOccurrences >= 2) ∧
  (∀ (r0 : SM1Record) (bounds : NonEmptyList DeferralBound) (cert : PersistedAuthorityRecord)
    (c1 c2 : ChangeId) (hThresh : r0.churnThreshold >= 2),
    c1 ≠ c2 →
    let occ1 := OccurrenceKey.normalize (NonEmptyList.singleton c1)
    let occ2 := OccurrenceKey.normalize (NonEmptyList.singleton c2)
    r0.state = .deferredActive bounds cert occ1 →
    sm1CoversOccurrence r0 occ2 = false →
    let sm1a := sm1ObserveOccurrence [r0] r0.source occ1 false r0.churnThreshold hThresh
    let sm1b := sm1ObserveOccurrence sm1a r0.source occ2 false r0.churnThreshold hThresh
    ∃ r' trig, sm1b = [r'] ∧ r'.source = r0.source ∧
      r'.totalDistinctOccurrences >= 2 ∧ r'.state = .deferredExpired bounds trig) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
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
        ∃ trig, r.state = .deferredExpired bounds trig)) ∧
  (∃ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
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
    step s nowMs (.reviewStepReported runId report) = .ok (.appended s' cmds))

def AuthorResweepFailClosed : Prop :=
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
    (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
    (rem : List CheckStep) (actors : NonEmptyList ActorId),
    findBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    (∃ r ∈ reasons.toList, r.isAuthorResweepable = false) →
    ∃ rej, step s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
    (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
    (rem : List CheckStep) (actors : NonEmptyList ActorId),
    findBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    (newHead = parkedHead ∨ newHead = br.submittedHead ∨ newHead ∈ br.resweepSubmittedHeads) →
    ∃ rej, step s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
    (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
    (rem : List CheckStep) (actors : NonEmptyList ActorId),
    findBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    hasReservedSM1Defect s.ledger.sm1 br.defects = true →
    ∃ rej, step s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
    (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
    (rem : List CheckStep) (actors : NonEmptyList ActorId),
    findBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    (∃ p ∈ br.stagedClosures, isNonWaivingStagedProposal p = false) →
    ∃ rej, step s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
    (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
    (rem : List CheckStep) (actors : NonEmptyList ActorId),
    findBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    hasUnfixedStagedAtHead br.defects br.stagedClosures newHead = true →
    ∃ rej, step s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (runId : RunId) (br : BranchRunState)
    (reasons : NonEmptyList ParkingReason) (parkedHead newHead : CommitSha)
    (rem : List CheckStep) (actors : NonEmptyList ActorId),
    findBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) →
    isCleanPipelineCustody br.custody = false →
    ∃ rej, step s nowMs (.authorResweep runId newHead actors) = .error rej) ∧
  (∀ (ownership : RepoOwnership) (s : KernelState) (nowMs : Nat) (runId : RunId)
    (br : BranchRunState) (newHead : CommitSha) (actors : NonEmptyList ActorId)
    (disp : StepJournalDisposition),
    Reachable ownership s →
    findBranchRunByRunId? s runId = some br →
    step s nowMs (.authorResweep runId newHead actors) = .ok disp →
    ∃ s' cmds, disp = .appended s' cmds ∧
      (∃ reasons parkedHead rem,
        br.phase = .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) ∧
        reasons.toList.all ParkingReason.isAuthorResweepable = true ∧
        newHead ≠ parkedHead ∧
        newHead ≠ br.submittedHead ∧
        newHead ∉ br.resweepSubmittedHeads ∧
        hasReservedSM1Defect s.ledger.sm1 br.defects = false ∧
        br.stagedClosures.all isNonWaivingStagedProposal = true ∧
        hasUnfixedStagedAtHead br.defects br.stagedClosures newHead = false ∧
        isCleanPipelineCustody br.custody = true ∧
        s'.ledger.sm1 = s.ledger.sm1 ∧
        s'.ledger.changeAuthors.map (·.1) = s.ledger.changeAuthors.map (·.1) ∧
        ∃ br' pend rem' repairStep,
          findBranchRunByRunId? s' runId = some br' ∧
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
    Reachable ownership s →
    findBranchRunByRunId? s key.runId = some br →
    br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep) →
    br.settledEffects.contains key = false →
    step s nowMs (.effectCompleted key (.resweepWorktreePrepared obsHead cl prepOk mods)) = .ok (.appended s' cmds) →
    ((cl ≠ .clean ∨ prepOk = false) →
      s'.ledger.totalFixReworkRounds = s.ledger.totalFixReworkRounds ∧
      cmds = [] ∧
      ∃ br' rs rem', findBranchRunByRunId? s' key.runId = some br' ∧
        br'.resweepSubmittedHeads = br.resweepSubmittedHeads ∧
        br'.phase = .parkedForOwner rs (.resumeResweepPrepare parkedHead targetHead rem' repairStep)) ∧
    ((cl = .clean ∧ prepOk = true) →
      obsHead = targetHead ∧
      s'.ledger.sm1 = s.ledger.sm1 ∧
      s'.ledger.changeAuthors = s.ledger.changeAuthors ∧
      s'.ledger.totalFixReworkRounds = s.ledger.totalFixReworkRounds + 1 ∧
      ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
        br'.changes = br.changes ∧
        br'.allSubmittedHeads.contains targetHead = true ∧
        phasePendingRecheck br'.phase = CheckStep.allCore ∧
        (∀ pol protNel,
          br.policy = some pol →
          NonEmptyList.ofList? (matchProtectedPaths pol mods) = some protNel →
          br'.phase = .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
            (.resumeSweepStep .rebase targetHead CheckStep.allCore)))) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (runId : RunId)
    (br : BranchRunState) (rs : NonEmptyList ParkingReason)
    (parkedHead targetHead : CommitSha) (rem : List CheckStep) (repairStep : CheckStep)
    (owner : OwnerAuthorityProof) (reason : String) (cmds : List EffectCommand),
    Reachable ownership s →
    findBranchRunByRunId? s runId = some br →
    br.phase = .parkedForOwner rs (.resumeResweepPrepare parkedHead targetHead rem repairStep) →
    step s nowMs (.ownerDecided (some runId) (.abortRun owner reason)) = .ok (.appended s' cmds) →
    cmds = [] ∧
      (∀ rid wtId, cmds.contains (.cleanupWorktree rid wtId) = false) ∧
      ∃ br', findBranchRunByRunId? s' runId = some br' ∧
        br'.phase = .aborted reason parkedHead ∧
        br'.custody = br.custody) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
    (br : BranchRunState) (pend : PendingEffect) (parkedHead targetHead : CommitSha)
    (rem : List CheckStep) (repairStep : CheckStep) (detail : String) (cmds : List EffectCommand),
    Reachable ownership s →
    findBranchRunByRunId? s key.runId = some br →
    br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep) →
    br.settledEffects.contains key = false →
    step s nowMs (.effectCompleted key (.effectFailed detail)) = .ok (.appended s' cmds) →
    cmds = [] ∧
      ∃ br' rs rem', findBranchRunByRunId? s' key.runId = some br' ∧
        br'.resweepSubmittedHeads = br.resweepSubmittedHeads ∧
        br'.phase = .parkedForOwner rs (.resumeResweepPrepare parkedHead targetHead rem' repairStep) ∧
        isCleanPipelineCustody br'.custody = false) ∧
  (∀ (ownership : RepoOwnership) (s s' : KernelState) (nowMs : Nat) (key : IdempotencyKey)
    (br : BranchRunState) (pend : PendingEffect) (parkedHead targetHead obsHead : CommitSha)
    (rem : List CheckStep) (repairStep : CheckStep)
    (cl : WorktreeCleanliness) (mods : List String) (cmds : List EffectCommand),
    Reachable ownership s →
    findBranchRunByRunId? s key.runId = some br →
    br.phase = .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead rem repairStep) →
    br.settledEffects.contains key = false →
    step s nowMs (.reconcilePendingEffect key (.resweepWorktreeObserved obsHead cl mods)) = .ok (.appended s' cmds) →
    ∃ br', findBranchRunByRunId? s' key.runId = some br' ∧
      ∀ wtId sub cur cl', br'.custody = some (.pipelineOwned wtId sub cur cl') →
        cur = obsHead ∧ cl' = cl) ∧
  (∃ (ownership : RepoOwnership) (s s1 s2 : KernelState) (t1 t2 : Nat) (runId : RunId)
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
    s2.ledger.totalFixReworkRounds = s.ledger.totalFixReworkRounds + 1)

def OrphanReapFailClosed : Prop :=
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest),
    req.lockState = .held →
    ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    findBranchRunByRunId? s req.runId = some br →
    orphanRunKindOfPhase br.phase = none →
    ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    findBranchRunByRunId? s req.runId = some br →
    (currentHeadOfRun br ≠ br.submittedHead ∨
      isOrphanCleanPersistedCustody br.custody br.submittedHead = false) →
    ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    findBranchRunByRunId? s req.runId = some br →
    ((∃ h cl, req.worktreeState = .presentUnclean h cl) ∨
      (∃ det, req.worktreeState = .unreadable det) ∨
      (∃ h a, req.worktreeState = .presentClean h a ∧ (h ≠ br.submittedHead ∨ isValidArchiveRef a = false)) ∨
      (∃ a, req.worktreeState = .absent (some a) ∧ isValidArchiveRef a = false) ∨
      (req.worktreeState = .absent none ∧ custodyRequiresOrphanArchiveRef br.custody = true)) →
    ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    findBranchRunByRunId? s req.runId = some br →
    orphanRunKindOfPhase br.phase = some .parked →
    req.branchState ≠ .verifiedAbsentLocallyAndRemote →
    ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (s : KernelState) (nowMs : Nat) (req : OrphanReapRequest) (br : BranchRunState),
    findBranchRunByRunId? s req.runId = some br →
    orphanRunKindOfPhase br.phase = some .dead →
    req.branchState ≠ .verifiedAbsentLocallyAndRemote →
    (nowMs < br.lastActivityAtMs ∨ nowMs - br.lastActivityAtMs < req.retentionMs) →
    ∃ rej, step s nowMs (.reapOrphanRun req) = .error rej) ∧
  (∀ (ownership : RepoOwnership) (s : KernelState) (nowMs : Nat)
    (req : OrphanReapRequest) (br : BranchRunState) (disp : StepJournalDisposition),
    Reachable ownership s →
    findBranchRunByRunId? s req.runId = some br →
    step s nowMs (.reapOrphanRun req) = .ok disp →
    ∃ s' kind archRef?,
      disp = .appended s' [] ∧
      req.lockState = .unlockedOrMissing ∧
      orphanRunKindOfPhase br.phase = some kind ∧
      currentHeadOfRun br = br.submittedHead ∧
      isOrphanCleanPersistedCustody br.custody br.submittedHead = true ∧
      (req.branchState = .verifiedAbsentLocallyAndRemote ∨
        (kind = .dead ∧ nowMs ≥ br.lastActivityAtMs ∧ nowMs - br.lastActivityAtMs ≥ req.retentionMs)) ∧
      (∀ h a, req.worktreeState = .presentClean h a →
        h = br.submittedHead ∧ isValidArchiveRef a = true ∧ archRef? = some a) ∧
      (custodyRequiresOrphanArchiveRef br.custody = true →
        ∃ a, archRef? = some a ∧ isValidArchiveRef a = true) ∧
      (∀ a, archRef? = some a → isValidArchiveRef a = true) ∧
      s'.ledger = s.ledger ∧
      ∃ br', findBranchRunByRunId? s' req.runId = some br' ∧
        br'.phase = .aborted (trimStr req.reason) br.submittedHead ∧
        br'.stagedClosures = [] ∧
        br'.defects = br.defects ∧
        br'.custody = some (.custodyReturned br.submittedHead archRef?)) ∧
  (∃ (ownership1 ownership2 : RepoOwnership)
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
    br2'.phase = .aborted (trimStr req2.reason) br2.submittedHead)

end

end VandVCore.Obligations
