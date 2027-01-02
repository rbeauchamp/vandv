module

public import VandVCore.Domain

namespace VandVCore

@[expose] public section

inductive AgentTurnKind where
  | readOnlyReview
  | readOnlyVerify
  | readOnlyDocument
  | readOnlyLint
  | readOnlyRca
  | fixerRepair (step : CheckStep) (fixerActor : ActorId)
  deriving DecidableEq

namespace AgentTurnKind

instance : Repr AgentTurnKind where
  reprPrec
    | .readOnlyReview, _ => "AgentTurnKind.readOnlyReview"
    | .readOnlyVerify, _ => "AgentTurnKind.readOnlyVerify"
    | .readOnlyDocument, _ => "AgentTurnKind.readOnlyDocument"
    | .readOnlyLint, _ => "AgentTurnKind.readOnlyLint"
    | .readOnlyRca, _ => "AgentTurnKind.readOnlyRca"
    | .fixerRepair st fx, _ => s!"AgentTurnKind.fixerRepair({repr st}, {repr fx})"

end AgentTurnKind

def asciiLowerChar (c : Char) : Char :=
  if 'A' <= c && c <= 'Z' then Char.ofNat (c.toNat + 32) else c

def asciiLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

def forbiddenWorkspaceMarkers : List String :=
  [".git", "AGENTS.md", "GEMINI.md", ".agents", ".agent", "_agents", "_agent"]

def forbiddenWorkspaceMarkersLower : List String :=
  forbiddenWorkspaceMarkers.map asciiLower

def isForbiddenWorkspaceMarker (name : String) : Bool :=
  forbiddenWorkspaceMarkersLower.contains (asciiLower (trimStr name))

def detectForbiddenWorkspaceMarkers (entries : List String) : List String :=
  ((entries.map trimStr).filter fun e => forbiddenWorkspaceMarkersLower.contains (asciiLower e)).eraseDups

inductive NeutralizationKind where
  | isolatedEmptyTempCwd (targetWorktreeRel : String) (allowlistedFlags : List String)
  | standardWorktreeTurn (allowlistedFlags : List String)
  deriving @[expose] Repr, @[expose] DecidableEq

structure NeutralizationDecision where
  private mk ::
  kind : NeutralizationKind

theorem NeutralizationDecision.ext {a b : NeutralizationDecision} (h : a.kind = b.kind) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq NeutralizationDecision := fun a b =>
  if h : a.kind = b.kind then isTrue (NeutralizationDecision.ext h)
  else isFalse (fun hab => h (congrArg NeutralizationDecision.kind hab))

namespace NeutralizationDecision

instance : Repr NeutralizationDecision where
  reprPrec d _ := s!"NeutralizationDecision({repr d.kind})"

end NeutralizationDecision

structure RawAgentNeutralizationProbe where
  disableProjectSettings : Bool
  turnKind : AgentTurnKind
  hasIsolatedEmptyCwd : Bool
  cwdInsideTargetRepo : Bool
  ancestorHasWorkspaceMarker : Bool
  detectedAncestorMarkers : List String := []
  usesCheckoutOverlay : Bool
  isResumedSession : Bool
  hasNonAllowlistedFlag : Bool
  targetWorktreeRel : String
  allowlistedFlags : List String
  deriving DecidableEq

namespace RawAgentNeutralizationProbe

instance : Repr RawAgentNeutralizationProbe where
  reprPrec p _ :=
    s!"RawAgentNeutralizationProbe(disable={p.disableProjectSettings}, turn={repr p.turnKind}, isolatedCwd={p.hasIsolatedEmptyCwd}, insideRepo={p.cwdInsideTargetRepo}, ancestorMarker={p.ancestorHasWorkspaceMarker})"

end RawAgentNeutralizationProbe

structure AgentInvocationSpec where
  runId : RunId
  turnKind : AgentTurnKind
  neutralization : NeutralizationDecision
  headSha : CommitSha
  changeIntents : List (ChangeId × NonVacuousIntent)
  fastPathAllowed : Bool
  deriving DecidableEq

namespace AgentInvocationSpec

instance : Repr AgentInvocationSpec where
  reprPrec s _ :=
    s!"AgentInvocationSpec(run={repr s.runId}, kind={repr s.turnKind}, intents={s.changeIntents.length}, fastPath={s.fastPathAllowed})"

end AgentInvocationSpec

structure ForgePRInfo where
  prRef : PullRequestRef
  branch : String
  liveBaseBranch : String
  deriving DecidableEq

namespace ForgePRInfo

instance : Repr ForgePRInfo where
  reprPrec p _ := s!"ForgePRInfo(ref={repr p.prRef}, branch={repr p.branch}, base={repr p.liveBaseBranch})"

end ForgePRInfo

inductive ForgeCIOutcome where
  | checksPassed (headSha : CommitSha)
  | noCiConfigured (headSha : CommitSha)
  | emptyChecksRefused (headSha : CommitSha)
  | checksPending (headSha : CommitSha)
  | checksFailed (headSha : CommitSha) (failedNames : NonEmptyList String)
  | reviewBotParked (headSha : CommitSha) (botAppName : String)
  deriving DecidableEq

namespace ForgeCIOutcome

instance : Repr ForgeCIOutcome where
  reprPrec
    | .checksPassed sha, _ => s!"ForgeCIOutcome.checksPassed({repr sha})"
    | .noCiConfigured sha, _ => s!"ForgeCIOutcome.noCiConfigured({repr sha})"
    | .emptyChecksRefused sha, _ => s!"ForgeCIOutcome.emptyChecksRefused({repr sha})"
    | .checksPending sha, _ => s!"ForgeCIOutcome.checksPending({repr sha})"
    | .checksFailed sha fs, _ => s!"ForgeCIOutcome.checksFailed({repr sha}, {repr fs.toList})"
    | .reviewBotParked sha app, _ => s!"ForgeCIOutcome.reviewBotParked({repr sha}, {repr app})"

def headSha : ForgeCIOutcome → CommitSha
  | .checksPassed sha => sha
  | .noCiConfigured sha => sha
  | .emptyChecksRefused sha => sha
  | .checksPending sha => sha
  | .checksFailed sha _ => sha
  | .reviewBotParked sha _ => sha

end ForgeCIOutcome

structure ReviewStepReport where
  private mk ::
  headSha : CommitSha
  reviewedPaths : List String
  allChangedPaths : NonEmptyList String
  trustedReviewablePaths : List String
  findings : List GateFinding
  coverageComplete : trustedReviewablePaths.all (fun p => reviewedPaths.contains p) = true

theorem ReviewStepReport.ext {a b : ReviewStepReport}
    (h1 : a.headSha = b.headSha)
    (h2 : a.reviewedPaths = b.reviewedPaths)
    (h3 : a.allChangedPaths = b.allChangedPaths)
    (h4 : a.trustedReviewablePaths = b.trustedReviewablePaths)
    (h5 : a.findings = b.findings) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; rfl

instance : DecidableEq ReviewStepReport := fun a b =>
  if h1 : a.headSha = b.headSha then
    if h2 : a.reviewedPaths = b.reviewedPaths then
      if h3 : a.allChangedPaths = b.allChangedPaths then
        if h4 : a.trustedReviewablePaths = b.trustedReviewablePaths then
          if h5 : a.findings = b.findings then
            isTrue (ReviewStepReport.ext h1 h2 h3 h4 h5)
          else isFalse (fun hab => h5 (congrArg ReviewStepReport.findings hab))
        else isFalse (fun hab => h4 (congrArg ReviewStepReport.trustedReviewablePaths hab))
      else isFalse (fun hab => h3 (congrArg ReviewStepReport.allChangedPaths hab))
    else isFalse (fun hab => h2 (congrArg ReviewStepReport.reviewedPaths hab))
  else isFalse (fun hab => h1 (congrArg ReviewStepReport.headSha hab))

namespace ReviewStepReport

instance : Repr ReviewStepReport where
  reprPrec r _ :=
    s!"ReviewStepReport(head={repr r.headSha}, changed={r.allChangedPaths.length}, reviewable={r.trustedReviewablePaths.length}, findings={r.findings.length})"

end ReviewStepReport

structure DocumentStepReport where
  headSha : CommitSha
  findings : List GateFinding
  autoEditKind : Option Pass1AutoEditKind
  modifiedPaths : List String
  deriving DecidableEq

namespace DocumentStepReport

instance : Repr DocumentStepReport where
  reprPrec r _ :=
    s!"DocumentStepReport(head={repr r.headSha}, findings={r.findings.length}, autoEdit={repr r.autoEditKind}, modified={r.modifiedPaths.length})"

end DocumentStepReport

structure VerifyStepReport where
  headSha : CommitSha
  verdict : VerifyVerdict
  findings : List GateFinding
  unexpectedTestsDetected : Bool := false
  deriving DecidableEq

namespace VerifyStepReport

instance : Repr VerifyStepReport where
  reprPrec r _ :=
    s!"VerifyStepReport(head={repr r.headSha}, verdict={repr r.verdict}, findings={r.findings.length}, unexpectedTests={r.unexpectedTestsDetected})"

end VerifyStepReport

structure GateEntryRequest where
  repo : RepoId
  changeSetId : ChangeSetId
  runId : RunId
  branch : BranchRef
  changes : NonEmptyList ChangeRecord
  ownership : RepoOwnership
  submittedHead : CommitSha
  closingRefs : List String := []
  deriving DecidableEq

namespace GateEntryRequest

instance : Repr GateEntryRequest where
  reprPrec r _ :=
    s!"GateEntryRequest(repo={repr r.repo}, cs={repr r.changeSetId}, run={repr r.runId}, branch={repr r.branch}, changes={r.changes.length})"

end GateEntryRequest

inductive EffectCommand where
  | loadTrustedPolicy (repo : RepoId) (defaultBranch : String)
  | prepareWorktree (runId : RunId) (repo : RepoId) (branch : BranchRef) (submittedHead : CommitSha)
  | prepareResweepWorktree (runId : RunId) (repo : RepoId) (branch : BranchRef)
      (parkedHead : CommitSha) (newHead : CommitSha)
  | invokeNeutralizedAgent (spec : AgentInvocationSpec)
  | runTrustedCommand (runId : RunId) (step : CheckStep) (command : String)
  | verifyUpstreamCommit (runId : RunId) (repo : RepoId) (source : DefectSource)
      (landedCommit : CommitSha) (targetHead : CommitSha)
  | preparePublishFacts (runId : RunId) (repo : RepoId) (branch : BranchRef) (headSha : CommitSha)
  | writePrePushAttestation (runId : RunId) (prRef : PullRequestRef) (proposedHead : CommitSha)
  | pushWithSafety (runId : RunId) (witness : PushSafetyWitness)
  | publishPullRequest (runId : RunId) (branch : BranchRef) (effectiveBaseBranch : String)
      (headSha : CommitSha) (closingRefs : List String)
  | pollForgeCI (runId : RunId) (prRef : PullRequestRef) (headSha : CommitSha)
  | cleanupWorktree (runId : RunId) (worktreeId : String)
  deriving DecidableEq

namespace EffectCommand

instance : Repr EffectCommand where
  reprPrec
    | .loadTrustedPolicy r d, _ => s!"EffectCommand.loadTrustedPolicy({repr r}, {repr d})"
    | .prepareWorktree id r b h, _ => s!"EffectCommand.prepareWorktree({repr id}, {repr r}, {repr b}, {repr h})"
    | .prepareResweepWorktree id r b ph nh, _ =>
      s!"EffectCommand.prepareResweepWorktree({repr id}, {repr r}, {repr b}, parked={repr ph}, new={repr nh})"
    | .invokeNeutralizedAgent s, _ => s!"EffectCommand.invokeNeutralizedAgent({repr s})"
    | .runTrustedCommand id st cmd, _ => s!"EffectCommand.runTrustedCommand({repr id}, {repr st}, {repr cmd})"
    | .verifyUpstreamCommit id r s sha h, _ => s!"EffectCommand.verifyUpstreamCommit({repr id}, {repr r}, {s.render}, {repr sha}, {repr h})"
    | .preparePublishFacts id r b h, _ => s!"EffectCommand.preparePublishFacts({repr id}, {repr r}, {repr b}, {repr h})"
    | .writePrePushAttestation id pr sha, _ => s!"EffectCommand.writePrePushAttestation({repr id}, {repr pr}, {repr sha})"
    | .pushWithSafety id w, _ => s!"EffectCommand.pushWithSafety({repr id}, {repr w})"
    | .publishPullRequest id b base sha cls, _ => s!"EffectCommand.publishPullRequest({repr id}, {repr b}, {repr base}, {repr sha}, closes={cls.length})"
    | .pollForgeCI id pr sha, _ => s!"EffectCommand.pollForgeCI({repr id}, {repr pr}, {repr sha})"
    | .cleanupWorktree id wt, _ => s!"EffectCommand.cleanupWorktree({repr id}, {repr wt})"

end EffectCommand

structure PendingEffect where
  idempotencyKey : IdempotencyKey
  command : EffectCommand
  deriving DecidableEq

namespace PendingEffect

instance : Repr PendingEffect where
  reprPrec p _ := s!"PendingEffect(key={repr p.idempotencyKey}, cmd={repr p.command})"

end PendingEffect

inductive EffectResumeTarget where
  | afterPolicyLoad
  | afterWorktreePrepare
  | afterResweepWorktree (parkedHead : CommitSha) (newHead : CommitSha)
      (pendingRecheck : List CheckStep) (repairStep : CheckStep)
  | afterRebase (baseHead : CommitSha) (pendingRecheck : List CheckStep)
  | afterRepairCommit (baseHead : CommitSha) (nextRecheck : List CheckStep) (fixerActor : ActorId)
  | afterVerifyUpstreamCommit (source : DefectSource) (forms : NonEmptyList EliminationForm)
      (landedCommit : CommitSha) (certifier : PersistedAuthorityRecord)
      (churnAck : Option NonVacuousRationale) (headSha : CommitSha) (pendingRecheck : List CheckStep)
  | afterPublishFacts (headSha : CommitSha)
  | afterPrePushAttestation (plan : PrePushSafetyPlan) (expectedPr : PullRequestRef)
      (effectiveBaseBranch : String)
  | afterPush (proposedHead : CommitSha) (effectiveBaseBranch : String) (existingPr : Option PullRequestRef)
  | afterPublishPR (headSha : CommitSha)
  | afterCleanup (outcome : TerminalOutcomeKind)
  deriving DecidableEq

namespace EffectResumeTarget

instance : Repr EffectResumeTarget where
  reprPrec
    | .afterPolicyLoad, _ => "EffectResumeTarget.afterPolicyLoad"
    | .afterWorktreePrepare, _ => "EffectResumeTarget.afterWorktreePrepare"
    | .afterResweepWorktree ph nh rem st, _ =>
      s!"EffectResumeTarget.afterResweepWorktree(parked={repr ph}, new={repr nh}, recheck={repr rem}, step={repr st})"
    | .afterRebase base rem, _ => s!"EffectResumeTarget.afterRebase(base={repr base}, recheck={repr rem})"
    | .afterRepairCommit base rem fx, _ => s!"EffectResumeTarget.afterRepairCommit(base={repr base}, recheck={repr rem}, fixer={repr fx})"
    | .afterVerifyUpstreamCommit src _ sha _ _ h rem, _ => s!"EffectResumeTarget.afterVerifyUpstreamCommit({src.render}, sha={repr sha}, head={repr h}, recheck={repr rem})"
    | .afterPublishFacts h, _ => s!"EffectResumeTarget.afterPublishFacts(head={repr h})"
    | .afterPrePushAttestation _ pr b, _ => s!"EffectResumeTarget.afterPrePushAttestation(pr={repr pr}, base={repr b})"
    | .afterPush sha b _, _ => s!"EffectResumeTarget.afterPush(head={repr sha}, base={repr b})"
    | .afterPublishPR sha, _ => s!"EffectResumeTarget.afterPublishPR(head={repr sha})"
    | .afterCleanup out, _ => s!"EffectResumeTarget.afterCleanup({repr out})"

end EffectResumeTarget

inductive SM2Phase where
  | awaitingEffect (pending : PendingEffect) (resumeTarget : EffectResumeTarget)
  | sweeping (activeStep : CheckStep) (pendingRecheck : List CheckStep) (sweptHead : CommitSha)
  | firstPrinciplesRCA (openDefectIds : NonEmptyList DefectId) (pendingRecheck : List CheckStep)
      (sweptHead : CommitSha)
  | awaitingCI (headSha : CommitSha) (prRef : PullRequestRef)
  | parkedForOwner (reasons : NonEmptyList ParkingReason) (resumeTarget : ParkedResumeTarget)
  | cleanPass (publishedHead : CommitSha) (prRef : Option PullRequestRef)
  | passedWithClosure (publishedHead : CommitSha) (prRef : Option PullRequestRef) (withOverride : Bool)
  | aborted (reason : String) (heldHead : CommitSha)
  deriving DecidableEq

namespace SM2Phase

instance : Repr SM2Phase where
  reprPrec
    | .awaitingEffect p _, _ => s!"SM2Phase.awaitingEffect({repr p})"
    | .sweeping st rem sha, _ => s!"SM2Phase.sweeping(step={repr st}, recheck={repr rem}, head={repr sha})"
    | .firstPrinciplesRCA ids rem _, _ => s!"SM2Phase.firstPrinciplesRCA(open={ids.length}, recheck={repr rem})"
    | .awaitingCI sha pr, _ => s!"SM2Phase.awaitingCI(head={repr sha}, pr={repr pr})"
    | .parkedForOwner rs tgt, _ => s!"SM2Phase.parkedForOwner(reasons={repr rs.toList}, target={repr tgt})"
    | .cleanPass sha pr, _ => s!"SM2Phase.cleanPass(head={repr sha}, pr={repr pr})"
    | .passedWithClosure sha pr ov, _ => s!"SM2Phase.passedWithClosure(head={repr sha}, pr={repr pr}, override={ov})"
    | .aborted r sha, _ => s!"SM2Phase.aborted(reason={repr r}, head={repr sha})"

def isTerminal : SM2Phase → Bool
  | .cleanPass _ _ | .passedWithClosure _ _ _ | .aborted _ _ => true
  | _ => false

def isGatePassed : SM2Phase → Bool
  | .cleanPass _ _ | .passedWithClosure _ _ _ => true
  | _ => false

def isWorking : SM2Phase → Bool
  | .awaitingEffect _ _ | .sweeping _ _ _ | .firstPrinciplesRCA _ _ _ | .awaitingCI _ _ => true
  | .parkedForOwner _ _ | .cleanPass _ _ | .passedWithClosure _ _ _ | .aborted _ _ => false

def isParked : SM2Phase → Bool
  | .parkedForOwner _ _ => true
  | _ => false

end SM2Phase

inductive InstanceProposal where
  | fixedBeforeLanding
  | requestScopedShippedException (rationale : NonVacuousRationale)
  deriving DecidableEq

inductive SystemicProposal where
  | keepStanding
  | proposeEliminatedUpstream (forms : NonEmptyList EliminationForm) (landedCommit : CommitSha)
  | proposeDeferredWithinBounds (bounds : NonEmptyList DeferralBound)
  | requestOwnerAcceptedRisk (rationale : NonVacuousRationale)
  deriving DecidableEq

structure ClosureProposal where
  defectId : DefectId
  instanceAction : InstanceProposal
  systemicAction : SystemicProposal
  certifier : AuthorityProof
  fixerActor : Option ActorId := none
  churnAck : Option NonVacuousRationale := none
  deriving DecidableEq

inductive OwnerDecision where
  | approveCleanNoSurface (owner : OwnerAuthorityProof)
  | approveScopedShippedException (owner : OwnerAuthorityProof) (defectId : DefectId)
      (rationale : NonVacuousRationale)
  | acceptSystemicRisk (owner : OwnerAuthorityProof) (source : DefectSource)
      (rationale : NonVacuousRationale)
  | reopenAcceptedRisk (owner : OwnerAuthorityProof) (source : DefectSource)
      (rationale : NonVacuousRationale)
  | certifyOwnerElimination (owner : OwnerAuthorityProof) (source : DefectSource)
      (forms : NonEmptyList EliminationForm) (landedCommit : CommitSha)
      (churnAck : Option NonVacuousRationale)
  | directRepair (owner : OwnerAuthorityProof) (step : CheckStep) (fixerActor : ActorId)
      (churnAck : Option NonVacuousRationale)
  | resumeAfterExternalFix (owner : OwnerAuthorityProof) (newHead : CommitSha)
      (cleanliness : WorktreeCleanliness) (fixerActor : ActorId)
      (modifiedPaths : List String) (churnAck : Option NonVacuousRationale)
  | retryParkedStep (owner : OwnerAuthorityProof)
  | retryCleanup (owner : OwnerAuthorityProof)
  | overrideBlockingCI (owner : OwnerAuthorityProof) (rationale : NonVacuousRationale)
  | approveProtectedPathModification (owner : OwnerAuthorityProof) (rationale : NonVacuousRationale)
  | abortRun (owner : OwnerAuthorityProof) (reason : String)
  deriving DecidableEq

inductive EffectOutcome where
  | policyLoaded (policy : TrustedPolicySnapshot)
  | worktreePrepared (worktreeId : String) (headSha : CommitSha) (cleanliness : WorktreeCleanliness)
  | resweepWorktreePrepared (observedHead : CommitSha) (cleanliness : WorktreeCleanliness)
      (prepareOk : Bool) (modifiedPaths : List String)
  | rebaseCompleted (newHead : CommitSha) (cleanliness : WorktreeCleanliness)
      (targetBaseAncestor : Bool) (custodyPreserved : Bool) (modifiedPaths : List String)
  | repairCommitLanded (newHead : CommitSha) (cleanliness : WorktreeCleanliness)
      (fixerActor : ActorId) (modifiedPaths : List String)
  | upstreamCommitVerified (landedCommit : CommitSha) (commitExists : Bool) (isAncestorOrPinned : Bool)
  | publishFactsReady (plan : PrePushSafetyPlan) (livePr : Option ForgePRInfo)
  | prePushAttestationWritten (prRef : PullRequestRef) (attestedHead : CommitSha)
  | pushSucceeded (pushedHead : CommitSha)
  | pushCasConflict (observedRemoteHead : CommitSha)
  | pullRequestPublished (prRef : PullRequestRef) (liveBaseBranch : String)
      (publishedHeadSha : CommitSha) (attestationMatchesHead : Bool) (closingRefsVerified : Bool)
  | worktreeCleaned
  | effectFailed (detail : String)
  deriving DecidableEq

inductive ObservedExternalFact where
  | policyObserved (policy : TrustedPolicySnapshot)
  | worktreeObserved (worktreeId : String) (headSha : CommitSha) (cleanliness : WorktreeCleanliness)
  | resweepWorktreeObserved (observedHead : CommitSha) (cleanliness : WorktreeCleanliness)
      (modifiedPaths : List String)
  | worktreeMissing
  | rebaseObserved (observedHead : CommitSha) (cleanliness : WorktreeCleanliness)
      (targetBaseAncestor : Bool) (custodyPreserved : Bool) (modifiedPaths : List String)
  | repairCommitObserved (observedHead : CommitSha) (cleanliness : WorktreeCleanliness)
      (fixerActor : Option ActorId) (modifiedPaths : List String)
  | upstreamCommitObserved (landedCommit : CommitSha) (commitExists : Bool) (isAncestorOrPinned : Bool)
  | publishFactsObserved (plan : PrePushSafetyPlan) (livePr : Option ForgePRInfo)
  | prePushAttestationObserved (prRef : PullRequestRef) (attestedHead : CommitSha)
  | prePushAttestationMissing
  | remoteRefObserved (remoteHead : Option CommitSha)
  | pullRequestObserved (prRef : PullRequestRef) (liveBaseBranch : String)
      (observedHeadSha : CommitSha) (attestationMatchesHead : Bool) (closingRefsVerified : Bool)
  | pullRequestMissing
  deriving DecidableEq

inductive OrphanLockObservation where
  | held
  | unlockedOrMissing
  deriving @[expose] Repr, @[expose] DecidableEq

inductive OrphanBranchObservation where
  | present
  | unverifiable
  | verifiedAbsentLocallyAndRemote
  deriving @[expose] Repr, @[expose] DecidableEq

inductive OrphanWorktreeObservation where
  | absent (archiveRef : Option String)
  | presentClean (observedHead : CommitSha) (archiveRef : String)
  | presentUnclean (observedHead : CommitSha) (cleanliness : WorktreeCleanliness)
  | unreadable (detail : String)
  deriving @[expose] Repr, @[expose] DecidableEq

inductive OrphanRunKind where
  | parked
  | dead
  deriving @[expose] Repr, @[expose] DecidableEq

inductive OrphanReapTrigger where
  | branchDeleted
  | deadPastRetention
  deriving @[expose] Repr, @[expose] DecidableEq

structure OrphanReapRequest where
  runId : RunId
  lockState : OrphanLockObservation
  branchState : OrphanBranchObservation
  worktreeState : OrphanWorktreeObservation
  retentionMs : Nat
  reason : String
  deriving @[expose] Repr, @[expose] DecidableEq

inductive InputEvent where
  | enterChangeSet (req : GateEntryRequest)
  | reviewStepReported (runId : RunId) (report : ReviewStepReport)
  | verifyStepReported (runId : RunId) (report : VerifyStepReport)
  | pass1AutoEditReported (runId : RunId) (step : CheckStep) (kind : Pass1AutoEditKind)
      (headSha : CommitSha) (modifiedPaths : List String) (editorActor : Option ActorId)
      (defectsIfFactual : List ConfirmedDefectFinding)
      (nonDefectFindings : List GateFinding)
  | cleanStepCompleted (runId : RunId) (step : CheckStep) (headSha : CommitSha)
  | submitClosureProposals (runId : RunId) (proposals : NonEmptyList ClosureProposal)
  | ownerDecided (runId : Option RunId) (decision : OwnerDecision)
  | ejectChange (runId : RunId) (changeId : ChangeId) (destinationChangeSetId : ChangeSetId)
  | effectCompleted (key : IdempotencyKey) (outcome : EffectOutcome)
  | reconcilePendingEffect (key : IdempotencyKey) (observed : ObservedExternalFact)
  | resumeInterruptedStep (runId : RunId) (observedHead : CommitSha) (cleanliness : WorktreeCleanliness)
  | authorResweep (runId : RunId) (newHead : CommitSha) (authorActors : NonEmptyList ActorId)
  | reapOrphanRun (req : OrphanReapRequest)
  | forgeCIReported (runId : RunId) (ci : ForgeCIOutcome)
  | recordGateEscape (escape : GateEscape)
  deriving DecidableEq

inductive DomainRejection where
  | repoMismatch (expected : RepoId) (actual : RepoId)
  | unknownRunId (runId : RunId)
  | branchHasNonTerminalRun (branch : String) (existingRunId : RunId)
  | changeAlreadyActiveInOtherRun (changeId : ChangeId) (existingRunId : RunId)
  | nonMonotonicTimestamp (lastMs : Nat) (providedMs : Nat)
  | invalidPhase (expected : String) (actual : String)
  | policyNotLoaded
  | unknownChangeId (changeId : ChangeId)
  | cannotEjectLastChange
  | unknownDefectId (defectId : DefectId)
  | duplicateDefectProposal (detail : String)
  | defectSourceMismatch (expected : String) (actual : String)
  | defectAttributedToUnsweptChange (changeId : ChangeId)
  | factualPass1MissingDefect
  | cleanReviewMissingCoverage (uncoveredPaths : List String)
  | verifyNoGoWithoutConcreteDefect
  | verifyGoMissingPrimaryEvidence
  | verifyFailClaimWithNonNoGo
  | verifyNoSurfaceWithLiveClaims
  | verifyUnexpectedTestsUnderForbid
  | fixerActorRequired (detail : String)
  | ownerAuthorityRequired (reason : String)
  | authorityRejected (err : DecodeError)
  | irreversibleDeferralExpiry (source : String)
  | falsifiedEliminationCannotDefer (source : String)
  | reopenedRiskCannotDefer (source : String)
  | chronicChurnCannotDefer (source : String)
  | recurrenceCannotDefer (source : String)
  | invalidSM1Transition (detail : String)
  | unresolvedRecheckSteps (steps : List CheckStep)
  | openOrUnclosedDefectsRemain (count : Nat)
  | pendingEffectKeyMismatch (expected : IdempotencyKey) (actual : IdempotencyKey)
  | incompatibleEffectOutcome (detail : String)
  | headMismatch (expected : CommitSha) (actual : CommitSha)
  | prRefMismatch (expected : PullRequestRef) (actual : PullRequestRef)
  | branchMismatch (expected : String) (actual : String)
  | escapeFromUnpassedChangeSet (changeSetId : ChangeSetId)
  | internalInvariantViolation (detail : String)
  deriving DecidableEq

namespace DomainRejection

instance : Repr DomainRejection where
  reprPrec
    | .repoMismatch e a, _ => s!"DomainRejection.repoMismatch({repr e}, {repr a})"
    | .unknownRunId r, _ => s!"DomainRejection.unknownRunId({repr r})"
    | .branchHasNonTerminalRun b r, _ => s!"DomainRejection.branchHasNonTerminalRun({repr b}, {repr r})"
    | .changeAlreadyActiveInOtherRun c r, _ => s!"DomainRejection.changeAlreadyActiveInOtherRun({repr c}, {repr r})"
    | .nonMonotonicTimestamp l p, _ => s!"DomainRejection.nonMonotonicTimestamp({l}, {p})"
    | .invalidPhase e a, _ => s!"DomainRejection.invalidPhase({repr e}, {repr a})"
    | .policyNotLoaded, _ => "DomainRejection.policyNotLoaded"
    | .unknownChangeId c, _ => s!"DomainRejection.unknownChangeId({repr c})"
    | .cannotEjectLastChange, _ => "DomainRejection.cannotEjectLastChange"
    | .unknownDefectId d, _ => s!"DomainRejection.unknownDefectId({repr d})"
    | .duplicateDefectProposal d, _ => s!"DomainRejection.duplicateDefectProposal({repr d})"
    | .defectSourceMismatch e a, _ => s!"DomainRejection.defectSourceMismatch({repr e}, {repr a})"
    | .defectAttributedToUnsweptChange c, _ => s!"DomainRejection.defectAttributedToUnsweptChange({repr c})"
    | .factualPass1MissingDefect, _ => "DomainRejection.factualPass1MissingDefect"
    | .cleanReviewMissingCoverage ps, _ => s!"DomainRejection.cleanReviewMissingCoverage({repr ps})"
    | .verifyNoGoWithoutConcreteDefect, _ => "DomainRejection.verifyNoGoWithoutConcreteDefect"
    | .verifyGoMissingPrimaryEvidence, _ => "DomainRejection.verifyGoMissingPrimaryEvidence"
    | .verifyFailClaimWithNonNoGo, _ => "DomainRejection.verifyFailClaimWithNonNoGo"
    | .verifyNoSurfaceWithLiveClaims, _ => "DomainRejection.verifyNoSurfaceWithLiveClaims"
    | .verifyUnexpectedTestsUnderForbid, _ => "DomainRejection.verifyUnexpectedTestsUnderForbid"
    | .fixerActorRequired d, _ => s!"DomainRejection.fixerActorRequired({repr d})"
    | .ownerAuthorityRequired r, _ => s!"DomainRejection.ownerAuthorityRequired({repr r})"
    | .authorityRejected e, _ => s!"DomainRejection.authorityRejected({repr e})"
    | .irreversibleDeferralExpiry s, _ => s!"DomainRejection.irreversibleDeferralExpiry({repr s})"
    | .falsifiedEliminationCannotDefer s, _ => s!"DomainRejection.falsifiedEliminationCannotDefer({repr s})"
    | .reopenedRiskCannotDefer s, _ => s!"DomainRejection.reopenedRiskCannotDefer({repr s})"
    | .chronicChurnCannotDefer s, _ => s!"DomainRejection.chronicChurnCannotDefer({repr s})"
    | .recurrenceCannotDefer s, _ => s!"DomainRejection.recurrenceCannotDefer({repr s})"
    | .invalidSM1Transition d, _ => s!"DomainRejection.invalidSM1Transition({repr d})"
    | .unresolvedRecheckSteps st, _ => s!"DomainRejection.unresolvedRecheckSteps({repr st})"
    | .openOrUnclosedDefectsRemain n, _ => s!"DomainRejection.openOrUnclosedDefectsRemain({n})"
    | .pendingEffectKeyMismatch e a, _ => s!"DomainRejection.pendingEffectKeyMismatch({repr e}, {repr a})"
    | .incompatibleEffectOutcome d, _ => s!"DomainRejection.incompatibleEffectOutcome({repr d})"
    | .headMismatch e a, _ => s!"DomainRejection.headMismatch({repr e}, {repr a})"
    | .prRefMismatch e a, _ => s!"DomainRejection.prRefMismatch({repr e}, {repr a})"
    | .branchMismatch e a, _ => s!"DomainRejection.branchMismatch({repr e}, {repr a})"
    | .escapeFromUnpassedChangeSet c, _ => s!"DomainRejection.escapeFromUnpassedChangeSet({repr c})"
    | .internalInvariantViolation d, _ => s!"DomainRejection.internalInvariantViolation({repr d})"

end DomainRejection

inductive RehydrationError where
  | crossRepoEntry (expected : RepoId) (actual : RepoId)
  | nonMonotonicSequence (expected : Nat) (actual : Nat)
  | invalidSnapshotState (detail : String)
  | persistedAuthorityInvalid (detail : String)
  | invalidJournalNoOp (seqNo : Nat)
  | transitionReplayFailed (seqNo : Nat) (rejection : DomainRejection)
  deriving DecidableEq

namespace RehydrationError

instance : Repr RehydrationError where
  reprPrec
    | .crossRepoEntry e a, _ => s!"RehydrationError.crossRepoEntry({repr e}, {repr a})"
    | .nonMonotonicSequence e a, _ => s!"RehydrationError.nonMonotonicSequence({e}, {a})"
    | .invalidSnapshotState d, _ => s!"RehydrationError.invalidSnapshotState({repr d})"
    | .persistedAuthorityInvalid d, _ => s!"RehydrationError.persistedAuthorityInvalid({repr d})"
    | .invalidJournalNoOp n, _ => s!"RehydrationError.invalidJournalNoOp({n})"
    | .transitionReplayFailed n r, _ => s!"RehydrationError.transitionReplayFailed({n}, {repr r})"

end RehydrationError

structure PersistedClosureProposal where
  defectId : DefectId
  instanceAction : InstanceProposal
  systemicAction : SystemicProposal
  certifierRecord : PersistedAuthorityRecord
  fixerActor : Option ActorId := none
  churnAck : Option NonVacuousRationale := none
  deriving DecidableEq

structure RepoLedger where
  repo : RepoId
  ownership : RepoOwnership
  sm1 : List SM1Record
  changeAuthors : List (ChangeId × NonEmptyList ActorId)
  ejectedDefects : List ChangeDefect
  passedChangeSets : List ChangeSetId
  gateEscapes : List GateEscape
  totalPassedChangeSets : Nat
  pass1CleanChangeSets : Nat
  totalConfirmedDefectsObserved : Nat
  totalFixReworkRounds : Nat
  totalRefutedFalsePositives : Nat
  totalNonBlockingObservations : Nat
  falsePositiveRuleTargets : List (Option RepoId × Nat)
  deriving DecidableEq

structure BranchRunState where
  branch : BranchRef
  runId : RunId
  changeSetId : ChangeSetId
  submittedHead : CommitSha
  resweepSubmittedHeads : List CommitSha := []
  closingRefs : List String
  policy : Option TrustedPolicySnapshot
  changes : List ChangeRecord
  ejectedChanges : List ChangeRecord
  sweptChanges : List ChangeId
  lastObservedChangedPaths : List String
  custody : Option WorktreeCustodyState
  phase : SM2Phase
  defects : List ChangeDefect
  stagedClosures : List PersistedClosureProposal
  verifiedUpstreamCommits : List CommitSha
  settledEffects : List IdempotencyKey
  reviewRepairRounds : Nat
  verifyRepairRounds : Nat
  autoFixUsed : AutoFixBudgets
  reconcileAttempts : Nat
  stepResumeAttempts : Nat
  ciPollAttempts : Nat
  sweepsCompleted : Nat
  passedWithOverride : Bool
  ciOverrideRationale : Option NonVacuousRationale
  stepStartedAtMs : Nat
  roundStartedAtMs : Nat
  lastActivityAtMs : Nat
  deriving DecidableEq

def BranchRunState.allSubmittedHeads (br : BranchRunState) : List CommitSha :=
  br.submittedHead :: br.resweepSubmittedHeads

structure KernelState where
  ledger : RepoLedger
  seqNo : Nat
  lastTimestampMs : Nat
  branchRuns : List BranchRunState
  deriving DecidableEq

inductive StepJournalDisposition where
  | appended (state : KernelState) (commands : List EffectCommand)
  | idempotentNoOp (state : KernelState)
  deriving DecidableEq

namespace StepJournalDisposition

def state : StepJournalDisposition → KernelState
  | .appended s _ => s
  | .idempotentNoOp s => s

def commands : StepJournalDisposition → List EffectCommand
  | .appended _ cmds => cmds
  | .idempotentNoOp _ => []

def shouldAppendJournal : StepJournalDisposition → Bool
  | .appended _ _ => true
  | .idempotentNoOp _ => false

end StepJournalDisposition

inductive PersistedOwnerDecision where
  | approveCleanNoSurface (ownerRecord : PersistedAuthorityRecord)
  | approveScopedShippedException (ownerRecord : PersistedAuthorityRecord) (defectId : DefectId)
      (rationale : NonVacuousRationale)
  | acceptSystemicRisk (ownerRecord : PersistedAuthorityRecord) (source : DefectSource)
      (rationale : NonVacuousRationale)
  | reopenAcceptedRisk (ownerRecord : PersistedAuthorityRecord) (source : DefectSource)
      (rationale : NonVacuousRationale)
  | certifyOwnerElimination (ownerRecord : PersistedAuthorityRecord) (source : DefectSource)
      (forms : NonEmptyList EliminationForm) (landedCommit : CommitSha)
      (churnAck : Option NonVacuousRationale)
  | directRepair (ownerRecord : PersistedAuthorityRecord) (step : CheckStep) (fixerActor : ActorId)
      (churnAck : Option NonVacuousRationale)
  | resumeAfterExternalFix (ownerRecord : PersistedAuthorityRecord) (newHead : CommitSha)
      (cleanliness : WorktreeCleanliness) (fixerActor : ActorId)
      (modifiedPaths : List String) (churnAck : Option NonVacuousRationale)
  | retryParkedStep (ownerRecord : PersistedAuthorityRecord)
  | retryCleanup (ownerRecord : PersistedAuthorityRecord)
  | overrideBlockingCI (ownerRecord : PersistedAuthorityRecord) (rationale : NonVacuousRationale)
  | approveProtectedPathModification (ownerRecord : PersistedAuthorityRecord) (rationale : NonVacuousRationale)
  | abortRun (ownerRecord : PersistedAuthorityRecord) (reason : String)
  deriving DecidableEq

namespace PersistedOwnerDecision

def authorityRecord : PersistedOwnerDecision → PersistedAuthorityRecord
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

end PersistedOwnerDecision

inductive PersistedEvent where
  | enterChangeSet (req : GateEntryRequest)
  | reviewStepReported (runId : RunId) (report : ReviewStepReport)
  | verifyStepReported (runId : RunId) (report : VerifyStepReport)
  | pass1AutoEditReported (runId : RunId) (step : CheckStep) (kind : Pass1AutoEditKind)
      (headSha : CommitSha) (modifiedPaths : List String) (editorActor : Option ActorId)
      (defectsIfFactual : List ConfirmedDefectFinding)
      (nonDefectFindings : List GateFinding)
  | cleanStepCompleted (runId : RunId) (step : CheckStep) (headSha : CommitSha)
  | submitClosureProposals (runId : RunId) (proposals : NonEmptyList PersistedClosureProposal)
  | ownerDecided (runId : Option RunId) (decision : PersistedOwnerDecision)
  | ejectChange (runId : RunId) (changeId : ChangeId) (destinationChangeSetId : ChangeSetId)
  | effectCompleted (key : IdempotencyKey) (outcome : EffectOutcome)
  | reconcilePendingEffect (key : IdempotencyKey) (observed : ObservedExternalFact)
  | resumeInterruptedStep (runId : RunId) (observedHead : CommitSha) (cleanliness : WorktreeCleanliness)
  | authorResweep (runId : RunId) (newHead : CommitSha) (authorActors : NonEmptyList ActorId)
  | reapOrphanRun (req : OrphanReapRequest)
  | forgeCIReported (runId : RunId) (ci : ForgeCIOutcome)
  | recordGateEscape (escape : GateEscape)
  deriving DecidableEq

def eraseOwnerDecision : OwnerDecision → PersistedOwnerDecision
  | .approveCleanNoSurface o => .approveCleanNoSurface o.toAuditRecord
  | .approveScopedShippedException o id r => .approveScopedShippedException o.toAuditRecord id r
  | .acceptSystemicRisk o s r => .acceptSystemicRisk o.toAuditRecord s r
  | .reopenAcceptedRisk o s r => .reopenAcceptedRisk o.toAuditRecord s r
  | .certifyOwnerElimination o s f sha ack => .certifyOwnerElimination o.toAuditRecord s f sha ack
  | .directRepair o st fx ack => .directRepair o.toAuditRecord st fx ack
  | .resumeAfterExternalFix o h cl fx mod ack => .resumeAfterExternalFix o.toAuditRecord h cl fx mod ack
  | .retryParkedStep o => .retryParkedStep o.toAuditRecord
  | .retryCleanup o => .retryCleanup o.toAuditRecord
  | .overrideBlockingCI o r => .overrideBlockingCI o.toAuditRecord r
  | .approveProtectedPathModification o r => .approveProtectedPathModification o.toAuditRecord r
  | .abortRun o r => .abortRun o.toAuditRecord r

def eraseClosureProposal (p : ClosureProposal) : PersistedClosureProposal :=
  { defectId := p.defectId
    instanceAction := p.instanceAction
    systemicAction := p.systemicAction
    certifierRecord := p.certifier.toAuditRecord
    fixerActor := p.fixerActor
    churnAck := p.churnAck }

def eraseToPersistedEvent : InputEvent → PersistedEvent
  | .enterChangeSet req => .enterChangeSet req
  | .reviewStepReported rid r => .reviewStepReported rid r
  | .verifyStepReported rid r => .verifyStepReported rid r
  | .pass1AutoEditReported rid st k sha mod ed ds nds =>
    .pass1AutoEditReported rid st k sha mod ed ds nds
  | .cleanStepCompleted rid st sha => .cleanStepCompleted rid st sha
  | .submitClosureProposals rid ps => .submitClosureProposals rid (ps.map eraseClosureProposal)
  | .ownerDecided rid d => .ownerDecided rid (eraseOwnerDecision d)
  | .ejectChange rid cid dst => .ejectChange rid cid dst
  | .effectCompleted k out => .effectCompleted k out
  | .reconcilePendingEffect k obs => .reconcilePendingEffect k obs
  | .resumeInterruptedStep rid h cl => .resumeInterruptedStep rid h cl
  | .authorResweep rid h actors => .authorResweep rid h actors
  | .reapOrphanRun req => .reapOrphanRun req
  | .forgeCIReported rid ci => .forgeCIReported rid ci
  | .recordGateEscape e => .recordGateEscape e

structure JournalEntry where
  seqNo : Nat
  repo : RepoId
  timestampMs : Nat
  event : PersistedEvent
  deriving DecidableEq

structure Snapshot where
  schemaVersion : Nat
  repo : RepoId
  snapshotSeq : Nat
  state : KernelState
  deriving DecidableEq

def currentSchemaVersion : Nat := 2

end

public section

def decideAgentNeutralization (probe : RawAgentNeutralizationProbe) :
    Except DecodeError NeutralizationDecision :=
  if !probe.disableProjectSettings then
    if probe.hasNonAllowlistedFlag then
      .error (.neutralizationRefused "non-allowlisted harness flag rejected")
    else
      .ok ⟨.standardWorktreeTurn probe.allowlistedFlags⟩
  else
    match probe.turnKind with
    | .fixerRepair _ _ =>
      .error (.neutralizationRefused "mutating fixer turn refused under strict read-only neutralization")
    | .readOnlyReview | .readOnlyVerify | .readOnlyDocument | .readOnlyLint | .readOnlyRca =>
      if probe.isResumedSession then
        .error (.neutralizationRefused "resumed session forbidden under disable_project_settings")
      else if probe.usesCheckoutOverlay then
        .error (.neutralizationRefused "brittle checkout overlays are forbidden")
      else if !probe.hasIsolatedEmptyCwd then
        .error (.neutralizationRefused "verified empty isolated cwd is required under disable_project_settings")
      else if probe.cwdInsideTargetRepo then
        .error (.neutralizationRefused "read-only neutralized turn cwd must be outside target repository")
      else if probe.ancestorHasWorkspaceMarker || !probe.detectedAncestorMarkers.isEmpty then
        .error (.neutralizationRefused "ancestor directory contains workspace steering marker (.git/AGENTS.md/GEMINI.md/.agents/.agent/_agents/_agent)")
      else if probe.hasNonAllowlistedFlag then
        .error (.neutralizationRefused "non-allowlisted harness flag refused under disable_project_settings")
      else
        let rel := trimStr probe.targetWorktreeRel
        if rel.isEmpty || hasForbiddenControl rel false then
          .error (.neutralizationRefused "target worktree reference must be non-empty without control characters")
        else
          .ok ⟨.isolatedEmptyTempCwd rel probe.allowlistedFlags⟩

theorem decideAgentNeutralization_disable_rejects_unsafe
    (probe : RawAgentNeutralizationProbe)
    (hDis : probe.disableProjectSettings = true)
    (hUnsafe :
      (∃ st fx, probe.turnKind = .fixerRepair st fx) ∨
      probe.isResumedSession = true ∨
      probe.usesCheckoutOverlay = true ∨
      probe.hasIsolatedEmptyCwd = false ∨
      probe.cwdInsideTargetRepo = true ∨
      probe.ancestorHasWorkspaceMarker = true ∨
      probe.detectedAncestorMarkers ≠ [] ∨
      probe.hasNonAllowlistedFlag = true ∨
      (trimStr probe.targetWorktreeRel).isEmpty = true ∨
      hasForbiddenControl (trimStr probe.targetWorktreeRel) false = true) :
    ∃ err, decideAgentNeutralization probe = .error err := by
  unfold decideAgentNeutralization
  simp only [hDis, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hTurn : probe.turnKind with
  | fixerRepair st fx =>
    exact ⟨_, rfl⟩
  | readOnlyReview | readOnlyVerify | readOnlyDocument | readOnlyLint | readOnlyRca =>
    by_cases h1 : probe.isResumedSession = true
    · exact ⟨_, by simp [h1]; rfl⟩
    · by_cases h2 : probe.usesCheckoutOverlay = true
      · exact ⟨_, by simp [h1, h2]; rfl⟩
      · by_cases h3 : probe.hasIsolatedEmptyCwd = false
        · exact ⟨_, by simp [h1, h2, h3]; rfl⟩
        · by_cases h4 : probe.cwdInsideTargetRepo = true
          · exact ⟨_, by simp [h1, h2, h3, h4]; rfl⟩
          · by_cases h5 : (probe.ancestorHasWorkspaceMarker || !probe.detectedAncestorMarkers.isEmpty) = true
            · exact ⟨_, by simp [h1, h2, h3, h4, h5]; rfl⟩
            · by_cases h6 : probe.hasNonAllowlistedFlag = true
              · exact ⟨_, by simp [h1, h2, h3, h4, h5, h6]; rfl⟩
              · rcases hUnsafe with ⟨st, fx, hFix⟩ | hU | hU | hU | hU | hU | hU | hU | hU | hU
                · rw [hTurn] at hFix; cases hFix
                · exact absurd hU h1
                · exact absurd hU h2
                · exact absurd hU h3
                · exact absurd hU h4
                · exact absurd (by simp [hU]) h5
                · have hNe : (!probe.detectedAncestorMarkers.isEmpty) = true := by
                    cases hM : probe.detectedAncestorMarkers with
                    | nil => exact absurd hM hU
                    | cons _ _ => rfl
                  exact absurd (by simp [hNe]) h5
                · exact absurd hU h6
                · exact ⟨_, by simp [h1, h2, h3, h4, h5, h6, hU]; rfl⟩
                · exact ⟨_, by simp [h1, h2, h3, h4, h5, h6, hU]; rfl⟩

theorem decideAgentNeutralization_standard_rejects_flag
    (probe : RawAgentNeutralizationProbe)
    (hDis : probe.disableProjectSettings = false)
    (hFlag : probe.hasNonAllowlistedFlag = true) :
    decideAgentNeutralization probe =
      .error (.neutralizationRefused "non-allowlisted harness flag rejected") := by
  unfold decideAgentNeutralization
  simp [hDis, hFlag]

theorem decideAgentNeutralization_isolated_ok
    (probe : RawAgentNeutralizationProbe)
    (hDis : probe.disableProjectSettings = true)
    (hReadOnly : ∀ st fx, probe.turnKind ≠ .fixerRepair st fx)
    (hNoRes : probe.isResumedSession = false)
    (hNoOv : probe.usesCheckoutOverlay = false)
    (hIso : probe.hasIsolatedEmptyCwd = true)
    (hOut : probe.cwdInsideTargetRepo = false)
    (hNoAnc : probe.ancestorHasWorkspaceMarker = false)
    (hNoDet : probe.detectedAncestorMarkers = [])
    (hNoFlag : probe.hasNonAllowlistedFlag = false)
    (hRelNe : (trimStr probe.targetWorktreeRel).isEmpty = false)
    (hRelCtrl : hasForbiddenControl (trimStr probe.targetWorktreeRel) false = false) :
    ∃ dec, decideAgentNeutralization probe = .ok dec ∧
      dec.kind = .isolatedEmptyTempCwd (trimStr probe.targetWorktreeRel) probe.allowlistedFlags := by
  refine ⟨⟨.isolatedEmptyTempCwd (trimStr probe.targetWorktreeRel) probe.allowlistedFlags⟩, ?_, rfl⟩
  unfold decideAgentNeutralization
  cases hTurn : probe.turnKind with
  | fixerRepair st fx => exact absurd hTurn (hReadOnly st fx)
  | readOnlyReview | readOnlyVerify | readOnlyDocument | readOnlyLint | readOnlyRca =>
    simp [hDis, hNoRes, hNoOv, hIso, hOut, hNoAnc, hNoDet, hNoFlag, hRelNe, hRelCtrl]

theorem decideAgentNeutralization_standard_ok
    (probe : RawAgentNeutralizationProbe)
    (hDis : probe.disableProjectSettings = false)
    (hNoFlag : probe.hasNonAllowlistedFlag = false) :
    ∃ dec, decideAgentNeutralization probe = .ok dec ∧
      dec.kind = .standardWorktreeTurn probe.allowlistedFlags := by
  refine ⟨⟨.standardWorktreeTurn probe.allowlistedFlags⟩, ?_, rfl⟩
  unfold decideAgentNeutralization
  simp [hDis, hNoFlag]

namespace ReviewStepReport

def construct
    (policy : TrustedPolicySnapshot)
    (headSha : CommitSha)
    (reviewedPaths : List String)
    (allChangedPathsRaw : List String)
    (findings : List GateFinding) : Except DecodeError ReviewStepReport :=
  let normChanged := (allChangedPathsRaw.map trimStr).filter (fun p => !p.isEmpty)
  let normReviewed := (reviewedPaths.map trimStr).filter (fun p => !p.isEmpty)
  match NonEmptyList.ofList? normChanged with
  | none => .error (.emptyCollection "review.all_changed_paths")
  | some changedNel =>
    let reviewable := normChanged.filter fun p =>
      !policy.ignorePatterns.any (fun pat => pathMatchesGlob pat p)
    if hCov : reviewable.all (fun p => normReviewed.contains p) = true then
      .ok
        { headSha := headSha
          reviewedPaths := normReviewed
          allChangedPaths := changedNel
          trustedReviewablePaths := reviewable
          findings := findings
          coverageComplete := hCov }
    else
      let uncovered := reviewable.filter (fun p => !normReviewed.contains p)
      .error (.schemaViolation "review.reviewed_paths"
        s!"missing coverage for trusted reviewable paths: {String.intercalate ", " uncovered}")

theorem construct_rejects_empty_changed
    (policy : TrustedPolicySnapshot) (headSha : CommitSha)
    (reviewedPaths allChangedPathsRaw : List String) (findings : List GateFinding)
    (hEmpty : ((allChangedPathsRaw.map trimStr).filter (fun p => !p.isEmpty)) = []) :
    construct policy headSha reviewedPaths allChangedPathsRaw findings =
      .error (.emptyCollection "review.all_changed_paths") := by
  unfold construct
  simp [hEmpty, NonEmptyList.ofList?]

theorem construct_rejects_missing_coverage
    (policy : TrustedPolicySnapshot) (headSha : CommitSha)
    (reviewedPaths allChangedPathsRaw : List String) (findings : List GateFinding)
    (changedNel : NonEmptyList String)
    (hNonEmpty :
      NonEmptyList.ofList? ((allChangedPathsRaw.map trimStr).filter (fun p => !p.isEmpty)) =
        some changedNel)
    (hMissing :
      ((((allChangedPathsRaw.map trimStr).filter (fun p => !p.isEmpty)).filter
        (fun p => !policy.ignorePatterns.any (fun pat => pathMatchesGlob pat p))).all
        (fun p => ((reviewedPaths.map trimStr).filter (fun q => !q.isEmpty)).contains p)) = false) :
    ∃ detail, construct policy headSha reviewedPaths allChangedPathsRaw findings =
      .error (.schemaViolation "review.reviewed_paths" detail) := by
  unfold construct
  dsimp only
  rw [hNonEmpty]
  simp only [hMissing, Bool.false_eq_true, ↓reduceDIte]
  exact ⟨_, rfl⟩

theorem construct_ok_fields
    (policy : TrustedPolicySnapshot) (headSha : CommitSha)
    (reviewedPaths allChangedPathsRaw : List String) (findings : List GateFinding)
    (r : ReviewStepReport)
    (hOk : construct policy headSha reviewedPaths allChangedPathsRaw findings = .ok r) :
    r.headSha = headSha ∧
    r.findings = findings ∧
    r.trustedReviewablePaths.all (fun p => r.reviewedPaths.contains p) = true := by
  unfold construct at hOk
  dsimp only at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · rename_i hCov
      cases hOk
      exact ⟨rfl, rfl, hCov⟩
    · cases hOk

end ReviewStepReport

end

end VandVCore
