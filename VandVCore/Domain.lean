module

public import VandVCore.Types

namespace VandVCore

@[expose] public section

structure OccurrenceKey where
  changes : NonEmptyList ChangeId
  deriving DecidableEq

namespace OccurrenceKey

instance : Repr OccurrenceKey where
  reprPrec k _ := s!"OccurrenceKey({repr (k.changes.toList.map (·.value))})"

def normalize (raw : NonEmptyList ChangeId) : OccurrenceKey :=
  let sorted := raw.toList.mergeSort (fun a b => a.value <= b.value)
  let dedup := sorted.eraseDups
  match dedup with
  | [] => ⟨NonEmptyList.singleton raw.head⟩
  | h :: t => ⟨⟨h, t⟩⟩

def contains (k : OccurrenceKey) (cid : ChangeId) : Bool :=
  k.changes.contains cid

def render (k : OccurrenceKey) : String :=
  String.intercalate "," (k.changes.toList.map (·.value))

end OccurrenceKey

inductive SDLCStage where
  | intent
  | spec
  | design
  | code
  | check
  | instruction
  deriving @[expose] Repr, @[expose] DecidableEq

namespace SDLCStage

def wireName : SDLCStage → String
  | .intent => "intent"
  | .spec => "spec"
  | .design => "design"
  | .code => "code"
  | .check => "check"
  | .instruction => "instruction"

def parse : String → Except DecodeError SDLCStage
  | "intent" => .ok .intent
  | "spec" => .ok .spec
  | "design" => .ok .design
  | "code" => .ok .code
  | "check" => .ok .check
  | "instruction" => .ok .instruction
  | other => .error (.schemaViolation "sdlc_stage" s!"unknown SDLC stage: {other}")

theorem parse_wireName (s : SDLCStage) : parse s.wireName = .ok s := by
  cases s <;> rfl

end SDLCStage

structure RootCause where
  private mk ::
  stage : SDLCStage
  summary : String
  valid : !summary.isEmpty && trimStr summary == summary && !hasForbiddenControl summary true = true

theorem RootCause.ext {a b : RootCause} (hStage : a.stage = b.stage) (hSummary : a.summary = b.summary) :
    a = b := by
  cases a; cases b; cases hStage; cases hSummary; rfl

instance : DecidableEq RootCause := fun a b =>
  if h1 : a.stage = b.stage then
    if h2 : a.summary = b.summary then
      isTrue (RootCause.ext h1 h2)
    else isFalse (fun hab => h2 (congrArg RootCause.summary hab))
  else isFalse (fun hab => h1 (congrArg RootCause.stage hab))

namespace RootCause

instance : Repr RootCause where
  reprPrec r _ := s!"RootCause({repr r.stage}, {repr r.summary})"

end RootCause

inductive Pass1AutoEditKind where
  | documentFactualDefect
  | lintFactualDefect
  | deterministicMechanicalFormat
  deriving @[expose] Repr, @[expose] DecidableEq

def Pass1AutoEditKind.emitsConfirmedDefect : Pass1AutoEditKind → Bool
  | .documentFactualDefect => true
  | .lintFactualDefect => true
  | .deterministicMechanicalFormat => false

structure ChangeRecord where
  changeId : ChangeId
  repo : RepoId
  intent : NonVacuousIntent
  authorsAndFixers : NonEmptyList ActorId
  deriving DecidableEq

namespace ChangeRecord

instance : Repr ChangeRecord where
  reprPrec c _ := s!"ChangeRecord(id={repr c.changeId}, repo={repr c.repo})"

end ChangeRecord

structure ConfirmedDefectFinding where
  findingId : FindingId
  runId : RunId
  source : DefectSource
  attributedChanges : OccurrenceKey
  rootCauses : NonEmptyList RootCause
  contentKey : String
  description : String
  repairIntroduced : Bool
  deriving DecidableEq

namespace ConfirmedDefectFinding

instance : Repr ConfirmedDefectFinding where
  reprPrec f _ :=
    s!"ConfirmedDefectFinding(id={repr f.findingId}, source={f.source.render}, repairIntroduced={f.repairIntroduced})"

end ConfirmedDefectFinding

inductive GateFinding where
  | confirmedDefect (finding : ConfirmedDefectFinding)
  | refutedFalsePositive (findingId : FindingId) (runId : RunId) (description : String)
      (ruleFixTarget : Option RepoId)
  | nonBlockingObservation (findingId : FindingId) (runId : RunId) (note : String)
  | infrastructureFlake (findingId : FindingId) (runId : RunId) (flakeSource : String)
      (description : String)
  deriving DecidableEq

namespace GateFinding

instance : Repr GateFinding where
  reprPrec
    | .confirmedDefect f, _ => s!"GateFinding.confirmedDefect({repr f})"
    | .refutedFalsePositive id _ d _, _ => s!"GateFinding.refutedFalsePositive({repr id}, {repr d})"
    | .nonBlockingObservation id _ n, _ => s!"GateFinding.nonBlockingObservation({repr id}, {repr n})"
    | .infrastructureFlake id _ src _, _ => s!"GateFinding.infrastructureFlake({repr id}, {repr src})"

def isConfirmedDefect : GateFinding → Bool
  | .confirmedDefect _ => true
  | _ => false

end GateFinding

inductive VerifyClaimStatus where
  | pass (liveEvidence : String)
  | fail (liveEvidence : String)
  | machineChecked (evidence : String)
  | argued (evidence : String)
  | assumed (reason : String)
  | openClaim (reason : String) (trackedBy : Option VerifiedBlobPath)
  deriving DecidableEq

namespace VerifyClaimStatus

instance : Repr VerifyClaimStatus where
  reprPrec
    | .pass e, _ => s!"VerifyClaimStatus.pass({repr e})"
    | .fail e, _ => s!"VerifyClaimStatus.fail({repr e})"
    | .machineChecked e, _ => s!"VerifyClaimStatus.machineChecked({repr e})"
    | .argued e, _ => s!"VerifyClaimStatus.argued({repr e})"
    | .assumed r, _ => s!"VerifyClaimStatus.assumed({repr r})"
    | .openClaim r t, _ => s!"VerifyClaimStatus.openClaim({repr r}, {repr t})"

def isLivePassOrFail : VerifyClaimStatus → Bool
  | .pass _ | .fail _ => true
  | _ => false

def isFail : VerifyClaimStatus → Bool
  | .fail _ => true
  | _ => false

def isUntrackedOpen : VerifyClaimStatus → Bool
  | .openClaim _ none => true
  | _ => false

def isPrimaryEvidence : VerifyClaimStatus → Bool
  | .pass _ | .machineChecked _ | .argued _ => true
  | .fail _ | .assumed _ | .openClaim _ _ => false

end VerifyClaimStatus

inductive VerifyVerdict where
  | go (claims : NonEmptyList VerifyClaimStatus)
      (hasPrimaryEvidence : claims.any VerifyClaimStatus.isPrimaryEvidence = true)
  | noGo (claims : List VerifyClaimStatus)
  | inconclusive (reason : String)
  | noSurface (claims : List VerifyClaimStatus)
  deriving DecidableEq

namespace VerifyVerdict

instance : Repr VerifyVerdict where
  reprPrec
    | .go claims _, _ => s!"VerifyVerdict.go({repr claims.toList})"
    | .noGo claims, _ => s!"VerifyVerdict.noGo({repr claims})"
    | .inconclusive r, _ => s!"VerifyVerdict.inconclusive({repr r})"
    | .noSurface claims, _ => s!"VerifyVerdict.noSurface({repr claims})"

def mkGo (claims : NonEmptyList VerifyClaimStatus) : Except DecodeError VerifyVerdict :=
  if h : claims.any VerifyClaimStatus.isPrimaryEvidence = true then
    .ok (.go claims h)
  else
    .error (.verifyVerdictClaimMismatch "go verdict requires at least one primary-evidence claim (pass, machineChecked, or argued)")

def claims : VerifyVerdict → List VerifyClaimStatus
  | .go cs _ => cs.toList
  | .noGo cs => cs
  | .inconclusive _ => []
  | .noSurface cs => cs

theorem mkGo_rejects_without_primary (cs : NonEmptyList VerifyClaimStatus)
    (hNoPrimary : cs.any VerifyClaimStatus.isPrimaryEvidence = false) :
    mkGo cs = .error (.verifyVerdictClaimMismatch "go verdict requires at least one primary-evidence claim (pass, machineChecked, or argued)") := by
  unfold mkGo
  simp [hNoPrimary]

end VerifyVerdict

inductive EliminationForm where
  | deletedSurface
  | unrepresentableType
  | intentSpecContract
  | formalProof
  | deterministicCheck
  | ownedVersionedContract
  | failClosedEdge
  deriving @[expose] Repr, @[expose] DecidableEq

namespace EliminationForm

def wireName : EliminationForm → String
  | .deletedSurface => "deleted-surface"
  | .unrepresentableType => "unrepresentable-type"
  | .intentSpecContract => "intent-spec-contract"
  | .formalProof => "formal-proof"
  | .deterministicCheck => "deterministic-check"
  | .ownedVersionedContract => "owned-versioned-contract"
  | .failClosedEdge => "fail-closed-edge"

def parse : String → Except DecodeError EliminationForm
  | "deleted-surface" => .ok .deletedSurface
  | "unrepresentable-type" => .ok .unrepresentableType
  | "intent-spec-contract" => .ok .intentSpecContract
  | "formal-proof" => .ok .formalProof
  | "deterministic-check" => .ok .deterministicCheck
  | "owned-versioned-contract" => .ok .ownedVersionedContract
  | "fail-closed-edge" => .ok .failClosedEdge
  | other => .error (.schemaViolation "elimination_form" s!"forbidden or unknown elimination form: {other}")

theorem parse_wireName (f : EliminationForm) : parse f.wireName = .ok f := by
  cases f <;> rfl

end EliminationForm

inductive DeferralBound where
  | guardBloat
  | externalRealityLimit
  | proportionality
  | pendingCrossRepoLanding (trackingRef : TrackingRef)
  deriving DecidableEq

namespace DeferralBound

instance : Repr DeferralBound where
  reprPrec
    | .guardBloat, _ => "DeferralBound.guardBloat"
    | .externalRealityLimit, _ => "DeferralBound.externalRealityLimit"
    | .proportionality, _ => "DeferralBound.proportionality"
    | .pendingCrossRepoLanding r, _ => s!"DeferralBound.pendingCrossRepoLanding({repr r.value})"

end DeferralBound

inductive InstanceClosure where
  | fixedBeforeLanding
  | scopedShippedException (repo : RepoId) (approvedBy : PersistedAuthorityRecord)
      (rationale : NonVacuousRationale) (attributedChanges : OccurrenceKey)
  deriving DecidableEq

namespace InstanceClosure

instance : Repr InstanceClosure where
  reprPrec
    | .fixedBeforeLanding, _ => "InstanceClosure.fixedBeforeLanding"
    | .scopedShippedException repo byRec _ changes, _ =>
      s!"InstanceClosure.scopedShippedException(repo={repr repo}, by={repr byRec.actor}, changes={changes.render})"

def mkScopedShippedException
    (repo : RepoId)
    (owner : OwnerAuthorityProof)
    (rationale : NonVacuousRationale)
    (attributedChanges : OccurrenceKey)
    (changeAuthorsAndFixers : List ActorId) : Except DecodeError InstanceClosure :=
  match owner.validateForChangeAuthors repo changeAuthorsAndFixers with
  | .error err => .error err
  | .ok () => .ok (.scopedShippedException repo owner.toAuditRecord rationale attributedChanges)

def coversOccurrence (ic : InstanceClosure) (occ : OccurrenceKey) : Bool :=
  match ic with
  | .fixedBeforeLanding => true
  | .scopedShippedException _ _ _ covered => occ.changes.all (fun c => covered.contains c)

end InstanceClosure

inductive SystemicClosure where
  | eliminatedUpstream (source : DefectSource) (forms : NonEmptyList EliminationForm)
      (certifiedBy : PersistedAuthorityRecord) (landedCommit : CommitSha)
  | deferredWithinBounds (source : DefectSource) (bounds : NonEmptyList DeferralBound)
      (certifiedBy : PersistedAuthorityRecord)
  | ownerAcceptedRisk (source : DefectSource) (acceptedBy : PersistedAuthorityRecord)
      (rationale : NonVacuousRationale)
  deriving DecidableEq

namespace SystemicClosure

instance : Repr SystemicClosure where
  reprPrec
    | .eliminatedUpstream src _ _ sha, _ => s!"SystemicClosure.eliminatedUpstream({src.render}, {repr sha})"
    | .deferredWithinBounds src _ _, _ => s!"SystemicClosure.deferredWithinBounds({src.render})"
    | .ownerAcceptedRisk src acc _, _ => s!"SystemicClosure.ownerAcceptedRisk({src.render}, {repr acc.actor})"

def source : SystemicClosure → DefectSource
  | .eliminatedUpstream s _ _ _ => s
  | .deferredWithinBounds s _ _ => s
  | .ownerAcceptedRisk s _ _ => s

end SystemicClosure

inductive DeferralExpiryTrigger where
  | recurrenceOnDistinctChange (newOccurrence : OccurrenceKey)
  | repairIntroducedDefect (occurrence : OccurrenceKey)
  | chronicChurnBreach (unacknowledgedCount : Nat) (threshold : Nat)
  deriving DecidableEq

namespace DeferralExpiryTrigger

instance : Repr DeferralExpiryTrigger where
  reprPrec
    | .recurrenceOnDistinctChange o, _ => s!"DeferralExpiryTrigger.recurrence({o.render})"
    | .repairIntroducedDefect o, _ => s!"DeferralExpiryTrigger.repairIntroduced({o.render})"
    | .chronicChurnBreach n t, _ => s!"DeferralExpiryTrigger.chronicChurn({n}>={t})"

end DeferralExpiryTrigger

inductive SM1State where
  | defectDetected
  | eliminatedUpstream (forms : NonEmptyList EliminationForm) (certifiedBy : PersistedAuthorityRecord)
      (landedCommit : CommitSha)
  | eliminationFalsified (priorForms : NonEmptyList EliminationForm) (falsifyingOccurrence : OccurrenceKey)
  | deferredActive (bounds : NonEmptyList DeferralBound) (certifiedBy : PersistedAuthorityRecord)
      (originOccurrence : OccurrenceKey)
  | deferredExpired (priorBounds : NonEmptyList DeferralBound) (trigger : DeferralExpiryTrigger)
  | ownerAcceptedRisk (acceptedBy : PersistedAuthorityRecord) (rationale : NonVacuousRationale)
  | reopenedByOwner (priorAcceptedBy : PersistedAuthorityRecord) (reopenedBy : PersistedAuthorityRecord)
      (reopenRationale : NonVacuousRationale)
  deriving DecidableEq

namespace SM1State

instance : Repr SM1State where
  reprPrec
    | .defectDetected, _ => "SM1State.defectDetected"
    | .eliminatedUpstream _ _ sha, _ => s!"SM1State.eliminatedUpstream(sha={repr sha})"
    | .eliminationFalsified _ o, _ => s!"SM1State.eliminationFalsified(by={o.render})"
    | .deferredActive _ _ o, _ => s!"SM1State.deferredActive(origin={o.render})"
    | .deferredExpired _ tr, _ => s!"SM1State.deferredExpired({repr tr})"
    | .ownerAcceptedRisk acc _, _ => s!"SM1State.ownerAcceptedRisk(by={repr acc.actor})"
    | .reopenedByOwner _ byRec _, _ => s!"SM1State.reopenedByOwner(by={repr byRec.actor})"

def isReservedOwnerState : SM1State → Bool
  | .deferredExpired _ _ | .eliminationFalsified _ _ | .reopenedByOwner _ _ _ => true
  | .defectDetected | .eliminatedUpstream _ _ _ | .deferredActive _ _ _ | .ownerAcceptedRisk _ _ => false

def isStandingValidForLanding : SM1State → Bool
  | .eliminatedUpstream _ _ _ | .deferredActive _ _ _ | .ownerAcceptedRisk _ _ => true
  | _ => false

end SM1State

structure ChurnWatermark where
  source : DefectSource
  acknowledgedCount : Nat
  acknowledgedBy : PersistedAuthorityRecord
  rationale : NonVacuousRationale
  deriving DecidableEq

namespace ChurnWatermark

instance : Repr ChurnWatermark where
  reprPrec w _ := s!"ChurnWatermark(count={w.acknowledgedCount}, by={repr w.acknowledgedBy.actor})"

end ChurnWatermark

structure SM1Record where
  source : DefectSource
  state : SM1State
  seenOccurrences : NonEmptyList OccurrenceKey
  repairIntroducedCount : Nat
  watermark : Option ChurnWatermark
  churnThreshold : Nat
  thresholdValid : churnThreshold >= 2
  deriving DecidableEq

namespace SM1Record

instance : Repr SM1Record where
  reprPrec r _ :=
    s!"SM1Record(source={r.source.render}, state={repr r.state}, occs={r.seenOccurrences.length})"

def totalDistinctOccurrences (r : SM1Record) : Nat :=
  r.seenOccurrences.length + r.repairIntroducedCount

def unacknowledgedChurn (r : SM1Record) : Nat :=
  let wm := match r.watermark with | some w => w.acknowledgedCount | none => 0
  r.totalDistinctOccurrences - wm

def isChronicChurnActive (r : SM1Record) : Bool :=
  match r.state with
  | .ownerAcceptedRisk _ _ => false
  | _ => r.unacknowledgedChurn >= r.churnThreshold

def hasRecurred (r : SM1Record) : Bool :=
  r.totalDistinctOccurrences >= 2

def requiresOwnerResolution (r : SM1Record) : Bool :=
  r.state.isReservedOwnerState ||
  r.isChronicChurnActive ||
  (match r.state with | .defectDetected => r.hasRecurred | _ => false)

end SM1Record

structure ChangeDefect where
  defectId : DefectId
  source : DefectSource
  attributedChanges : OccurrenceKey
  rootCauses : NonEmptyList RootCause
  contentKey : String
  description : String
  repairIntroduced : Bool
  detectedAtHead : CommitSha
  instanceClosure : Option InstanceClosure
  systemicClosure : Option SystemicClosure
  deriving DecidableEq

namespace ChangeDefect

instance : Repr ChangeDefect where
  reprPrec d _ := s!"ChangeDefect(id={repr d.defectId}, source={d.source.render}, detectedAt={repr d.detectedAtHead})"

def isClosed (d : ChangeDefect) : Bool :=
  d.instanceClosure.isSome && d.systemicClosure.isSome

end ChangeDefect

structure GateEscape where
  escapeId : DefectId
  repo : RepoId
  originChangeSetId : ChangeSetId
  attributedChanges : OccurrenceKey
  source : DefectSource
  description : String
  deriving DecidableEq

namespace GateEscape

instance : Repr GateEscape where
  reprPrec e _ :=
    s!"GateEscape(id={repr e.escapeId}, repo={repr e.repo}, source={e.source.render}, changes={e.attributedChanges.render})"

end GateEscape

inductive CheckStep where
  | rebase
  | review
  | document
  | verify
  | lint
  deriving @[expose] Repr, @[expose] DecidableEq

namespace CheckStep

def rank : CheckStep → Nat
  | .rebase => 0
  | .review => 1
  | .document => 2
  | .verify => 3
  | .lint => 4

def allCore : List CheckStep :=
  [.rebase, .review, .document, .verify, .lint]

end CheckStep

def normalizeCheckSteps (steps : List CheckStep) : List CheckStep :=
  (steps.mergeSort (fun a b => a.rank <= b.rank)).eraseDups

inductive TerminalOutcomeKind where
  | cleanPass (publishedHead : CommitSha) (prRef : Option PullRequestRef)
  | passedWithClosure (publishedHead : CommitSha) (prRef : Option PullRequestRef) (withOverride : Bool)
  | aborted (reason : String) (heldHead : CommitSha)
  deriving DecidableEq

namespace TerminalOutcomeKind

instance : Repr TerminalOutcomeKind where
  reprPrec
    | .cleanPass h pr, _ => s!"TerminalOutcomeKind.cleanPass({repr h}, {repr pr})"
    | .passedWithClosure h pr ov, _ => s!"TerminalOutcomeKind.passedWithClosure({repr h}, {repr pr}, override={ov})"
    | .aborted r h, _ => s!"TerminalOutcomeKind.aborted({repr r}, {repr h})"

def headSha : TerminalOutcomeKind → CommitSha
  | .cleanPass h _ => h
  | .passedWithClosure h _ _ => h
  | .aborted _ h => h

def isPublishedPass : TerminalOutcomeKind → Bool
  | .cleanPass _ _ | .passedWithClosure _ _ _ => true
  | .aborted _ _ => false

end TerminalOutcomeKind

inductive ParkingReason where
  | deferredExpired (source : DefectSource)
  | eliminationFalsified (source : DefectSource)
  | reopenedByOwner (source : DefectSource)
  | chronicChurn (source : DefectSource)
  | recurrenceOwnerResolution (source : DefectSource)
  | scopedShippedExceptionApproval (defectId : DefectId)
  | ownerAcceptedRiskApproval (source : DefectSource)
  | missingTwoPartClosure (defectId : DefectId)
  | boundedEffortExhausted (step : CheckStep)
  | autoFixBudgetExhausted (step : CheckStep)
  | externalFixRequired (step : CheckStep) (detail : String)
  | protectedPathModified (paths : NonEmptyList String)
  | cleanVerifyNoSurface (reason : String)
  | verifyInconclusive (reason : String)
  | verifyUntrackedOpenClaim (reason : String)
  | checkerProtocolViolation (step : CheckStep) (detail : String)
  | unresolvedInfrastructureFlake (step : CheckStep) (source : String)
  | forgeCIBlocking (detail : String)
  | pushSafetyBlocked (detail : String)
  deriving DecidableEq

namespace ParkingReason

instance : Repr ParkingReason where
  reprPrec
    | .deferredExpired s, _ => s!"ParkingReason.deferredExpired({s.render})"
    | .eliminationFalsified s, _ => s!"ParkingReason.eliminationFalsified({s.render})"
    | .reopenedByOwner s, _ => s!"ParkingReason.reopenedByOwner({s.render})"
    | .chronicChurn s, _ => s!"ParkingReason.chronicChurn({s.render})"
    | .recurrenceOwnerResolution s, _ => s!"ParkingReason.recurrenceOwnerResolution({s.render})"
    | .scopedShippedExceptionApproval d, _ => s!"ParkingReason.scopedShippedExceptionApproval({repr d})"
    | .ownerAcceptedRiskApproval s, _ => s!"ParkingReason.ownerAcceptedRiskApproval({s.render})"
    | .missingTwoPartClosure d, _ => s!"ParkingReason.missingTwoPartClosure({repr d})"
    | .boundedEffortExhausted st, _ => s!"ParkingReason.boundedEffortExhausted({repr st})"
    | .autoFixBudgetExhausted st, _ => s!"ParkingReason.autoFixBudgetExhausted({repr st})"
    | .externalFixRequired st d, _ => s!"ParkingReason.externalFixRequired({repr st}, {repr d})"
    | .protectedPathModified ps, _ => s!"ParkingReason.protectedPathModified({repr ps.toList})"
    | .cleanVerifyNoSurface r, _ => s!"ParkingReason.cleanVerifyNoSurface({repr r})"
    | .verifyInconclusive r, _ => s!"ParkingReason.verifyInconclusive({repr r})"
    | .verifyUntrackedOpenClaim r, _ => s!"ParkingReason.verifyUntrackedOpenClaim({repr r})"
    | .checkerProtocolViolation st d, _ => s!"ParkingReason.checkerProtocolViolation({repr st}, {repr d})"
    | .unresolvedInfrastructureFlake st s, _ => s!"ParkingReason.unresolvedInfrastructureFlake({repr st}, {repr s})"
    | .forgeCIBlocking d, _ => s!"ParkingReason.forgeCIBlocking({repr d})"
    | .pushSafetyBlocked d, _ => s!"ParkingReason.pushSafetyBlocked({repr d})"

def isHardReservedOwnerTrigger : ParkingReason → Bool
  | .deferredExpired _
  | .eliminationFalsified _
  | .reopenedByOwner _
  | .chronicChurn _
  | .scopedShippedExceptionApproval _
  | .ownerAcceptedRiskApproval _ => true
  | _ => false

end ParkingReason

inductive ParkedResumeTarget where
  | clearVerifyNoSurface (headSha : CommitSha) (pendingRecheck : List CheckStep)
  | resumeWorktreePrepare (submittedHead : CommitSha)
  | resumeTwoPartClosure (headSha : CommitSha) (pendingRecheck : List CheckStep)
  | resumeSweepStep (step : CheckStep) (headSha : CommitSha) (pendingRecheck : List CheckStep)
  | resumePublish (headSha : CommitSha)
  | resumeCI (headSha : CommitSha) (prRef : PullRequestRef)
  | resumeCleanup (outcome : TerminalOutcomeKind)
  deriving DecidableEq

namespace ParkedResumeTarget

instance : Repr ParkedResumeTarget where
  reprPrec
    | .clearVerifyNoSurface sha rem, _ => s!"ParkedResumeTarget.clearVerifyNoSurface({repr sha}, {repr rem})"
    | .resumeWorktreePrepare sha, _ => s!"ParkedResumeTarget.resumeWorktreePrepare({repr sha})"
    | .resumeTwoPartClosure sha rem, _ => s!"ParkedResumeTarget.resumeTwoPartClosure({repr sha}, {repr rem})"
    | .resumeSweepStep st sha rem, _ => s!"ParkedResumeTarget.resumeSweepStep({repr st}, {repr sha}, {repr rem})"
    | .resumePublish sha, _ => s!"ParkedResumeTarget.resumePublish({repr sha})"
    | .resumeCI sha pr, _ => s!"ParkedResumeTarget.resumeCI({repr sha}, {repr pr})"
    | .resumeCleanup out, _ => s!"ParkedResumeTarget.resumeCleanup({repr out})"

end ParkedResumeTarget

end

public section

namespace RootCause

def construct (stage : SDLCStage) (rawSummary : String) : Except DecodeError RootCause :=
  let t := trimStr rawSummary
  if h : (!t.isEmpty && trimStr t == t && !hasForbiddenControl t true) = true then
    .ok ⟨stage, t, h⟩
  else
    .error (.emptyValue "root_cause.summary")

theorem construct_ok_of_valid (stage : SDLCStage) (rawSummary : String)
    (h : (!(trimStr rawSummary).isEmpty && trimStr (trimStr rawSummary) == trimStr rawSummary &&
      !hasForbiddenControl (trimStr rawSummary) true) = true) :
    ∃ r, construct stage rawSummary = .ok r ∧ r.stage = stage ∧ r.summary = trimStr rawSummary := by
  refine ⟨⟨stage, trimStr rawSummary, h⟩, ?_, rfl, rfl⟩
  unfold construct
  simp only [h, ↓reduceDIte]

end RootCause

end

end VandVCore
