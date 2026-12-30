module

public import VandVCore.Types

namespace VandVCore

@[expose] public section

def charListLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if a.toNat == b.toNat then charListLt as bs
    else false

def changeIdLt (a b : ChangeId) : Bool :=
  charListLt a.value.toList b.value.toList

def insertSortedUniqueChange (x : ChangeId) : List ChangeId → List ChangeId
  | [] => [x]
  | y :: ys =>
    if changeIdLt x y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSortedUniqueChange x ys

def isStrictlySortedChanges : List ChangeId → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => changeIdLt x y && isStrictlySortedChanges (y :: rest)

def sortUniqueChanges (xs : List ChangeId) : List ChangeId :=
  xs.foldl (fun acc x => insertSortedUniqueChange x acc) []

def normalizeChangeList (raw : NonEmptyList ChangeId) : NonEmptyList ChangeId :=
  match sortUniqueChanges raw.toList with
  | [] => NonEmptyList.singleton raw.head
  | h :: t => ⟨h, t⟩

structure OccurrenceKey where
  private mk ::
  changes : NonEmptyList ChangeId
  canonical : isStrictlySortedChanges changes.toList = true

theorem OccurrenceKey.ext {a b : OccurrenceKey} (h : a.changes = b.changes) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq OccurrenceKey := fun a b =>
  if h : a.changes = b.changes then isTrue (OccurrenceKey.ext h)
  else isFalse (fun hab => h (congrArg OccurrenceKey.changes hab))

namespace OccurrenceKey

instance : Repr OccurrenceKey where
  reprPrec k _ := s!"OccurrenceKey({repr (k.changes.toList.map (·.value))})"

def toList (k : OccurrenceKey) : List ChangeId :=
  k.changes.toList

def length (k : OccurrenceKey) : Nat :=
  k.changes.length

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
  CheckStep.allCore.filter (fun s => steps.contains s)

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

def isAuthorResweepable : ParkingReason → Bool
  | .autoFixBudgetExhausted _
  | .boundedEffortExhausted _ => true
  | _ => false

theorem isAuthorResweepable_disjoint_hardReserved (r : ParkingReason) :
    r.isAuthorResweepable = true → r.isHardReservedOwnerTrigger = false := by
  cases r <;> simp [isAuthorResweepable, isHardReservedOwnerTrigger]

end ParkingReason

inductive ParkedResumeTarget where
  | clearVerifyNoSurface (headSha : CommitSha) (pendingRecheck : List CheckStep)
  | resumeWorktreePrepare (submittedHead : CommitSha)
  | resumeResweepPrepare (parkedHead : CommitSha) (targetHead : CommitSha)
      (pendingRecheck : List CheckStep) (repairStep : CheckStep)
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
    | .resumeResweepPrepare ph th rem st, _ =>
      s!"ParkedResumeTarget.resumeResweepPrepare(parked={repr ph}, target={repr th}, recheck={repr rem}, step={repr st})"
    | .resumeTwoPartClosure sha rem, _ => s!"ParkedResumeTarget.resumeTwoPartClosure({repr sha}, {repr rem})"
    | .resumeSweepStep st sha rem, _ => s!"ParkedResumeTarget.resumeSweepStep({repr st}, {repr sha}, {repr rem})"
    | .resumePublish sha, _ => s!"ParkedResumeTarget.resumePublish({repr sha})"
    | .resumeCI sha pr, _ => s!"ParkedResumeTarget.resumeCI({repr sha}, {repr pr})"
    | .resumeCleanup out, _ => s!"ParkedResumeTarget.resumeCleanup({repr out})"

end ParkedResumeTarget

end

public section

private theorem charListLt_irrefl : ∀ xs : List Char, charListLt xs xs = false
  | [] => rfl
  | c :: cs => by
    unfold charListLt
    have hNotLt : ¬ c.toNat < c.toNat := by omega
    simp [hNotLt, charListLt_irrefl cs]

private theorem charListLt_trans :
    ∀ {xs ys zs : List Char},
      charListLt xs ys = true → charListLt ys zs = true → charListLt xs zs = true
  | [], [], _, h1, _ => by simp [charListLt] at h1
  | [], _ :: _, [], _, h2 => by simp [charListLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [charListLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [charListLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    unfold charListLt at h1 h2 ⊢
    by_cases hab : a.toNat < b.toNat
    · by_cases hbc : b.toNat < c.toNat
      · have hac : a.toNat < c.toNat := by omega
        simp [hac]
      · simp only [hbc, ↓reduceIte] at h2
        by_cases hbeq : b.toNat == c.toNat
        · have hbe : b.toNat = c.toNat := eq_of_beq hbeq
          have hac : a.toNat < c.toNat := by omega
          simp [hac]
        · simp [hbeq] at h2
    · simp only [hab, ↓reduceIte] at h1
      by_cases haeq : a.toNat == b.toNat
      · simp only [haeq, ↓reduceIte] at h1
        have hae : a.toNat = b.toNat := eq_of_beq haeq
        by_cases hbc : b.toNat < c.toNat
        · have hac : a.toNat < c.toNat := by omega
          simp [hac]
        · simp only [hbc, ↓reduceIte] at h2
          by_cases hbeq : b.toNat == c.toNat
          · simp only [hbeq, ↓reduceIte] at h2
            have hbe : b.toNat = c.toNat := eq_of_beq hbeq
            have hNotAc : ¬ a.toNat < c.toNat := by omega
            have haec : (a.toNat == c.toNat) = true := beq_iff_eq.mpr (by omega)
            simp [hNotAc, haec, charListLt_trans h1 h2]
          · simp [hbeq] at h2
      · simp [haeq] at h1

private theorem charListLt_trichotomy :
    ∀ {xs ys : List Char},
      charListLt xs ys = false → xs ≠ ys → charListLt ys xs = true
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, h, _ => by simp [charListLt] at h
  | _ :: _, [], _, _ => rfl
  | a :: as, b :: bs, h, hne => by
    unfold charListLt at h ⊢
    by_cases hab : a.toNat < b.toNat
    · simp [hab] at h
    · simp only [hab, ↓reduceIte] at h
      by_cases haeq : a.toNat == b.toNat
      · simp only [haeq, ↓reduceIte] at h
        have hae : a.toNat = b.toNat := eq_of_beq haeq
        have hac : a = b := Char.ext (UInt32.toNat_inj.mp hae)
        subst hac
        have htailNe : as ≠ bs := fun hEq => hne (by rw [hEq])
        have hNotLt : ¬ a.toNat < a.toNat := by omega
        simp [hNotLt, charListLt_trichotomy h htailNe]
      · have hneVal : a.toNat ≠ b.toNat := fun he => haeq (beq_iff_eq.mpr he)
        have hba : b.toNat < a.toNat := by omega
        simp [hba]

private theorem changeIdLt_irrefl (a : ChangeId) : changeIdLt a a = false :=
  charListLt_irrefl a.value.toList

private theorem changeIdLt_trans {a b c : ChangeId}
    (h1 : changeIdLt a b = true) (h2 : changeIdLt b c = true) : changeIdLt a c = true :=
  charListLt_trans h1 h2

private theorem changeIdLt_trichotomy {a b : ChangeId}
    (h : changeIdLt a b = false) (hne : a ≠ b) : changeIdLt b a = true := by
  apply charListLt_trichotomy h
  intro hListEq
  apply hne
  apply ChangeId.ext
  have hStrEq : String.ofList a.value.toList = String.ofList b.value.toList :=
    congrArg String.ofList hListEq
  simpa [String.ofList_toList] using hStrEq

private theorem insertSortedUniqueChange_nonempty (x : ChangeId) (ys : List ChangeId) :
    insertSortedUniqueChange x ys ≠ [] := by
  cases ys with
  | nil => simp [insertSortedUniqueChange]
  | cons y rest =>
    unfold insertSortedUniqueChange
    split
    · simp
    · split <;> simp

private theorem insertSortedUniqueChange_sorted (x : ChangeId) :
    ∀ ys : List ChangeId,
      isStrictlySortedChanges ys = true →
      isStrictlySortedChanges (insertSortedUniqueChange x ys) = true
  | [], _ => rfl
  | y :: ys, hSorted => by
    unfold insertSortedUniqueChange
    by_cases hlt : changeIdLt x y = true
    · simp only [hlt, ↓reduceIte]
      change (changeIdLt x y && isStrictlySortedChanges (y :: ys)) = true
      rw [hlt, hSorted]
      rfl
    · have hltF : changeIdLt x y = false := by
        cases h : changeIdLt x y
        · rfl
        · exact absurd h hlt
      simp only [hltF, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (x == y) = true
      · simp only [heq, ↓reduceIte]
        exact hSorted
      · have hne : x ≠ y := fun h => heq (by simp [h])
        have hyx : changeIdLt y x = true := changeIdLt_trichotomy hltF hne
        simp only [heq, Bool.false_eq_true, ↓reduceIte]
        cases ys with
        | nil =>
          simp [insertSortedUniqueChange, isStrictlySortedChanges, hyx]
        | cons z zs =>
          simp only [isStrictlySortedChanges, Bool.and_eq_true] at hSorted
          have hRec := insertSortedUniqueChange_sorted x (z :: zs) hSorted.2
          unfold insertSortedUniqueChange at hRec ⊢
          by_cases hxz : changeIdLt x z = true
          · simp only [hxz, ↓reduceIte] at hRec ⊢
            change (changeIdLt y x && isStrictlySortedChanges (x :: z :: zs)) = true
            rw [hyx, hRec]
            rfl
          · have hxzF : changeIdLt x z = false := by
              cases h : changeIdLt x z
              · rfl
              · exact absurd h hxz
            simp only [hxzF, Bool.false_eq_true, ↓reduceIte] at hRec ⊢
            by_cases hxeqz : (x == z) = true
            · simp only [hxeqz, ↓reduceIte] at hRec ⊢
              change (changeIdLt y z && isStrictlySortedChanges (z :: zs)) = true
              rw [hSorted.1, hRec]
              rfl
            · simp only [hxeqz, Bool.false_eq_true, ↓reduceIte] at hRec ⊢
              change (changeIdLt y z && isStrictlySortedChanges (z :: insertSortedUniqueChange x zs)) = true
              rw [hSorted.1, hRec]
              rfl

private theorem insertSortedUniqueChange_mem_iff (x c : ChangeId) :
    ∀ ys : List ChangeId,
      c ∈ insertSortedUniqueChange x ys ↔ c = x ∨ c ∈ ys
  | [] => by simp [insertSortedUniqueChange]
  | y :: ys => by
    unfold insertSortedUniqueChange
    by_cases hlt : changeIdLt x y = true
    · simp [hlt]
    · have hltF : changeIdLt x y = false := by
        cases h : changeIdLt x y
        · rfl
        · exact absurd h hlt
      simp only [hltF, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (x == y) = true
      · have hxy : x = y := eq_of_beq heq
        subst hxy
        simp
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rw [insertSortedUniqueChange_mem_iff x c ys]
        constructor
        · intro h
          rcases h with rfl | rfl | hmem
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)
        · intro h
          rcases h with rfl | rfl | hmem
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)

private theorem foldl_insertSortedUnique_props :
    ∀ (xs acc : List ChangeId),
      isStrictlySortedChanges acc = true →
      isStrictlySortedChanges (xs.foldl (fun a x => insertSortedUniqueChange x a) acc) = true ∧
      (∀ c, c ∈ xs.foldl (fun a x => insertSortedUniqueChange x a) acc ↔ c ∈ xs ∨ c ∈ acc) ∧
      ((xs ≠ [] ∨ acc ≠ []) → xs.foldl (fun a x => insertSortedUniqueChange x a) acc ≠ [])
  | [], acc, hAcc => by
    refine ⟨hAcc, ?_, ?_⟩
    · intro c; simp
    · intro hNe
      rcases hNe with h1 | h2
      · exact absurd rfl h1
      · exact h2
  | x :: xs, acc, hAcc => by
    have hNext := insertSortedUniqueChange_sorted x acc hAcc
    have hNextNe := insertSortedUniqueChange_nonempty x acc
    obtain ⟨hS, hMem, hNe⟩ := foldl_insertSortedUnique_props xs (insertSortedUniqueChange x acc) hNext
    refine ⟨hS, ?_, ?_⟩
    · intro c
      simp only [List.foldl_cons]
      rw [hMem c, insertSortedUniqueChange_mem_iff x c acc]
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with hxs | rfl | hacc
        · exact Or.inl (Or.inr hxs)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hacc
      · intro h
        rcases h with (rfl | hxs) | hacc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxs
        · exact Or.inr (Or.inr hacc)
    · intro _
      simp only [List.foldl_cons]
      exact hNe (Or.inr hNextNe)

private theorem isStrictlySortedChanges_head_lt_mem :
    ∀ {x : ChangeId} {xs : List ChangeId},
      isStrictlySortedChanges (x :: xs) = true →
      ∀ c ∈ xs, changeIdLt x c = true
  | _, [], _, _, hc => by cases hc
  | x, y :: ys, hSorted, c, hc => by
    simp only [isStrictlySortedChanges, Bool.and_eq_true] at hSorted
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hTail
    · exact hSorted.1
    · exact changeIdLt_trans hSorted.1 (isStrictlySortedChanges_head_lt_mem hSorted.2 c hTail)

private theorem isStrictlySortedChanges_nodup :
    ∀ {xs : List ChangeId}, isStrictlySortedChanges xs = true → xs.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hSorted => by
    have hTailSorted : isStrictlySortedChanges xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [isStrictlySortedChanges, Bool.and_eq_true] at hSorted
        exact hSorted.2
    refine List.nodup_cons.mpr ⟨?_, isStrictlySortedChanges_nodup hTailSorted⟩
    intro hx
    have hlt := isStrictlySortedChanges_head_lt_mem hSorted x hx
    rw [changeIdLt_irrefl] at hlt
    cases hlt

private theorem isStrictlySortedChanges_ext :
    ∀ {xs ys : List ChangeId},
      isStrictlySortedChanges xs = true →
      isStrictlySortedChanges ys = true →
      (∀ c, c ∈ xs ↔ c ∈ ys) →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hMem => by
    have := (hMem y).mpr (List.mem_cons_self ..)
    cases this
  | x :: _, [], _, _, hMem => by
    have := (hMem x).mp (List.mem_cons_self ..)
    cases this
  | x :: xs, y :: ys, hXs, hYs, hMem => by
    have hxInY : x ∈ y :: ys := (hMem x).mp (List.mem_cons_self ..)
    have hyInX : y ∈ x :: xs := (hMem y).mpr (List.mem_cons_self ..)
    have hxy : x = y := by
      simp only [List.mem_cons] at hxInY hyInX
      rcases hxInY with rfl | hxTail
      · rfl
      · rcases hyInX with rfl | hyTail
        · rfl
        · have h1 := isStrictlySortedChanges_head_lt_mem hYs x hxTail
          have h2 := isStrictlySortedChanges_head_lt_mem hXs y hyTail
          have h3 := changeIdLt_trans h1 h2
          rw [changeIdLt_irrefl] at h3
          cases h3
    subst hxy
    have hXsTail : isStrictlySortedChanges xs = true := by
      cases xs with
      | nil => rfl
      | cons _ _ =>
        simp only [isStrictlySortedChanges, Bool.and_eq_true] at hXs
        exact hXs.2
    have hYsTail : isStrictlySortedChanges ys = true := by
      cases ys with
      | nil => rfl
      | cons _ _ =>
        simp only [isStrictlySortedChanges, Bool.and_eq_true] at hYs
        exact hYs.2
    have hTailMem : ∀ c, c ∈ xs ↔ c ∈ ys := by
      intro c
      have hc := hMem c
      simp only [List.mem_cons] at hc
      constructor
      · intro hcx
        have hne : c ≠ x := by
          intro hEq
          subst hEq
          have hlt := isStrictlySortedChanges_head_lt_mem hXs c hcx
          rw [changeIdLt_irrefl] at hlt
          cases hlt
        rcases hc.mp (Or.inr hcx) with rfl | hcy
        · exact absurd rfl hne
        · exact hcy
      · intro hcy
        have hne : c ≠ x := by
          intro hEq
          subst hEq
          have hlt := isStrictlySortedChanges_head_lt_mem hYs c hcy
          rw [changeIdLt_irrefl] at hlt
          cases hlt
        rcases hc.mpr (Or.inr hcy) with rfl | hcx
        · exact absurd rfl hne
        · exact hcx
    rw [isStrictlySortedChanges_ext hXsTail hYsTail hTailMem]

private theorem sortUniqueChanges_props (raw : NonEmptyList ChangeId) :
    isStrictlySortedChanges (normalizeChangeList raw).toList = true ∧
    (∀ c, c ∈ (normalizeChangeList raw).toList ↔ c ∈ raw.toList) := by
  obtain ⟨hS, hMem, hNe⟩ := foldl_insertSortedUnique_props raw.toList [] rfl
  have hRawNe : raw.toList ≠ [] := by
    simp [NonEmptyList.toList]
  have hSortNe : sortUniqueChanges raw.toList ≠ [] := hNe (Or.inl hRawNe)
  unfold normalizeChangeList
  cases hEq : sortUniqueChanges raw.toList with
  | nil => exact absurd hEq hSortNe
  | cons h t =>
    have hEq' : raw.toList.foldl (fun a x => insertSortedUniqueChange x a) [] = h :: t := hEq
    rw [hEq'] at hS hMem
    refine ⟨hS, ?_⟩
    intro c
    simpa [NonEmptyList.toList] using hMem c

private theorem nonEmptyList_ext_toList {α : Type} {a b : NonEmptyList α}
    (h : a.toList = b.toList) : a = b := by
  cases a with
  | mk ah atail =>
    cases b with
    | mk bh btail =>
      simp only [NonEmptyList.toList] at h
      have ⟨h1, h2⟩ := List.cons.inj h
      subst h1
      subst h2
      rfl

namespace OccurrenceKey

def normalize (raw : NonEmptyList ChangeId) : OccurrenceKey :=
  ⟨normalizeChangeList raw, (sortUniqueChanges_props raw).1⟩

def singleton (cid : ChangeId) : OccurrenceKey :=
  normalize (NonEmptyList.singleton cid)

theorem normalize_changes (raw : NonEmptyList ChangeId) :
    (normalize raw).changes = normalizeChangeList raw := by
  unfold normalize
  rfl

theorem singleton_changes (cid : ChangeId) :
    (singleton cid).changes = NonEmptyList.singleton cid := by
  unfold singleton normalize normalizeChangeList sortUniqueChanges
  rfl

theorem normalize_mem_iff (raw : NonEmptyList ChangeId) (cid : ChangeId) :
    cid ∈ (normalize raw).toList ↔ cid ∈ raw.toList :=
  (sortUniqueChanges_props raw).2 cid

theorem nodup (k : OccurrenceKey) : k.toList.Nodup :=
  isStrictlySortedChanges_nodup k.canonical

theorem normalize_eq_of_mem_iff (a b : NonEmptyList ChangeId)
    (h : ∀ c, c ∈ a.toList ↔ c ∈ b.toList) :
    normalize a = normalize b := by
  apply OccurrenceKey.ext
  apply nonEmptyList_ext_toList
  apply isStrictlySortedChanges_ext (normalize a).canonical (normalize b).canonical
  intro c
  change c ∈ (normalize a).toList ↔ c ∈ (normalize b).toList
  rw [normalize_mem_iff, normalize_mem_iff]
  exact h c

theorem normalize_idempotent (k : OccurrenceKey) : normalize k.changes = k := by
  apply OccurrenceKey.ext
  apply nonEmptyList_ext_toList
  apply isStrictlySortedChanges_ext (normalize k.changes).canonical k.canonical
  intro c
  change c ∈ (normalize k.changes).toList ↔ c ∈ k.toList
  exact normalize_mem_iff k.changes c

end OccurrenceKey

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
