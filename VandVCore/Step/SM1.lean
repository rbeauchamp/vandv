module

public import VandVCore.Decoders

namespace VandVCore

@[expose] public section

def zeroAutoFixBudgets : AutoFixBudgets := ⟨0, 0, 0, 0⟩

def init (ownership : RepoOwnership) : KernelState :=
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

def findBranchRunByRunId? (s : KernelState) (rid : RunId) : Option BranchRunState :=
  s.branchRuns.find? fun br => br.runId == rid

def findBranchRunByBranch? (s : KernelState) (branchName : String) : Option BranchRunState :=
  let norm := BranchRef.stripHeadsPrefix (trimStr branchName)
  s.branchRuns.find? fun br => br.branch.branch == norm

def requireBranchRun (s : KernelState) (rid : RunId) :
    Except DomainRejection BranchRunState :=
  match findBranchRunByRunId? s rid with
  | some br => .ok br
  | none => .error (.unknownRunId rid)

def upsertBranchRun (runs : List BranchRunState) (br : BranchRunState) : List BranchRunState :=
  if runs.any (fun x => x.branch.branch == br.branch.branch) then
    runs.map fun x => if x.branch.branch == br.branch.branch then br else x
  else
    runs ++ [br]

def findSM1? (sm1s : List SM1Record) (src : DefectSource) : Option SM1Record :=
  sm1s.find? fun r => r.source == src

def upsertSM1 (sm1s : List SM1Record) (rec : SM1Record) : List SM1Record :=
  if sm1s.any (fun r => r.source == rec.source) then
    sm1s.map fun r => if r.source == rec.source then rec else r
  else
    sm1s ++ [rec]

def recordFalsePositiveTarget
    (targets : List (Option RepoId × Nat))
    (target : Option RepoId) : List (Option RepoId × Nat) :=
  if targets.any (fun p => p.1 == target) then
    targets.map fun p => if p.1 == target then (p.1, p.2 + 1) else p
  else
    targets ++ [(target, 1)]

def recordNonDefectFindings (ledger : RepoLedger) (findings : List GateFinding) : RepoLedger :=
  findings.foldl (fun led f =>
    match f with
    | .refutedFalsePositive _ _ _ target? =>
      { led with
        totalRefutedFalsePositives := led.totalRefutedFalsePositives + 1
        falsePositiveRuleTargets := recordFalsePositiveTarget led.falsePositiveRuleTargets target? }
    | .nonBlockingObservation _ _ _ =>
      { led with totalNonBlockingObservations := led.totalNonBlockingObservations + 1 }
    | .confirmedDefect _ | .infrastructureFlake _ _ _ _ => led) ledger

def effectiveChurnThreshold (br : BranchRunState) : { n : Nat // n >= 2 } :=
  match br.policy with
  | some pol => ⟨pol.chronicChurnThreshold, pol.thresholdValid⟩
  | none => ⟨defaultChronicChurnThreshold, by decide⟩

def occurrenceCoveredBy (container sub : OccurrenceKey) : Bool :=
  sub.changes.all fun c => container.contains c

def sm1CoversOccurrence (r : SM1Record) (occ : OccurrenceKey) : Bool :=
  r.seenOccurrences.any fun seen => occurrenceCoveredBy seen occ

def sm1ObserveOccurrence
    (sm1s : List SM1Record)
    (source : DefectSource)
    (occ : OccurrenceKey)
    (repairIntroduced : Bool)
    (threshold : Nat)
    (hThresh : threshold >= 2) : List SM1Record :=
  match findSM1? sm1s source with
  | none =>
    let rec0 : SM1Record :=
      { source := source
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := threshold
        thresholdValid := hThresh }
    upsertSM1 sm1s rec0
  | some r =>
    if repairIntroduced then
      let r1 :=
        if sm1CoversOccurrence r occ then
          { r with repairIntroducedCount := r.repairIntroducedCount + 1 }
        else
          { r with seenOccurrences := r.seenOccurrences.appendList [occ] }
      let nextState :=
        match r1.state with
        | .deferredActive bounds _ _ => .deferredExpired bounds (.repairIntroducedDefect occ)
        | .eliminatedUpstream forms _ _ => .eliminationFalsified forms occ
        | other => other
      upsertSM1 sm1s { r1 with state := nextState }
    else if sm1CoversOccurrence r occ then
      sm1s
    else
      let r1 := { r with seenOccurrences := r.seenOccurrences.appendList [occ] }
      let nextState :=
        match r1.state with
        | .deferredActive bounds _ _ =>
          if r1.isChronicChurnActive then
            .deferredExpired bounds (.chronicChurnBreach r1.unacknowledgedChurn r1.churnThreshold)
          else
            .deferredExpired bounds (.recurrenceOnDistinctChange occ)
        | .eliminatedUpstream forms _ _ => .eliminationFalsified forms occ
        | other => other
      upsertSM1 sm1s { r1 with state := nextState }

def sm1ApplyDeferredWithinBounds
    (r : SM1Record)
    (defectOcc : OccurrenceKey)
    (defectRepairIntroduced : Bool)
    (bounds : NonEmptyList DeferralBound)
    (cert : PersistedAuthorityRecord) : Except DomainRejection (SM1Record × SystemicClosure) :=
  match r.state with
  | .deferredExpired _ _ => .error (.irreversibleDeferralExpiry r.source.render)
  | .eliminationFalsified _ _ => .error (.falsifiedEliminationCannotDefer r.source.render)
  | .reopenedByOwner _ _ _ => .error (.reopenedRiskCannotDefer r.source.render)
  | .defectDetected =>
    if r.isChronicChurnActive then
      .error (.chronicChurnCannotDefer r.source.render)
    else if r.hasRecurred || !r.seenOccurrences.tail.isEmpty || !occurrenceCoveredBy r.seenOccurrences.head defectOcc then
      .error (.recurrenceCannotDefer r.source.render)
    else
      let originOcc := r.seenOccurrences.head
      let r' := { r with state := .deferredActive bounds cert originOcc }
      .ok (r', .deferredWithinBounds r.source bounds cert)
  | .deferredActive existingBounds existingCert originOcc =>
    if !defectRepairIntroduced && occurrenceCoveredBy originOcc defectOcc && !r.hasRecurred && !r.isChronicChurnActive then
      .ok (r, .deferredWithinBounds r.source existingBounds existingCert)
    else
      .error (.recurrenceCannotDefer r.source.render)
  | .eliminatedUpstream _ _ _ | .ownerAcceptedRisk _ _ =>
    .error (.invalidSM1Transition s!"cannot defer from current SM1 state for {r.source.render}")

def sm1ApplyEliminatedUpstream
    (r : SM1Record)
    (defectOcc : OccurrenceKey)
    (defectRepairIntroduced : Bool)
    (forms : NonEmptyList EliminationForm)
    (landedCommit : CommitSha)
    (cert : PersistedAuthorityRecord)
    (churnAck : Option NonVacuousRationale) : Except DomainRejection (SM1Record × SystemicClosure) :=
  match r.state with
  | .ownerAcceptedRisk _ _ =>
    .error (.invalidSM1Transition s!"reopen owner-accepted risk before eliminating {r.source.render}")
  | .eliminatedUpstream existingForms existingCert existingSha =>
    if !defectRepairIntroduced && !r.isChronicChurnActive && sm1CoversOccurrence r defectOcc then
      .ok (r, .eliminatedUpstream r.source existingForms existingCert existingSha)
    else if existingSha == landedCommit && cert.wasOwnerAuthority && cert.origin == .explicitInteractive then
      .ok (r, .eliminatedUpstream r.source existingForms existingCert existingSha)
    else
      .error (.invalidSM1Transition s!"already eliminated upstream for {r.source.render}")
  | _ =>
    let isExplicitOwner := cert.wasOwnerAuthority && cert.origin == .explicitInteractive
    if r.requiresOwnerResolution && !isExplicitOwner then
      .error (.ownerAuthorityRequired s!"reserved SM1 state or chronic churn on {r.source.render} requires explicit Owner")
    else
      let wmRes : Except DomainRejection (Option ChurnWatermark) :=
        match isExplicitOwner, churnAck with
        | true, some why =>
          .ok (some
            { source := r.source
              acknowledgedCount := r.totalDistinctOccurrences
              acknowledgedBy := cert
              rationale := why })
        | true, none =>
          if r.isChronicChurnActive then
            .error (.ownerAuthorityRequired s!"chronic churn resolution on {r.source.render} requires an explicit non-vacuous rationale")
          else
            .ok r.watermark
        | false, _ =>
          .ok r.watermark
      match wmRes with
      | .error err => .error err
      | .ok wm' =>
        let r' := { r with state := .eliminatedUpstream forms cert landedCommit, watermark := wm' }
        .ok (r', .eliminatedUpstream r.source forms cert landedCommit)

def sm1ApplyOwnerAcceptedRisk
    (r : SM1Record)
    (ownerRec : PersistedAuthorityRecord)
    (rationale : NonVacuousRationale) : Except DomainRejection (SM1Record × SystemicClosure) :=
  if !ownerRec.wasOwnerAuthority || ownerRec.origin != .explicitInteractive then
    .error (.ownerAuthorityRequired s!"owner-accepted risk on {r.source.render} requires explicit Owner")
  else
    match r.state with
    | .eliminatedUpstream _ _ _ =>
      .error (.invalidSM1Transition s!"valid elimination on {r.source.render} cannot accept risk unless falsified")
    | .ownerAcceptedRisk _ _ =>
      .ok (r, .ownerAcceptedRisk r.source ownerRec rationale)
    | _ =>
      let wm' := some
        { source := r.source
          acknowledgedCount := r.totalDistinctOccurrences
          acknowledgedBy := ownerRec
          rationale := rationale }
      let r' := { r with state := .ownerAcceptedRisk ownerRec rationale, watermark := wm' }
      .ok (r', .ownerAcceptedRisk r.source ownerRec rationale)

def sm1ReopenByOwner
    (r : SM1Record)
    (ownerRec : PersistedAuthorityRecord)
    (rationale : NonVacuousRationale) : Except DomainRejection SM1Record :=
  if !ownerRec.wasOwnerAuthority || ownerRec.origin != .explicitInteractive then
    .error (.ownerAuthorityRequired s!"reopening risk on {r.source.render} requires explicit Owner")
  else
    match r.state with
    | .ownerAcceptedRisk priorAcc _ =>
      .ok { r with state := .reopenedByOwner priorAcc ownerRec rationale }
    | _ =>
      .error (.invalidSM1Transition s!"can only reopen from owner-accepted risk for {r.source.render}")

def collectUnresolvedParkingReasons (sm1s : List SM1Record) (defects : List ChangeDefect) :
    List ParkingReason :=
  let reasons := defects.foldl (fun acc d =>
    let acc1 :=
      if !d.isClosed then
        acc ++ [.missingTwoPartClosure d.defectId]
      else acc
    match findSM1? sm1s d.source with
    | none => acc1 ++ [.missingTwoPartClosure d.defectId]
    | some sm =>
      match sm.state with
      | .defectDetected => acc1 ++ [.missingTwoPartClosure d.defectId]
      | .deferredExpired _ _ => acc1 ++ [.deferredExpired d.source]
      | .eliminationFalsified _ _ => acc1 ++ [.eliminationFalsified d.source]
      | .reopenedByOwner _ _ _ => acc1 ++ [.reopenedByOwner d.source]
      | _ =>
        if sm.isChronicChurnActive then acc1 ++ [.chronicChurn d.source] else acc1) []
  reasons.eraseDups

def custodyWorktreeId? (custody : Option WorktreeCustodyState) : Option String :=
  match custody with
  | some (.pipelineOwned w _ _ _) => some w
  | some (.pushInProgress w _ _ _) => some w
  | some (.strandedRecoverable w _ _ _) => some w
  | _ => none

def isCleanPipelineCustody (custody : Option WorktreeCustodyState) : Bool :=
  match custody with
  | some (.pipelineOwned _ _ _ .clean) => true
  | _ => false

def isNonWaivingStagedProposal (p : PersistedClosureProposal) : Bool :=
  p.instanceAction == .fixedBeforeLanding &&
  p.churnAck.isNone &&
  match p.systemicAction with
  | .requestOwnerAcceptedRisk _ => false
  | .keepStanding | .proposeEliminatedUpstream _ _ | .proposeDeferredWithinBounds _ => true

def hasReservedSM1Defect (sm1s : List SM1Record) (defects : List ChangeDefect) : Bool :=
  defects.any fun d =>
    match findSM1? sm1s d.source with
    | some sm => sm.requiresOwnerResolution
    | none => false

def hasUnfixedStagedAtHead
    (defects : List ChangeDefect)
    (staged : List PersistedClosureProposal)
    (newHead : CommitSha) : Bool :=
  staged.any fun p =>
    p.instanceAction == .fixedBeforeLanding &&
    match defects.find? (fun d => d.defectId == p.defectId) with
    | some d => d.detectedAtHead == newHead
    | none => false

def currentHeadOfRun (br : BranchRunState) : CommitSha :=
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

def orphanRunKindOfPhase : SM2Phase → Option OrphanRunKind
  | .cleanPass _ _ | .passedWithClosure _ _ _ | .aborted _ _ => none
  | .awaitingEffect _ (.afterCleanup out) =>
    if out.isPublishedPass then none else some .dead
  | .parkedForOwner _ (.resumeCleanup out) =>
    if out.isPublishedPass then none else some .parked
  | .awaitingEffect _ _ | .sweeping _ _ _ | .firstPrinciplesRCA _ _ _ | .awaitingCI _ _ =>
    some .dead
  | .parkedForOwner _ _ =>
    some .parked

def isOrphanCleanPersistedCustody
    (custody : Option WorktreeCustodyState)
    (submittedHead : CommitSha) : Bool :=
  match custody with
  | some (.userOwned localHead) => localHead == submittedHead
  | some (.pipelineOwned _ subHead curHead .clean) =>
    subHead == submittedHead && curHead == submittedHead
  | some (.pushInProgress _ proposedHead _ _) =>
    proposedHead == submittedHead
  | _ => false

def custodyRequiresOrphanArchiveRef (custody : Option WorktreeCustodyState) : Bool :=
  match custody with
  | some (.pipelineOwned _ _ _ _) | some (.pushInProgress _ _ _ _) => true
  | _ => false

def orphanWorktreeArchiveRef?
    (custody : Option WorktreeCustodyState)
    (submittedHead : CommitSha)
    (obs : OrphanWorktreeObservation) : Except DomainRejection (Option String) :=
  match obs with
  | .presentUnclean _ _ =>
    .error (.ownerAuthorityRequired "dirty or unclean worktree cannot be orphan-reaped; use interactive owner abort")
  | .unreadable detail =>
    .error (.ownerAuthorityRequired s!"unreadable worktree custody cannot be orphan-reaped: {detail}")
  | .presentClean obsHead archiveRef =>
    if obsHead != submittedHead then
      .error (.ownerAuthorityRequired "worktree HEAD moved off submittedHead; use interactive owner abort")
    else if !isValidArchiveRef archiveRef then
      .error (.incompatibleEffectOutcome "valid refs/vandv/archive/... ref required before removing pipeline worktree")
    else
      .ok (some archiveRef)
  | .absent archiveRef? =>
    match archiveRef? with
    | some a =>
      if !isValidArchiveRef a then
        .error (.incompatibleEffectOutcome "invalid archive ref for orphan reap")
      else
        .ok (some a)
    | none =>
      if custodyRequiresOrphanArchiveRef custody then
        .error (.incompatibleEffectOutcome "valid refs/vandv/archive/... ref required before reaping pipeline-owned run")
      else
        .ok none

def orphanReapTrigger?
    (kind : OrphanRunKind)
    (branchState : OrphanBranchObservation)
    (lastActivityAtMs nowMs retentionMs : Nat) : Option OrphanReapTrigger :=
  if branchState == .verifiedAbsentLocallyAndRemote then
    some .branchDeleted
  else if kind == .dead && nowMs >= lastActivityAtMs && nowMs - lastActivityAtMs >= retentionMs then
    some .deadPastRetention
  else
    none

end

end VandVCore
