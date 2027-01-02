module

public import VandVCore.Step.SM1

namespace VandVCore

@[expose] public section

def millisPerDay : Nat := 86400000

def checkStepWireName : CheckStep → String
  | .rebase => "rebase"
  | .review => "review"
  | .document => "document"
  | .verify => "verify"
  | .lint => "lint"

inductive HonestLiveness where
  | idle
  | working
  | parked
  | terminal
  deriving @[expose] Repr, @[expose] DecidableEq

namespace HonestLiveness

def wireName : HonestLiveness → String
  | .idle => "idle"
  | .working => "working"
  | .parked => "parked"
  | .terminal => "terminal"

end HonestLiveness

structure RunStatusView where
  repo : RepoId
  branch : Option BranchRef
  runId : Option RunId
  changeSetId : Option ChangeSetId
  liveness : HonestLiveness
  parked : Bool
  awaitingAgent : Bool
  hasGate : Bool
  activeStep : Option CheckStep
  pendingRecheck : List CheckStep
  sweepsCompleted : Nat
  repairRounds : Nat
  fixBudget : Nat
  openDefectCount : Nat
  passedWithOverride : Bool
  stepStartedAtMs : Option Nat
  roundStartedAtMs : Option Nat
  lastActivityAtMs : Option Nat
  awaitingEffectKey : Option IdempotencyKey
  parkingReasons : List ParkingReason
  deriving DecidableEq

namespace RunStatusView

def activeSeconds (v : RunStatusView) (nowMs : Nat) : Nat :=
  match v.stepStartedAtMs with
  | some startMs => (nowMs - startMs) / 1000
  | none => 0

def roundActiveSeconds (v : RunStatusView) (nowMs : Nat) : Nat :=
  match v.roundStartedAtMs with
  | some startMs => (nowMs - startMs) / 1000
  | none => 0

def toJson (v : RunStatusView) (nowMs : Nat) : JsonValue :=
  let activeStepsJson : List JsonValue :=
    match v.activeStep with
    | none => []
    | some st =>
      [ .obj
          [ ("step", .str (checkStepWireName st))
          , ("status", .str v.liveness.wireName)
          , ("active_seconds", JsonValue.ofNat (v.activeSeconds nowMs))
          , ("round_active_seconds", JsonValue.ofNat (v.roundActiveSeconds nowMs))
          , ("last_activity", match v.lastActivityAtMs with | some ts => JsonValue.ofNat ts | none => .null)
          , ("round", JsonValue.ofNat v.sweepsCompleted)
          , ("fix_round", JsonValue.ofNat v.repairRounds)
          , ("fix_budget", JsonValue.ofNat v.fixBudget) ] ]
  .obj
    [ ("repo", .str v.repo.value)
    , ("id", match v.runId with | some r => .str r.value | none => .null)
    , ("branch", match v.branch with | some b => .str b.branch | none => .null)
    , ("changeset_id", match v.changeSetId with | some c => .str c.value | none => .null)
    , ("status", .str v.liveness.wireName)
    , ("parked", .bool v.parked)
    , ("awaiting_agent", .bool v.awaitingAgent)
    , ("has_gate", .bool v.hasGate)
    , ("active_steps", .arr activeStepsJson)
    , ("pending_recheck", .arr (v.pendingRecheck.map fun st => .str (checkStepWireName st)))
    , ("open_defect_count", JsonValue.ofNat v.openDefectCount)
    , ("passed_with_override", .bool v.passedWithOverride)
    , ("awaiting_effect_key", match v.awaitingEffectKey with | some k => .str k.render | none => .null)
    , ("parking_reasons", .arr (v.parkingReasons.map fun r => .str (reprStr r))) ]

end RunStatusView

def isPhaseAwaitingAgent (br : BranchRunState) : Bool :=
  match br.phase with
  | .firstPrinciplesRCA _ _ _ => true
  | .awaitingEffect _ (.afterRepairCommit _ _ _) => true
  | .sweeping .review _ _ | .sweeping .document _ _ | .sweeping .verify _ _ => true
  | .sweeping .lint _ _ =>
    match br.policy with
    | some pol => pol.commands.lint.isNone && pol.commands.format.isNone
    | none => false
  | _ => false

def projectFromBranchRun (repo : RepoId) (br? : Option BranchRunState) : RunStatusView :=
  match br? with
  | none =>
    { repo := repo
      branch := none
      runId := none
      changeSetId := none
      liveness := .idle
      parked := false
      awaitingAgent := false
      hasGate := false
      activeStep := none
      pendingRecheck := []
      sweepsCompleted := 0
      repairRounds := 0
      fixBudget := 3
      openDefectCount := 0
      passedWithOverride := false
      stepStartedAtMs := none
      roundStartedAtMs := none
      lastActivityAtMs := none
      awaitingEffectKey := none
      parkingReasons := [] }
  | some br =>
    let (liveness, activeStep, pendingRecheck, effectKey, reasons) :
        HonestLiveness × Option CheckStep × List CheckStep × Option IdempotencyKey × List ParkingReason :=
      match br.phase with
      | .awaitingEffect p (.afterResweepWorktree _ _ rem _) => (.working, none, rem, some p.idempotencyKey, [])
      | .awaitingEffect p (.afterRebase _ rem) => (.working, some .rebase, rem, some p.idempotencyKey, [])
      | .awaitingEffect p (.afterRepairCommit _ rem _) => (.working, none, rem, some p.idempotencyKey, [])
      | .awaitingEffect p (.afterVerifyUpstreamCommit _ _ _ _ _ _ rem) => (.working, some .verify, rem, some p.idempotencyKey, [])
      | .awaitingEffect p _ => (.working, none, [], some p.idempotencyKey, [])
      | .sweeping st rem _ => (.working, some st, rem, none, [])
      | .firstPrinciplesRCA _ rem _ => (.working, none, rem, none, [])
      | .awaitingCI _ _ => (.working, none, [], none, [])
      | .parkedForOwner rs (.clearVerifyNoSurface _ rem) => (.parked, some .verify, rem, none, rs.toList)
      | .parkedForOwner rs (.resumeResweepPrepare _ _ rem _) => (.parked, none, rem, none, rs.toList)
      | .parkedForOwner rs (.resumeSweepStep st _ rem) => (.parked, some st, rem, none, rs.toList)
      | .parkedForOwner rs (.resumeTwoPartClosure _ rem) => (.parked, none, rem, none, rs.toList)
      | .parkedForOwner rs _ => (.parked, none, [], none, rs.toList)
      | .cleanPass _ _ | .passedWithClosure _ _ _ | .aborted _ _ => (.terminal, none, [], none, [])
    let (repRounds, budget) :=
      match activeStep, br.policy with
      | some .verify, some p => (br.verifyRepairRounds, p.verifyMaxFixRounds)
      | _, some p => (br.reviewRepairRounds, p.reviewMaxFixRounds)
      | _, none => (br.reviewRepairRounds, 3)
    let openDefs := (br.defects.filter (fun d => !d.isClosed)).length
    { repo := repo
      branch := some br.branch
      runId := some br.runId
      changeSetId := some br.changeSetId
      liveness := liveness
      parked := liveness == .parked
      awaitingAgent := isPhaseAwaitingAgent br
      hasGate := true
      activeStep := activeStep
      pendingRecheck := pendingRecheck
      sweepsCompleted := br.sweepsCompleted
      repairRounds := repRounds
      fixBudget := budget
      openDefectCount := openDefs
      passedWithOverride := hasBranchRunOverride br
      stepStartedAtMs := some br.stepStartedAtMs
      roundStartedAtMs := some br.roundStartedAtMs
      lastActivityAtMs := some br.lastActivityAtMs
      awaitingEffectKey := effectKey
      parkingReasons := reasons }

def projectBranchStatus (s : KernelState) (branchName : String) : RunStatusView :=
  projectFromBranchRun s.ledger.repo (findBranchRunByBranch? s branchName)

def projectRunStatus (s : KernelState) (runId : RunId) : RunStatusView :=
  projectFromBranchRun s.ledger.repo (findBranchRunByRunId? s runId)

inductive RecoveryProbePlan where
  | noneRequired
  | probePendingEffect (pending : PendingEffect)
  | probeWorktreeAndResume
  deriving DecidableEq

namespace RecoveryProbePlan

instance : Repr RecoveryProbePlan where
  reprPrec
    | .noneRequired, _ => "RecoveryProbePlan.noneRequired"
    | .probePendingEffect p, _ => s!"RecoveryProbePlan.probePendingEffect({repr p})"
    | .probeWorktreeAndResume, _ => "RecoveryProbePlan.probeWorktreeAndResume"

end RecoveryProbePlan

def projectPendingRecovery (s : KernelState) (runId : RunId) : RecoveryProbePlan :=
  match findBranchRunByRunId? s runId with
  | none => .noneRequired
  | some br =>
    match br.phase with
    | .awaitingEffect pending _ => .probePendingEffect pending
    | .sweeping _ _ _ | .firstPrinciplesRCA _ _ _ | .awaitingCI _ _ => .probeWorktreeAndResume
    | .parkedForOwner _ _ | .cleanPass _ _ | .passedWithClosure _ _ _ | .aborted _ _ => .noneRequired

structure AuthorResweepCandidate where
  runId : RunId
  parkedHead : CommitSha
  worktreeId : String
  deriving DecidableEq

namespace AuthorResweepCandidate

instance : Repr AuthorResweepCandidate where
  reprPrec c _ :=
    s!"AuthorResweepCandidate(run={repr c.runId}, parkedHead={repr c.parkedHead}, wt={repr c.worktreeId})"

end AuthorResweepCandidate

def projectAuthorResweepCandidate
    (s : KernelState)
    (branchName : String)
    (newHead : CommitSha) : Option AuthorResweepCandidate :=
  match findBranchRunByBranch? s branchName with
  | none => none
  | some br =>
    match br.policy, br.phase, br.custody with
    | some _, .parkedForOwner reasons (.resumeTwoPartClosure parkedHead _), some (.pipelineOwned wtId _ _ .clean) =>
      if reasons.toList.all ParkingReason.isAuthorResweepable &&
         newHead != parkedHead &&
         !br.allSubmittedHeads.contains newHead &&
         !hasReservedSM1Defect s.ledger.sm1 br.defects &&
         br.stagedClosures.all isNonWaivingStagedProposal &&
         !hasUnfixedStagedAtHead br.defects br.stagedClosures newHead then
        some { runId := br.runId, parkedHead := parkedHead, worktreeId := wtId }
      else
        none
    | _, _, _ => none

inductive OrphanReapPrecheck where
  | notEligibleTerminalOrPublished
  | dirtyOrMovedCustody
  | eligibleCandidate (kind : OrphanRunKind) (branch : BranchRef) (submittedHead : CommitSha)
      (worktreeId : Option String) (requiresArchiveRef : Bool) (lastActivityAtMs : Nat)
  deriving @[expose] Repr, @[expose] DecidableEq

def projectOrphanReapPrecheck (s : KernelState) (runId : RunId) : OrphanReapPrecheck :=
  match findBranchRunByRunId? s runId with
  | none => .notEligibleTerminalOrPublished
  | some br =>
    match orphanRunKindOfPhase br.phase with
    | none => .notEligibleTerminalOrPublished
    | some kind =>
      if currentHeadOfRun br != br.submittedHead ||
          !isOrphanCleanPersistedCustody br.custody br.submittedHead then
        .dirtyOrMovedCustody
      else
        .eligibleCandidate kind br.branch br.submittedHead
          (custodyWorktreeId? br.custody)
          (custodyRequiresOrphanArchiveRef br.custody)
          br.lastActivityAtMs

inductive PendingObligation where
  | completeCheckStep (step : CheckStep)
  | closeChangeDefect (defectId : DefectId) (source : DefectSource)
  | resolveOwnerPause (reason : ParkingReason)
  | settlePendingEffect (key : IdempotencyKey)
  deriving DecidableEq

def projectPendingObligations (s : KernelState) (runId : RunId) : List PendingObligation :=
  match findBranchRunByRunId? s runId with
  | none => []
  | some br =>
    let stepObs :=
      match br.phase with
      | .sweeping _ rem _ | .firstPrinciplesRCA _ rem _ =>
        rem.map PendingObligation.completeCheckStep
      | .parkedForOwner rs _ =>
        rs.toList.map PendingObligation.resolveOwnerPause
      | .awaitingEffect p _ =>
        [.settlePendingEffect p.idempotencyKey]
      | _ => []
    let defectObs := (br.defects.filter (fun d => !d.isClosed)).map fun d =>
      PendingObligation.closeChangeDefect d.defectId d.source
    stepObs ++ defectObs

def scaledPer1000 (numerator denominator : Nat) : Nat :=
  if denominator == 0 then 0 else (numerator * 1000) / denominator

structure FVWindowMetrics where
  windowDays : Nat
  changesEntered : Nat
  confirmedDefectsObserved : Nat
  fixReworkRounds : Nat
  gateEscapes : Nat
  confirmedDefectsPer1000Changes : Nat
  fixReworkPer1000Changes : Nat
  gateEscapesPer1000Changes : Nat
  deriving @[expose] Repr, @[expose] DecidableEq

structure FVMetricsView where
  repo : RepoId
  totalPassedChangeSets : Nat
  pass1CleanChangeSets : Nat
  totalChangesObserved : Nat
  totalConfirmedDefectsObserved : Nat
  totalFixReworkRounds : Nat
  totalRefutedFalsePositives : Nat
  totalNonBlockingObservations : Nat
  falsePositiveRuleTargets : List (Option RepoId × Nat)
  standingEliminatedCount : Nat
  standingDeferredActiveCount : Nat
  standingDeferredExpiredCount : Nat
  standingFalsifiedCount : Nat
  standingAcceptedRiskCount : Nat
  gateEscapeCount : Nat
  confirmedDefectsPer1000Changes : Nat
  fixReworkPer1000Changes : Nat
  gateEscapesPer1000Changes : Nat
  deriving @[expose] Repr, @[expose] DecidableEq

structure RollingFVMetricsView where
  lifetime : FVMetricsView
  window7d : FVWindowMetrics
  window30d : FVWindowMetrics
  deriving @[expose] Repr, @[expose] DecidableEq

def projectFVMetrics (s : KernelState) : FVMetricsView :=
  let countSM1 (pred : SM1State → Bool) := (s.ledger.sm1.filter (fun r => pred r.state)).length
  let totalChanges := s.ledger.changeAuthors.length
  let totalRework := s.ledger.totalFixReworkRounds
  let totalDefects := s.ledger.totalConfirmedDefectsObserved
  let totalEscapes := s.ledger.gateEscapes.length
  { repo := s.ledger.repo
    totalPassedChangeSets := s.ledger.totalPassedChangeSets
    pass1CleanChangeSets := s.ledger.pass1CleanChangeSets
    totalChangesObserved := totalChanges
    totalConfirmedDefectsObserved := totalDefects
    totalFixReworkRounds := totalRework
    totalRefutedFalsePositives := s.ledger.totalRefutedFalsePositives
    totalNonBlockingObservations := s.ledger.totalNonBlockingObservations
    falsePositiveRuleTargets := s.ledger.falsePositiveRuleTargets
    standingEliminatedCount := countSM1 (fun | .eliminatedUpstream _ _ _ => true | _ => false)
    standingDeferredActiveCount := countSM1 (fun | .deferredActive _ _ _ => true | _ => false)
    standingDeferredExpiredCount := countSM1 (fun | .deferredExpired _ _ => true | _ => false)
    standingFalsifiedCount := countSM1 (fun | .eliminationFalsified _ _ => true | _ => false)
    standingAcceptedRiskCount := countSM1 (fun | .ownerAcceptedRisk _ _ => true | _ => false)
    gateEscapeCount := totalEscapes
    confirmedDefectsPer1000Changes := scaledPer1000 totalDefects totalChanges
    fixReworkPer1000Changes := scaledPer1000 totalRework totalChanges
    gateEscapesPer1000Changes := scaledPer1000 totalEscapes totalChanges }

structure DefectDedupKey where
  runId : RunId
  source : DefectSource
  attributedChanges : OccurrenceKey
  contentKey : String
  repairIntroduced : Bool
  deriving DecidableEq

structure EjectedDefectKey where
  source : DefectSource
  attributedChanges : OccurrenceKey
  contentKey : String
  repairIntroduced : Bool
  deriving DecidableEq

structure WindowAccum where
  changeIds : List ChangeId
  seenDefects : List DefectDedupKey
  ejectedDefects : List EjectedDefectKey
  runHeads : List (RunId × CommitSha)
  runHasPrepareCmd : List (RunId × Bool)
  pendingResweepTarget : List (RunId × CommitSha)
  defects : Nat
  rework : Nat
  escapes : Nat
  deriving DecidableEq

def lookupRunHead (heads : List (RunId × CommitSha)) (rid : RunId) : Option CommitSha :=
  (heads.find? fun p => p.1 == rid).map (·.2)

def upsertRunHead (heads : List (RunId × CommitSha)) (rid : RunId) (sha : CommitSha) :
    List (RunId × CommitSha) :=
  if heads.any (fun p => p.1 == rid) then
    heads.map fun p => if p.1 == rid then (rid, sha) else p
  else
    heads ++ [(rid, sha)]

def lookupRunHasPrepare (xs : List (RunId × Bool)) (rid : RunId) : Bool :=
  ((xs.find? fun p => p.1 == rid).map (·.2)).getD false

def upsertRunHasPrepare (xs : List (RunId × Bool)) (rid : RunId) (hasPrep : Bool) :
    List (RunId × Bool) :=
  if xs.any (fun p => p.1 == rid) then
    xs.map fun p => if p.1 == rid then (rid, hasPrep) else p
  else
    xs ++ [(rid, hasPrep)]

def removePendingResweep (xs : List (RunId × CommitSha)) (rid : RunId) :
    List (RunId × CommitSha) :=
  xs.filter fun p => p.1 != rid

def entryConfirmedDefectKeys : PersistedEvent → List DefectDedupKey
  | .reviewStepReported rid rep =>
    rep.findings.filterMap fun
      | .confirmedDefect f => some ⟨rid, f.source, f.attributedChanges, f.contentKey, f.repairIntroduced⟩
      | _ => none
  | .verifyStepReported rid rep =>
    rep.findings.filterMap fun
      | .confirmedDefect f => some ⟨rid, f.source, f.attributedChanges, f.contentKey, f.repairIntroduced⟩
      | _ => none
  | .pass1AutoEditReported rid _ kind _ _ _ defects _ =>
    if kind.emitsConfirmedDefect then
      defects.map fun f => ⟨rid, f.source, f.attributedChanges, f.contentKey, f.repairIntroduced⟩
    else
      []
  | _ => []

def applyWindowEject (seen : List DefectDedupKey) (ejected : List EjectedDefectKey)
    (rid : RunId) (cid : ChangeId) : List DefectDedupKey × List EjectedDefectKey :=
  seen.foldl (fun (keptAcc, ejAcc) k =>
    if k.runId == rid && k.attributedChanges.contains cid then
      let rem := k.attributedChanges.changes.toList.filter (· != cid)
      let keptAcc' :=
        match NonEmptyList.ofList? rem with
        | some remNel => keptAcc ++ [{ k with attributedChanges := OccurrenceKey.normalize remNel }]
        | none => keptAcc
      let ejKey : EjectedDefectKey :=
        { source := k.source
          attributedChanges := OccurrenceKey.singleton cid
          contentKey := k.contentKey
          repairIntroduced := k.repairIntroduced }
      let ejAcc' := if ejAcc.contains ejKey then ejAcc else ejAcc ++ [ejKey]
      (keptAcc', ejAcc')
    else
      (keptAcc ++ [k], ejAcc)) ([], ejected)

def applyWindowTransfer (seen : List DefectDedupKey) (ejected : List EjectedDefectKey)
    (rid : RunId) (changeIds : List ChangeId) : List DefectDedupKey × List EjectedDefectKey :=
  ejected.foldl (fun (seenAcc, remEjAcc) ek =>
    let matched := ek.attributedChanges.changes.toList.filter fun c => changeIds.contains c
    let unmatched := ek.attributedChanges.changes.toList.filter fun c => !changeIds.contains c
    match NonEmptyList.ofList? matched with
    | none => (seenAcc, remEjAcc ++ [ek])
    | some matchedNel =>
      let newKey : DefectDedupKey :=
        { runId := rid
          source := ek.source
          attributedChanges := OccurrenceKey.normalize matchedNel
          contentKey := ek.contentKey
          repairIntroduced := ek.repairIntroduced }
      let seenAcc' := if seenAcc.contains newKey then seenAcc else seenAcc ++ [newKey]
      let remEjAcc' :=
        match NonEmptyList.ofList? unmatched with
        | some unNel => remEjAcc ++ [{ ek with attributedChanges := OccurrenceKey.normalize unNel }]
        | none => remEjAcc
      (seenAcc', remEjAcc')) (seen, [])

def applyWindowHeadAndRework
    (heads : List (RunId × CommitSha))
    (hasPreps : List (RunId × Bool))
    (pendingResweeps : List (RunId × CommitSha))
    (ev : PersistedEvent) :
    List (RunId × CommitSha) × List (RunId × Bool) × List (RunId × CommitSha) × Nat :=
  match ev with
  | .enterChangeSet req =>
    (upsertRunHead heads req.runId req.submittedHead, hasPreps, removePendingResweep pendingResweeps req.runId, 0)
  | .effectCompleted key (.policyLoaded pol) =>
    (heads, upsertRunHasPrepare hasPreps key.runId pol.commands.prepare.isSome, pendingResweeps, 0)
  | .reconcilePendingEffect key (.policyObserved pol) =>
    (heads, upsertRunHasPrepare hasPreps key.runId pol.commands.prepare.isSome, pendingResweeps, 0)
  | .authorResweep rid newHead _ =>
    (heads, hasPreps, upsertRunHead pendingResweeps rid newHead, 0)
  | .reviewStepReported rid rep => (upsertRunHead heads rid rep.headSha, hasPreps, pendingResweeps, 0)
  | .verifyStepReported rid rep => (upsertRunHead heads rid rep.headSha, hasPreps, pendingResweeps, 0)
  | .cleanStepCompleted rid _ headSha => (upsertRunHead heads rid headSha, hasPreps, pendingResweeps, 0)
  | .effectCompleted key (.worktreePrepared _ headSha _) =>
    (upsertRunHead heads key.runId headSha, hasPreps, pendingResweeps, 0)
  | .effectCompleted key (.rebaseCompleted newHead _ _ _ _) =>
    (upsertRunHead heads key.runId newHead, hasPreps, pendingResweeps, 0)
  | .reconcilePendingEffect key (.worktreeObserved _ headSha _) =>
    (upsertRunHead heads key.runId headSha, hasPreps, pendingResweeps, 0)
  | .reconcilePendingEffect key (.rebaseObserved newHead _ _ _ _) =>
    (upsertRunHead heads key.runId newHead, hasPreps, pendingResweeps, 0)
  | .pass1AutoEditReported rid _ _ headSha _ _ _ _ => (upsertRunHead heads rid headSha, hasPreps, pendingResweeps, 0)
  | .resumeInterruptedStep rid observedHead _ => (upsertRunHead heads rid observedHead, hasPreps, pendingResweeps, 0)
  | .effectCompleted key (.repairCommitLanded newHead cleanliness _ _) =>
    let advanced :=
      match lookupRunHead heads key.runId with
      | some prev => newHead != prev
      | none => true
    let count := if cleanliness == .clean && advanced then 1 else 0
    (upsertRunHead heads key.runId newHead, hasPreps, pendingResweeps, count)
  | .reconcilePendingEffect key (.repairCommitObserved observedHead cleanliness actualFixer? _) =>
    let advanced :=
      match lookupRunHead heads key.runId with
      | some prev => observedHead != prev
      | none => true
    let count := if cleanliness == .clean && actualFixer?.isSome && advanced then 1 else 0
    (upsertRunHead heads key.runId observedHead, hasPreps, pendingResweeps, count)
  | .ownerDecided (some rid) (.resumeAfterExternalFix _ newHead cleanliness _ _ _) =>
    if cleanliness != .clean then
      (heads, hasPreps, pendingResweeps, 0)
    else
      let advanced :=
        match lookupRunHead heads rid with
        | some prev => newHead != prev
        | none => true
      let count := if advanced then 1 else 0
      (upsertRunHead heads rid newHead, hasPreps, pendingResweeps, count)
  | .effectCompleted key (.resweepWorktreePrepared obsHead cl prepOk _) =>
    if cl != .clean || !prepOk then
      (heads, hasPreps, pendingResweeps, 0)
    else
      let pending' := removePendingResweep pendingResweeps key.runId
      let advanced :=
        match lookupRunHead heads key.runId with
        | some prev => obsHead != prev
        | none => true
      let count := if advanced then 1 else 0
      (upsertRunHead heads key.runId obsHead, hasPreps, pending', count)
  | .reconcilePendingEffect key (.resweepWorktreeObserved obsHead cl _) =>
    if cl != .clean then
      (heads, hasPreps, pendingResweeps, 0)
    else
      match lookupRunHead pendingResweeps key.runId with
      | none => (heads, hasPreps, pendingResweeps, 0)
      | some targetHead =>
        if obsHead == targetHead then
          if lookupRunHasPrepare hasPreps key.runId then
            (heads, hasPreps, pendingResweeps, 0)
          else
            let advanced :=
              match lookupRunHead heads key.runId with
              | some prev => obsHead != prev
              | none => true
            let count := if advanced then 1 else 0
            (upsertRunHead heads key.runId obsHead, hasPreps, removePendingResweep pendingResweeps key.runId, count)
        else
          (heads, hasPreps, pendingResweeps, 0)
  | _ => (heads, hasPreps, pendingResweeps, 0)

def foldWindowEntry (cutoffMs : Nat) (st : WindowAccum) (entry : JournalEntry) : WindowAccum :=
  let inWin := entry.timestampMs >= cutoffMs
  let (seen1, ej1) : List DefectDedupKey × List EjectedDefectKey :=
    match entry.event with
    | .enterChangeSet req =>
      applyWindowTransfer st.seenDefects st.ejectedDefects req.runId (req.changes.toList.map ChangeRecord.changeId)
    | .ejectChange rid cid _ =>
      applyWindowEject st.seenDefects st.ejectedDefects rid cid
    | _ => (st.seenDefects, st.ejectedDefects)
  let (seen2, addedDefs) : List DefectDedupKey × Nat :=
    (entryConfirmedDefectKeys entry.event).foldl
      (fun (acc : List DefectDedupKey × Nat) (k : DefectDedupKey) =>
        if acc.1.contains k then acc
        else (acc.1 ++ [k], acc.2 + 1))
      (seen1, 0)
  let (heads2, hasPreps2, pendingResweeps2, addedRework) :=
    applyWindowHeadAndRework st.runHeads st.runHasPrepareCmd st.pendingResweepTarget entry.event
  let newChanges : List ChangeId :=
    if inWin then
      match entry.event with
      | .enterChangeSet req => req.changes.toList.map ChangeRecord.changeId
      | _ => []
    else
      []
  let newEscapes :=
    if inWin then
      match entry.event with
      | .recordGateEscape _ => 1
      | _ => 0
    else
      0
  { changeIds := (st.changeIds ++ newChanges).eraseDups
    seenDefects := seen2
    ejectedDefects := ej1
    runHeads := heads2
    runHasPrepareCmd := hasPreps2
    pendingResweepTarget := pendingResweeps2
    defects := st.defects + if inWin then addedDefs else 0
    rework := st.rework + if inWin then addedRework else 0
    escapes := st.escapes + newEscapes }

def projectWindowFVMetrics (entries : List JournalEntry) (nowMs windowDays : Nat) : FVWindowMetrics :=
  let windowMs := windowDays * millisPerDay
  let cutoffMs := nowMs - windowMs
  let upToNow := entries.filter fun e => e.timestampMs <= nowMs
  let acc : WindowAccum :=
    upToNow.foldl (foldWindowEntry cutoffMs) ⟨[], [], [], [], [], [], 0, 0, 0⟩
  let changesCount := acc.changeIds.length
  { windowDays := windowDays
    changesEntered := changesCount
    confirmedDefectsObserved := acc.defects
    fixReworkRounds := acc.rework
    gateEscapes := acc.escapes
    confirmedDefectsPer1000Changes := scaledPer1000 acc.defects changesCount
    fixReworkPer1000Changes := scaledPer1000 acc.rework changesCount
    gateEscapesPer1000Changes := scaledPer1000 acc.escapes changesCount }

def projectRollingFVMetrics (s : KernelState) (entries : List JournalEntry) (nowMs : Nat) :
    RollingFVMetricsView :=
  let repoEntries := entries.filter fun e => e.repo == s.ledger.repo
  { lifetime := projectFVMetrics s
    window7d := projectWindowFVMetrics repoEntries nowMs 7
    window30d := projectWindowFVMetrics repoEntries nowMs 30 }

structure AuditReceiptView where
  repo : RepoId
  runId : Option RunId
  policyDigest : Option PolicyDigest
  validatedHead : Option CommitSha
  passed : Bool
  passedWithOverride : Bool
  prRef : Option PullRequestRef
  deriving DecidableEq

def projectAuditReceipt (s : KernelState) (runId : RunId) : AuditReceiptView :=
  match findBranchRunByRunId? s runId with
  | none =>
    { repo := s.ledger.repo
      runId := none
      policyDigest := none
      validatedHead := none
      passed := false
      passedWithOverride := false
      prRef := none }
  | some br =>
    let activeOverride := hasBranchRunOverride br
    let (passed, head?, prRef?, withOverride) :=
      match br.phase with
      | .cleanPass h pr => (true, some h, pr, false)
      | .passedWithClosure h pr _ => (true, some h, pr, activeOverride)
      | _ => (false, none, none, activeOverride)
    { repo := s.ledger.repo
      runId := some br.runId
      policyDigest := br.policy.map (·.digest)
      validatedHead := head?
      passed := passed
      passedWithOverride := withOverride
      prRef := prRef? }

inductive SM1StandingKind where
  | absent
  | detected
  | eliminated
  | falsified
  | activeDeferral
  | expiredDeferral
  | acceptedRisk
  | reopenedRisk
  deriving @[expose] Repr, @[expose] DecidableEq

namespace SM1StandingKind

def wireName : SM1StandingKind → String
  | .absent => "none"
  | .detected => "defect-detected"
  | .eliminated => "eliminated-upstream"
  | .falsified => "elimination-falsified"
  | .activeDeferral => "deferred-active"
  | .expiredDeferral => "deferred-expired"
  | .acceptedRisk => "owner-accepted-risk"
  | .reopenedRisk => "reopened-by-owner"

end SM1StandingKind

structure SM1StandingView where
  source : DefectSource
  kind : SM1StandingKind
  forms : List EliminationForm
  bounds : List DeferralBound
  landedCommit : Option CommitSha
  expiryTrigger : Option DeferralExpiryTrigger
  totalDistinctOccurrences : Nat
  unacknowledgedChurn : Nat
  churnThreshold : Option Nat
  chronicChurnActive : Bool
  hasRecurred : Bool
  requiresOwnerResolution : Bool
  deriving DecidableEq

def projectSM1Standing (sm1s : List SM1Record) (source : DefectSource) : SM1StandingView :=
  match findSM1? sm1s source with
  | none =>
    { source := source
      kind := .absent
      forms := []
      bounds := []
      landedCommit := none
      expiryTrigger := none
      totalDistinctOccurrences := 0
      unacknowledgedChurn := 0
      churnThreshold := none
      chronicChurnActive := false
      hasRecurred := false
      requiresOwnerResolution := false }
  | some r =>
    let (kind, forms, bounds, landedCommit, expiryTrigger) :
        SM1StandingKind × List EliminationForm × List DeferralBound × Option CommitSha × Option DeferralExpiryTrigger :=
      match r.state with
      | .defectDetected => (.detected, [], [], none, none)
      | .eliminatedUpstream fs _ sha => (.eliminated, fs.toList, [], some sha, none)
      | .eliminationFalsified priorFs _ => (.falsified, priorFs.toList, [], none, none)
      | .deferredActive bs _ _ => (.activeDeferral, [], bs.toList, none, none)
      | .deferredExpired priorBs trig => (.expiredDeferral, [], priorBs.toList, none, some trig)
      | .ownerAcceptedRisk _ _ => (.acceptedRisk, [], [], none, none)
      | .reopenedByOwner _ _ _ => (.reopenedRisk, [], [], none, none)
    { source := source
      kind := kind
      forms := forms
      bounds := bounds
      landedCommit := landedCommit
      expiryTrigger := expiryTrigger
      totalDistinctOccurrences := r.totalDistinctOccurrences
      unacknowledgedChurn := r.unacknowledgedChurn
      churnThreshold := some r.churnThreshold
      chronicChurnActive := r.isChronicChurnActive
      hasRecurred := r.hasRecurred
      requiresOwnerResolution := r.requiresOwnerResolution }

end

end VandVCore
