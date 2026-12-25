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
      | .awaitingEffect p (.afterRebase _ rem) => (.working, some .rebase, rem, some p.idempotencyKey, [])
      | .awaitingEffect p (.afterRepairCommit _ rem _) => (.working, none, rem, some p.idempotencyKey, [])
      | .awaitingEffect p (.afterVerifyUpstreamCommit _ _ _ _ _ _ rem) => (.working, some .verify, rem, some p.idempotencyKey, [])
      | .awaitingEffect p _ => (.working, none, [], some p.idempotencyKey, [])
      | .sweeping st rem _ => (.working, some st, rem, none, [])
      | .firstPrinciplesRCA _ rem _ => (.working, none, rem, none, [])
      | .awaitingCI _ _ => (.working, none, [], none, [])
      | .parkedForOwner rs (.clearVerifyNoSurface _ rem) => (.parked, some .verify, rem, none, rs.toList)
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
  let totalRework := s.branchRuns.foldl (fun acc br => acc + br.reviewRepairRounds + br.verifyRepairRounds) 0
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

structure WindowAccum where
  changeIds : List ChangeId
  defects : Nat
  rework : Nat
  escapes : Nat
  deriving DecidableEq

def countEntryConfirmedDefects : PersistedEvent → Nat
  | .reviewStepReported _ rep => (rep.findings.filter GateFinding.isConfirmedDefect).length
  | .verifyStepReported _ rep => (rep.findings.filter GateFinding.isConfirmedDefect).length
  | .pass1AutoEditReported _ _ kind _ _ _ (some _) => if kind.emitsConfirmedDefect then 1 else 0
  | _ => 0

def countEntryFixRework : PersistedEvent → Nat
  | .effectCompleted _ (.repairCommitLanded _ _ _ _) => 1
  | .reconcilePendingEffect _ (.repairCommitObserved _ .clean (some _) _) => 1
  | .ownerDecided _ (.resumeAfterExternalFix _ _ _ _ _ _) => 1
  | _ => 0

def projectWindowFVMetrics (entries : List JournalEntry) (nowMs windowDays : Nat) : FVWindowMetrics :=
  let windowMs := windowDays * millisPerDay
  let cutoffMs := nowMs - windowMs
  let inWindow := entries.filter fun e => e.timestampMs >= cutoffMs && e.timestampMs <= nowMs
  let acc : WindowAccum := inWindow.foldl (fun st entry =>
    let newChanges :=
      match entry.event with
      | .enterChangeSet req => req.changes.toList.map (·.changeId)
      | _ => []
    let newEscapes :=
      match entry.event with
      | .recordGateEscape _ => 1
      | _ => 0
    { changeIds := (st.changeIds ++ newChanges).eraseDups
      defects := st.defects + countEntryConfirmedDefects entry.event
      rework := st.rework + countEntryFixRework entry.event
      escapes := st.escapes + newEscapes }) ⟨[], 0, 0, 0⟩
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

end

end VandVCore
