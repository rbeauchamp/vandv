module

public import VandVCore.Step.Proposals

namespace VandVCore

@[expose] public section

def mkPendingEffectAtSeq
    (repo : RepoId)
    (runId : RunId)
    (nextSeq : Nat)
    (tag : EffectTag)
    (cmd : EffectCommand) : PendingEffect :=
  { idempotencyKey := IdempotencyKey.derive repo runId nextSeq tag
    command := cmd }

def validateWorktreeId (wtId : String) : Except DomainRejection String :=
  let trimmed := trimStr wtId
  if trimmed.isEmpty then
    .error (.authorityRejected (.emptyValue "worktreeId"))
  else if hasForbiddenControl wtId false then
    .error (.authorityRejected (.controlCharacters "worktreeId"))
  else
    .ok trimmed

def activeWorktreeId? (br : BranchRunState) : Option String :=
  match br.custody with
  | some (.pipelineOwned w _ _ _) => some w
  | some (.pushInProgress w _ _ _) => some w
  | some (.strandedRecoverable w _ _ _) => some w
  | _ => none

def requireActiveWorktreeId (br : BranchRunState) : Except DomainRejection String :=
  match activeWorktreeId? br with
  | some w => validateWorktreeId w
  | none => .error (.internalInvariantViolation "missing active pipeline worktreeId in custody state")

def requireCleanPipelineCustody (br : BranchRunState) : Except DomainRejection String :=
  match br.custody with
  | some (.pipelineOwned w _ _ .clean) => validateWorktreeId w
  | some (.pipelineOwned _ _ _ cl) =>
    .error (.authorityRejected (.worktreeNotClean (reprStr cl)))
  | _ =>
    .error (.authorityRejected (.worktreeNotClean "clean pipeline-owned worktree custody required"))

def updateCustodyHead
    (custody : Option WorktreeCustodyState)
    (submittedHead : CommitSha)
    (newHead : CommitSha)
    (cleanliness : WorktreeCleanliness) : Option WorktreeCustodyState :=
  match custody with
  | some (.pipelineOwned w sub _ _) => some (.pipelineOwned w sub newHead cleanliness)
  | some (.pushInProgress w _ _ _) => some (.pipelineOwned w submittedHead newHead cleanliness)
  | some (.strandedRecoverable w _ _ _) => some (.pipelineOwned w submittedHead newHead cleanliness)
  | some (.userOwned _) => some (.userOwned newHead)
  | some (.custodyReturned _ arch) => some (.custodyReturned newHead arch)
  | none => none

def degradeCustodyCleanliness
    (custody : Option WorktreeCustodyState)
    (submittedHead : CommitSha) : Option WorktreeCustodyState :=
  match custody with
  | some (.pipelineOwned w sub cur _) => some (.pipelineOwned w sub cur .unreadableStatus)
  | some (.pushInProgress w cur _ _) => some (.pipelineOwned w submittedHead cur .unreadableStatus)
  | some (.strandedRecoverable w cur _ _) => some (.pipelineOwned w submittedHead cur .unreadableStatus)
  | some (.userOwned h) => some (.userOwned h)
  | some (.custodyReturned h arch) => some (.custodyReturned h arch)
  | none => none

def restorePipelineCustodyFromPush
    (custody : Option WorktreeCustodyState)
    (submittedHead : CommitSha)
    (headSha : CommitSha) : Option WorktreeCustodyState :=
  match custody with
  | some (.pushInProgress w _ _ _) => some (.pipelineOwned w submittedHead headSha .clean)
  | some (.strandedRecoverable w _ _ _) => some (.pipelineOwned w submittedHead headSha .clean)
  | some (.pipelineOwned w sub cur cl) => some (.pipelineOwned w sub cur cl)
  | some (.userOwned h) => some (.userOwned h)
  | some (.custodyReturned h arch) => some (.custodyReturned h arch)
  | none => none

def resolveStepNeutralization
    (pol : TrustedPolicySnapshot)
    (turnKind : AgentTurnKind)
    (wtId : String) : Except DomainRejection NeutralizationDecision :=
  let probe : RawAgentNeutralizationProbe :=
    { disableProjectSettings := pol.disableProjectSettings
      turnKind := turnKind
      hasIsolatedEmptyCwd := true
      cwdInsideTargetRepo := false
      ancestorHasWorkspaceMarker := false
      detectedAncestorMarkers := []
      usesCheckoutOverlay := false
      isResumedSession := false
      hasNonAllowlistedFlag := false
      targetWorktreeRel := wtId
      allowlistedFlags := [] }
  match decideAgentNeutralization probe with
  | .ok dec => .ok dec
  | .error err => .error (.authorityRejected err)

def changeIntentsOf (br : BranchRunState) : List (ChangeId × NonVacuousIntent) :=
  br.changes.map fun c => (c.changeId, c.intent)

def checkStepCommands (br : BranchRunState) (step : CheckStep) (headSha : CommitSha) :
    Except DomainRejection (List EffectCommand) :=
  match br.policy with
  | none => .error .policyNotLoaded
  | some pol =>
    let intents := changeIntentsOf br
    match step with
    | .rebase =>
      let cmd :=
        match pol.rebaseStrategy with
        | .rebase => "git rebase"
        | .merge => "git merge"
      .ok [.runTrustedCommand br.runId .rebase cmd]
    | .review =>
      match requireActiveWorktreeId br with
      | .error err => .error err
      | .ok wtId =>
        match resolveStepNeutralization pol .readOnlyReview wtId with
        | .error err => .error err
        | .ok neut => .ok [.invokeNeutralizedAgent ⟨br.runId, .readOnlyReview, neut, headSha, intents, false⟩]
    | .document =>
      match requireActiveWorktreeId br with
      | .error err => .error err
      | .ok wtId =>
        match resolveStepNeutralization pol .readOnlyDocument wtId with
        | .error err => .error err
        | .ok neut => .ok [.invokeNeutralizedAgent ⟨br.runId, .readOnlyDocument, neut, headSha, intents, false⟩]
    | .verify =>
      match requireActiveWorktreeId br with
      | .error err => .error err
      | .ok wtId =>
        match resolveStepNeutralization pol .readOnlyVerify wtId with
        | .error err => .error err
        | .ok neut =>
          let fastPath := noSurfaceFastPathQualifies pol br.lastObservedChangedPaths
          let agentCmd := EffectCommand.invokeNeutralizedAgent ⟨br.runId, .readOnlyVerify, neut, headSha, intents, fastPath⟩
          let listCmds : List EffectCommand :=
            match pol.testsAsEvidence with
            | .forbid (some listCmd) _ => [.runTrustedCommand br.runId .verify listCmd]
            | _ => []
          let verifyCmds : List EffectCommand :=
            match pol.commands.verify with
            | some cmd => [.runTrustedCommand br.runId .verify cmd]
            | none => []
          .ok (listCmds ++ verifyCmds ++ [agentCmd])
    | .lint =>
      match pol.commands.lint with
      | some cmd => .ok [.runTrustedCommand br.runId .lint cmd]
      | none =>
        match pol.commands.format with
        | some fmt => .ok [.runTrustedCommand br.runId .lint fmt]
        | none =>
          match requireActiveWorktreeId br with
          | .error err => .error err
          | .ok wtId =>
            match resolveStepNeutralization pol .readOnlyLint wtId with
            | .error err => .error err
            | .ok neut => .ok [.invokeNeutralizedAgent ⟨br.runId, .readOnlyLint, neut, headSha, intents, false⟩]

def enterFirstPrinciplesRCA
    (br : BranchRunState)
    (openIds : NonEmptyList DefectId)
    (pendingRecheck : List CheckStep)
    (headSha : CommitSha)
    (nowMs : Nat) : Except DomainRejection (BranchRunState × List EffectCommand) :=
  match br.policy with
  | none => .error .policyNotLoaded
  | some pol =>
    match requireActiveWorktreeId br with
    | .error err => .error err
    | .ok wtId =>
      match resolveStepNeutralization pol .readOnlyRca wtId with
      | .error err => .error err
      | .ok neut =>
        let cmd := EffectCommand.invokeNeutralizedAgent ⟨br.runId, .readOnlyRca, neut, headSha, changeIntentsOf br, false⟩
        .ok
          ({ br with
             phase := .firstPrinciplesRCA openIds (normalizeCheckSteps pendingRecheck) headSha
             stepResumeAttempts := 0
             stepStartedAtMs := nowMs
             lastActivityAtMs := nowMs }, [cmd])

def emitRepairCommitEffect
    (ledger : RepoLedger)
    (nextSeq : Nat)
    (br : BranchRunState)
    (repairStep : CheckStep)
    (fixerActor : ActorId)
    (baseHead : CommitSha)
    (nextRecheck : List CheckStep)
    (nowMs : Nat) : Except DomainRejection (RepoLedger × BranchRunState × List EffectCommand) :=
  match br.policy with
  | none => .error .policyNotLoaded
  | some pol =>
    match requireCleanPipelineCustody br with
    | .error err => .error err
    | .ok wtId =>
      let (led1, br1) := recordFixerOnRun ledger br fixerActor
      let turnKind := AgentTurnKind.fixerRepair repairStep fixerActor
      match resolveStepNeutralization pol turnKind wtId with
      | .error err => .error err
      | .ok neut =>
        let normRecheck := normalizeCheckSteps nextRecheck
        let cmd := EffectCommand.invokeNeutralizedAgent ⟨br1.runId, turnKind, neut, baseHead, changeIntentsOf br1, false⟩
        let pend := mkPendingEffectAtSeq led1.repo br1.runId nextSeq .repairCommit cmd
        .ok (led1,
          { br1 with
            phase := .awaitingEffect pend (.afterRepairCommit baseHead normRecheck fixerActor)
            reconcileAttempts := 0
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            roundStartedAtMs := nowMs
            lastActivityAtMs := nowMs }, [pend.command])

def autoFixBudgetForStep (budgets : AutoFixBudgets) : CheckStep → Nat
  | .rebase => 0
  | .review => budgets.review
  | .document => budgets.document
  | .verify => budgets.verify
  | .lint => budgets.lint

def autoFixUsedForStep (used : AutoFixBudgets) : CheckStep → Nat
  | .rebase => 0
  | .review => used.review
  | .document => used.document
  | .verify => used.verify
  | .lint => used.lint

def bumpAutoFixUsed (used : AutoFixBudgets) : CheckStep → AutoFixBudgets
  | .rebase => used
  | .review => { used with review := used.review + 1 }
  | .document => { used with document := used.document + 1 }
  | .verify => { used with verify := used.verify + 1 }
  | .lint => { used with lint := used.lint + 1 }

def inferRepairStep (rem : List CheckStep) : CheckStep :=
  match (normalizeCheckSteps rem).filter (· != .rebase) with
  | st :: _ => st
  | [] => .review

def resetRoundIfWorking (nowMs : Nat) (br : BranchRunState) : BranchRunState :=
  if br.phase.isWorking then { br with roundStartedAtMs := nowMs } else br

def finalizeTransition
    (s : KernelState)
    (ledger' : RepoLedger)
    (br' : BranchRunState)
    (nowMs : Nat)
    (cmds : List EffectCommand) : StepJournalDisposition :=
  let s' : KernelState :=
    { ledger := ledger'
      seqNo := s.seqNo + 1
      lastTimestampMs := nowMs
      branchRuns := upsertBranchRun s.branchRuns { br' with lastActivityAtMs := nowMs } }
  .appended s' cmds

def enterSweepStep
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (nextSeq : Nat)
    (br : BranchRunState)
    (pendingRecheck : List CheckStep)
    (headSha : CommitSha)
    (nowMs : Nat) : Except DomainRejection (RepoLedger × BranchRunState × List EffectCommand) :=
  let norm := normalizeCheckSteps pendingRecheck
  match nextSweepStep? norm with
  | some .rebase =>
    match br.policy with
    | none => .error .policyNotLoaded
    | some pol =>
      let cmdStr :=
        match pol.rebaseStrategy with
        | .rebase => "git rebase"
        | .merge => "git merge"
      let pend := mkPendingEffectAtSeq ledger.repo br.runId nextSeq .sweepRebase (.runTrustedCommand br.runId .rebase cmdStr)
      .ok (ledger,
        { br with
          phase := .awaitingEffect pend (.afterRebase headSha norm)
          reconcileAttempts := 0
          stepResumeAttempts := 0
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }, [pend.command])
  | some nextSt =>
    match checkStepCommands br nextSt headSha with
    | .error err => .error err
    | .ok cmds =>
      .ok (ledger,
        { br with
          phase := .sweeping nextSt norm headSha
          stepResumeAttempts := 0
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }, cmds)
  | none =>
    match commitStagedClosures allBranchRuns ledger br headSha with
    | .error err => .error err
    | .ok (.needsRepair rs) =>
      .ok (ledger,
        { br with
          phase := .parkedForOwner rs (.resumeTwoPartClosure headSha CheckStep.allCore)
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }, [])
    | .ok (.needsVerifyUpstream src forms landedSha certRec churnAck) =>
      let cmd := EffectCommand.verifyUpstreamCommit br.runId ledger.repo src landedSha headSha
      let pend := mkPendingEffectAtSeq ledger.repo br.runId nextSeq .verifyUpstreamCommit cmd
      let tgt := EffectResumeTarget.afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha []
      .ok (ledger,
        { br with
          phase := .awaitingEffect pend tgt
          reconcileAttempts := 0
          stepResumeAttempts := 0
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }, [pend.command])
    | .ok (.committed ledgerC brC stagedPrs) =>
      let unresolved := (stagedPrs ++ collectUnresolvedParkingReasons ledgerC.sm1 brC.defects).eraseDups
      match NonEmptyList.ofList? unresolved with
      | some rs =>
        .ok (ledgerC,
          { brC with
            phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }, [])
      | none =>
        let cmd := EffectCommand.preparePublishFacts brC.runId ledgerC.repo brC.branch headSha
        let pend := mkPendingEffectAtSeq ledgerC.repo brC.runId nextSeq .preparePublishFacts cmd
        .ok (ledgerC,
          { brC with
            phase := .awaitingEffect pend (.afterPublishFacts headSha)
            reconcileAttempts := 0
            stepResumeAttempts := 0
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }, [pend.command])

def dispatchResumeRepair
    (s : KernelState)
    (ledger : RepoLedger)
    (nextSeq : Nat)
    (br : BranchRunState)
    (headSha : CommitSha)
    (normRem : List CheckStep)
    (nowMs : Nat)
    (enforceAutoFixBudget : Bool)
    (acc : StagedFoldAcc) :
    Except DomainRejection (RepoLedger × BranchRunState × List EffectCommand) :=
  match br.policy with
  | none => .error .policyNotLoaded
  | some pol =>
    let repairStep := inferRepairStep normRem
    let (usedStepRounds, maxRounds) :=
      match repairStep with
      | .verify => (br.verifyRepairRounds, pol.verifyMaxFixRounds)
      | _ => (br.reviewRepairRounds, pol.reviewMaxFixRounds)
    let chargeAutoFix :=
      enforceAutoFixBudget &&
      (acc.anyNonOwnerRepair ||
       br.stagedClosures.any (fun p => !(p.certifierRecord.wasOwnerAuthority && p.certifierRecord.origin == .explicitInteractive)))
    if pol.disableProjectSettings then
      let pr := ParkingReason.externalFixRequired repairStep
        "in-gate fixer turn disabled under disable_project_settings; apply fix externally and resume"
      .ok (ledger,
        { br with
          phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeTwoPartClosure headSha normRem)
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }, [])
    else if chargeAutoFix && autoFixUsedForStep br.autoFixUsed repairStep >= autoFixBudgetForStep pol.autoFixBudgets repairStep then
      let pr := ParkingReason.autoFixBudgetExhausted repairStep
      .ok (ledger,
        { br with
          phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeTwoPartClosure headSha normRem)
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }, [])
    else if usedStepRounds + 1 > maxRounds then
      let pr := ParkingReason.boundedEffortExhausted repairStep
      .ok (ledger,
        { br with
          phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeTwoPartClosure headSha normRem)
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }, [])
    else
      match acc.firstFixer? with
      | some fixer =>
        let sCheck : KernelState := { s with ledger := ledger, branchRuns := upsertBranchRun s.branchRuns br }
        match validateActorsCompatibleWithExistingCertifiers sCheck (br.changes.map (·.changeId)) [fixer] (some (br, br.stagedClosures)) with
        | .error (.authorityRejected (.authorFixerConflict a)) =>
          let pr := ParkingReason.checkerProtocolViolation .verify
            s!"staged repair fixer conflicts with active certifiers ({a})"
          .ok (ledger,
            { br with
              stagedClosures := br.stagedClosures.filter fun p => p.fixerActor != some fixer
              phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeTwoPartClosure headSha CheckStep.allCore)
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs }, [])
        | .error e => .error e
        | .ok () =>
          let b1 :=
            match repairStep with
            | .verify => { br with verifyRepairRounds := br.verifyRepairRounds + 1 }
            | _ => { br with reviewRepairRounds := br.reviewRepairRounds + 1 }
          let brBumped :=
            if chargeAutoFix then { b1 with autoFixUsed := bumpAutoFixUsed b1.autoFixUsed repairStep }
            else b1
          emitRepairCommitEffect ledger nextSeq brBumped repairStep fixer headSha CheckStep.allCore nowMs
      | none =>
        let reasons := acc.repairDefectIds.eraseDups.map ParkingReason.missingTwoPartClosure
        let rs := (NonEmptyList.ofList? reasons).getD (NonEmptyList.singleton (.checkerProtocolViolation .verify "instance closure required"))
        .ok (ledger,
          { br with
            phase := .parkedForOwner rs (.resumeTwoPartClosure headSha CheckStep.allCore)
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }, [])

def resumeAfterTwoPartUpdate
    (s : KernelState)
    (ledger : RepoLedger)
    (nextSeq : Nat)
    (br : BranchRunState)
    (headSha : CommitSha)
    (rem : List CheckStep)
    (nowMs : Nat)
    (preservedEffortReasons : List ParkingReason := [])
    (enforceAutoFixBudget : Bool := true)
    (alreadySweptClean : Bool := false) :
    Except DomainRejection (RepoLedger × BranchRunState × List EffectCommand) :=
  if br.stagedClosures.isEmpty then
    let unresolved := (preservedEffortReasons ++ collectUnresolvedParkingReasons ledger.sm1 br.defects).eraseDups
    match NonEmptyList.ofList? unresolved with
    | some rs =>
      .ok (ledger,
        { br with
          phase := .parkedForOwner rs (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
          stepStartedAtMs := nowMs
          lastActivityAtMs := nowMs }, [])
    | none =>
      enterSweepStep s.branchRuns ledger nextSeq br rem headSha nowMs
  else
    let normRem := normalizeCheckSteps rem
    let ordered := orderProposalsForEval br.stagedClosures
    match foldStagedProposals s.branchRuns ledger br headSha true [] (initStagedFoldAcc ledger br) ordered with
    | .error err => .error err
    | .ok acc =>
      let unresolved := (preservedEffortReasons ++ acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups
      match NonEmptyList.ofList? unresolved with
      | some rs =>
        .ok ({ ledger with sm1 := acc.expSm1s },
          { br with
            stagedClosures := br.stagedClosures.filter fun p => !acc.conflictingIds.contains p.defectId
            phase := .parkedForOwner rs (.resumeTwoPartClosure headSha normRem)
            stepStartedAtMs := nowMs
            lastActivityAtMs := nowMs }, [])
      | none =>
        match acc.firstUnverified? with
        | some (src, forms, landedSha, certRec, churnAck) =>
          let cmd := EffectCommand.verifyUpstreamCommit br.runId ledger.repo src landedSha headSha
          let pend := mkPendingEffectAtSeq ledger.repo br.runId nextSeq .verifyUpstreamCommit cmd
          let verifyRem := if normRem.isEmpty && !alreadySweptClean then CheckStep.allCore else normRem
          let tgt := EffectResumeTarget.afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha verifyRem
          .ok (ledger,
            { br with
              phase := .awaitingEffect pend tgt
              reconcileAttempts := 0
              stepStartedAtMs := nowMs
              lastActivityAtMs := nowMs }, [pend.command])
        | none =>
          if !acc.repairDefectIds.isEmpty then
            dispatchResumeRepair s ledger nextSeq br headSha normRem nowMs enforceAutoFixBudget acc
          else
            let needsFullRecheck :=
              normRem.isEmpty && !alreadySweptClean &&
              br.stagedClosures.any (stagedProposalNeedsFullRecheck ledger.repo br.defects)
            let nextRem := if needsFullRecheck then CheckStep.allCore else normRem
            enterSweepStep s.branchRuns ledger nextSeq br nextRem headSha nowMs

def advanceAfterCleanStep
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (nextSeq : Nat)
    (br : BranchRunState)
    (clearedStep : CheckStep)
    (pendingRecheck : List CheckStep)
    (headSha : CommitSha)
    (nowMs : Nat)
    (lintCoveredByThisVerify : Bool := false) :
    Except DomainRejection (RepoLedger × BranchRunState × List EffectCommand) :=
  let rem1 := removeCheckStep pendingRecheck clearedStep
  let rem2 := if lintCoveredByThisVerify then removeCheckStep rem1 .lint else rem1
  let br1 := { br with sweepsCompleted := br.sweepsCompleted + 1, stepResumeAttempts := 0 }
  enterSweepStep allBranchRuns ledger nextSeq br1 rem2 headSha nowMs

def handleCleanStepCompleted
    (s : KernelState)
    (nowMs : Nat)
    (nextSeq : Nat)
    (runId : RunId)
    (step : CheckStep)
    (headSha : CommitSha) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    match step with
    | .document | .lint =>
      match br.phase with
      | .sweeping activeStep pendingRecheck sweptHead =>
        if activeStep != step then
          .error (.invalidPhase (reprStr activeStep) (reprStr step))
        else if headSha != sweptHead then
          .error (.headMismatch sweptHead headSha)
        else
          match advanceAfterCleanStep s.branchRuns s.ledger nextSeq br step pendingRecheck headSha nowMs with
          | .error err => .error err
          | .ok (led', br', cmds) => .ok (finalizeTransition s led' br' nowMs cmds)
      | other => .error (.invalidPhase "sweeping" (reprStr other))
    | .rebase | .review | .verify =>
      .error (.invalidPhase "document or lint" (reprStr step))

def handlePass1AutoEditReported
    (s : KernelState)
    (nowMs : Nat)
    (nextSeq : Nat)
    (runId : RunId)
    (step : CheckStep)
    (kind : Pass1AutoEditKind)
    (headSha : CommitSha)
    (modifiedPaths : List String)
    (editorActor? : Option ActorId)
    (defectsIfFactual : List ConfirmedDefectFinding)
    (nonDefectFindings : List GateFinding) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    match br.policy with
    | none => .error .policyNotLoaded
    | some pol =>
      match step, kind with
      | .document, .documentFactualDefect
      | .lint, .lintFactualDefect
      | .lint, .deterministicMechanicalFormat =>
        match br.phase with
        | .sweeping activeStep pendingRecheck sweptHead =>
          if activeStep != step then
            .error (.invalidPhase (reprStr activeStep) (reprStr step))
          else if nonDefectFindings.any GateFinding.isConfirmedDefect then
            .error (.invalidPhase "nonDefectFindings without confirmedDefect" "confirmedDefect")
          else if (headSha != sweptHead || !modifiedPaths.isEmpty) && editorActor?.isNone then
            .error (.fixerActorRequired "pass1 auto-edit modifying paths or advancing HEAD requires explicit editorActor")
          else
            let ledObs := recordNonDefectFindings s.ledger nonDefectFindings
            let flakes := nonDefectFindings.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none
            let sObs : KernelState := { s with ledger := ledObs }
            let edRes : Except DomainRejection (RepoLedger × BranchRunState) :=
              match editorActor? with
              | some ed =>
                match validateActorsCompatibleWithExistingCertifiers sObs (br.changes.map (·.changeId)) [ed] with
                | .error err => .error err
                | .ok () => .ok (recordFixerOnRun ledObs br ed)
              | none => .ok (ledObs, br)
            match edRes with
            | .error err => .error err
            | .ok (ledEd, brEd) =>
              let br0 :=
                { brEd with
                  custody := updateCustodyHead brEd.custody brEd.submittedHead headSha .clean
                  verifiedUpstreamCommits := if headSha != sweptHead then [] else brEd.verifiedUpstreamCommits }
              let ingRes : Except DomainRejection (KernelState × BranchRunState × List DefectId) :=
                if !kind.emitsConfirmedDefect then
                  if !defectsIfFactual.isEmpty then
                    .error (.invalidPhase "deterministicMechanicalFormat without defect" "non-empty ConfirmedDefectFinding list")
                  else
                    .ok ({ sObs with ledger := ledEd }, br0, [])
                else
                  if defectsIfFactual.isEmpty then
                    .error .factualPass1MissingDefect
                  else
                    ingestConfirmedDefects sObs ledEd br0 sweptHead defectsIfFactual
              match ingRes with
              | .error err => .error err
              | .ok (sIng, br1, openIds) =>
                match NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
                | some protNel =>
                  let parkRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                  .ok (finalizeTransition sIng sIng.ledger
                    { br1 with
                      stagedClosures := []
                      phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                        (.resumeSweepStep step headSha parkRecheck)
                      stepStartedAtMs := nowMs } nowMs [])
                | none =>
                  let effectiveRecheck := if headSha != sweptHead then CheckStep.allCore else pendingRecheck
                  match NonEmptyList.ofList? openIds with
                  | some nel =>
                    match enterFirstPrinciplesRCA br1 nel effectiveRecheck headSha nowMs with
                    | .error err => .error err
                    | .ok (brRca, cmds) => .ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
                  | none =>
                    match flakes.head? with
                    | some fsrc =>
                      let flakeRecheck := if headSha != sweptHead then CheckStep.allCore else normalizeCheckSteps pendingRecheck
                      .ok (finalizeTransition sIng sIng.ledger
                        { br1 with
                          phase := .parkedForOwner (NonEmptyList.singleton (.unresolvedInfrastructureFlake step fsrc))
                            (.resumeSweepStep step headSha flakeRecheck)
                          stepStartedAtMs := nowMs } nowMs [])
                    | none =>
                      if headSha != sweptHead then
                        let brNext := if kind.emitsConfirmedDefect then { br1 with sweepsCompleted := br1.sweepsCompleted + 1 } else br1
                        match enterSweepStep sIng.branchRuns sIng.ledger nextSeq brNext CheckStep.allCore headSha nowMs with
                        | .error err => .error err
                        | .ok (led', br', cmds) => .ok (finalizeTransition sIng led' br' nowMs cmds)
                      else
                        match advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 step pendingRecheck headSha nowMs with
                        | .error err => .error err
                        | .ok (led', br', cmds) => .ok (finalizeTransition sIng led' br' nowMs cmds)
        | other => .error (.invalidPhase "sweeping" (reprStr other))
      | _, _ =>
        .error (.invalidPhase "document(factual) or lint(factual/deterministicMechanicalFormat)" s!"({reprStr step}, {reprStr kind})")

def handleReviewStepReported
    (s : KernelState)
    (nowMs : Nat)
    (nextSeq : Nat)
    (runId : RunId)
    (report : ReviewStepReport) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    match br.phase with
    | .sweeping .review pendingRecheck sweptHead =>
      if report.headSha != sweptHead then
        .error (.headMismatch sweptHead report.headSha)
      else
        match br.policy with
        | none => .error .policyNotLoaded
        | some pol =>
          let brWithPaths := { br with lastObservedChangedPaths := report.allChangedPaths.toList }
          let ledObs := recordNonDefectFindings s.ledger report.findings
          let confirmed := report.findings.filterMap fun | .confirmedDefect f => some f | _ => none
          let flakes := report.findings.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none
          let ingRes :=
            if !confirmed.isEmpty then
              ingestConfirmedDefects s ledObs brWithPaths report.headSha confirmed
            else
              .ok ({ s with ledger := ledObs }, brWithPaths, [])
          match ingRes with
          | .error err => .error err
          | .ok (sIng, br1, openIds) =>
            match NonEmptyList.ofList? openIds with
            | some nel =>
              match enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
              | .error err => .error err
              | .ok (brRca, cmds) => .ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
            | none =>
              match flakes.head? with
              | some fsrc =>
                let reason := ParkingReason.unresolvedInfrastructureFlake .review fsrc
                .ok (finalizeTransition sIng sIng.ledger
                  { br1 with
                    phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .review report.headSha pendingRecheck)
                    stepStartedAtMs := nowMs } nowMs [])
              | none =>
                let reviewable := computeTrustedReviewablePaths pol report.allChangedPaths.toList
                let uncovered := reviewable.filter (fun p => !report.reviewedPaths.contains p)
                if !uncovered.isEmpty then
                  .error (.cleanReviewMissingCoverage uncovered)
                else
                  match advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 .review pendingRecheck report.headSha nowMs with
                  | .error err => .error err
                  | .ok (led', br', cmds) => .ok (finalizeTransition sIng led' br' nowMs cmds)
    | other => .error (.invalidPhase "sweeping.review" (reprStr other))

def handleVerifyNoGo
    (s : KernelState)
    (ledObs : RepoLedger)
    (br : BranchRunState)
    (report : VerifyStepReport)
    (confirmed : List ConfirmedDefectFinding)
    (pendingRecheck : List CheckStep)
    (nowMs : Nat) : Except DomainRejection StepJournalDisposition :=
  if confirmed.isEmpty then
    let reason := ParkingReason.checkerProtocolViolation .verify "verify no-go emitted zero concrete confirmed defects"
    .ok (finalizeTransition s ledObs
      { br with
        phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .verify report.headSha pendingRecheck)
        stepStartedAtMs := nowMs } nowMs [])
  else
    match ingestConfirmedDefects s ledObs br report.headSha confirmed with
    | .error err => .error err
    | .ok (sIng, br1, openIds) =>
      match NonEmptyList.ofList? openIds with
      | some nel =>
        match enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
        | .error err => .error err
        | .ok (brRca, cmds) => .ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
      | none =>
        let reason := ParkingReason.checkerProtocolViolation .verify
          "verify no-go reported only previously excepted defects; explicit owner resolution required"
        .ok (finalizeTransition sIng sIng.ledger
          { br1 with
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .verify report.headSha pendingRecheck)
            stepStartedAtMs := nowMs } nowMs [])

def handleVerifyNoSurface
    (s : KernelState)
    (ledObs : RepoLedger)
    (pol : TrustedPolicySnapshot)
    (br : BranchRunState)
    (report : VerifyStepReport)
    (claims : List VerifyClaimStatus)
    (confirmed : List ConfirmedDefectFinding)
    (flakes : List String)
    (pendingRecheck : List CheckStep)
    (nextSeq nowMs : Nat) : Except DomainRejection StepJournalDisposition :=
  let forbidTests :=
    match pol.testsAsEvidence with
    | .forbid _ _ => true
    | .allow => false
  if claims.any VerifyClaimStatus.isLivePassOrFail then
    .error .verifyNoSurfaceWithLiveClaims
  else if forbidTests && report.unexpectedTestsDetected then
    .error .verifyUnexpectedTestsUnderForbid
  else
    let ingRes :=
      if !confirmed.isEmpty then ingestConfirmedDefects s ledObs br report.headSha confirmed
      else .ok ({ s with ledger := ledObs }, br, [])
    match ingRes with
    | .error err => .error err
    | .ok (sIng, br1, openIds) =>
      match NonEmptyList.ofList? openIds with
      | some nel =>
        match enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
        | .error err => .error err
        | .ok (brRca, cmds) => .ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
      | none =>
        match flakes.head? with
        | some fsrc =>
          let pr := ParkingReason.unresolvedInfrastructureFlake .verify fsrc
          .ok (finalizeTransition sIng sIng.ledger
            { br1 with
              phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeSweepStep .verify report.headSha pendingRecheck)
              stepStartedAtMs := nowMs } nowMs [])
        | none =>
          if pol.openClaims == .park && claims.any VerifyClaimStatus.isUntrackedOpen then
            let pr := ParkingReason.verifyUntrackedOpenClaim "open verify claim under no-surface lacks verified tracked_by blob path"
            .ok (finalizeTransition sIng sIng.ledger
              { br1 with
                phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeSweepStep .verify report.headSha pendingRecheck)
                stepStartedAtMs := nowMs } nowMs [])
          else if noSurfaceFastPathQualifies pol br1.lastObservedChangedPaths &&
                  pol.noSurfaceFastPath.requireReason && claims.isEmpty then
            let pr := ParkingReason.checkerProtocolViolation .verify "no_surface_fast_path requires at least one explicit reason claim"
            .ok (finalizeTransition sIng sIng.ledger
              { br1 with
                phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeSweepStep .verify report.headSha pendingRecheck)
                stepStartedAtMs := nowMs } nowMs [])
          else
            match pol.noSurface with
            | .proceed =>
              match advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 .verify pendingRecheck report.headSha nowMs with
              | .error err => .error err
              | .ok (led', br', cmds) => .ok (finalizeTransition sIng led' br' nowMs cmds)
            | .park =>
              let pr := ParkingReason.cleanVerifyNoSurface "verify reported clean no-surface under verify.no_surface: park"
              .ok (finalizeTransition sIng sIng.ledger
                { br1 with
                  phase := .parkedForOwner (NonEmptyList.singleton pr) (.clearVerifyNoSurface report.headSha pendingRecheck)
                  stepStartedAtMs := nowMs } nowMs [])

def handleVerifyGo
    (s : KernelState)
    (ledObs : RepoLedger)
    (pol : TrustedPolicySnapshot)
    (br : BranchRunState)
    (report : VerifyStepReport)
    (claims : NonEmptyList VerifyClaimStatus)
    (confirmed : List ConfirmedDefectFinding)
    (flakes : List String)
    (pendingRecheck : List CheckStep)
    (nextSeq nowMs : Nat) : Except DomainRejection StepJournalDisposition :=
  let forbidTests :=
    match pol.testsAsEvidence with
    | .forbid _ _ => true
    | .allow => false
  if claims.toList.any VerifyClaimStatus.isFail then
    .error .verifyFailClaimWithNonNoGo
  else if !claims.toList.any VerifyClaimStatus.isPrimaryEvidence then
    .error .verifyGoMissingPrimaryEvidence
  else if forbidTests && report.unexpectedTestsDetected then
    .error .verifyUnexpectedTestsUnderForbid
  else
    let ingRes :=
      if !confirmed.isEmpty then ingestConfirmedDefects s ledObs br report.headSha confirmed
      else .ok ({ s with ledger := ledObs }, br, [])
    match ingRes with
    | .error err => .error err
    | .ok (sIng, br1, openIds) =>
      match NonEmptyList.ofList? openIds with
      | some nel =>
        match enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
        | .error err => .error err
        | .ok (brRca, cmds) => .ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
      | none =>
        if pol.openClaims == .park && claims.toList.any VerifyClaimStatus.isUntrackedOpen then
          let pr := ParkingReason.verifyUntrackedOpenClaim "open verify claim lacks verified tracked_by blob path"
          .ok (finalizeTransition sIng sIng.ledger
            { br1 with
              phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeSweepStep .verify report.headSha pendingRecheck)
              stepStartedAtMs := nowMs } nowMs [])
        else
          match flakes.head? with
          | some fsrc =>
            let pr := ParkingReason.unresolvedInfrastructureFlake .verify fsrc
            .ok (finalizeTransition sIng sIng.ledger
              { br1 with
                phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeSweepStep .verify report.headSha pendingRecheck)
                stepStartedAtMs := nowMs } nowMs [])
          | none =>
            let lintCovered :=
              pol.lintCoveredByVerify &&
              pol.commands.verify.isSome &&
              pol.commands.lint.isNone &&
              pol.commands.format.isNone
            match advanceAfterCleanStep sIng.branchRuns sIng.ledger nextSeq br1 .verify pendingRecheck report.headSha nowMs lintCovered with
            | .error err => .error err
            | .ok (led', br', cmds) => .ok (finalizeTransition sIng led' br' nowMs cmds)

def handleVerifyInconclusive
    (s : KernelState)
    (ledObs : RepoLedger)
    (br : BranchRunState)
    (report : VerifyStepReport)
    (reason : String)
    (confirmed : List ConfirmedDefectFinding)
    (pendingRecheck : List CheckStep)
    (nowMs : Nat) : Except DomainRejection StepJournalDisposition :=
  let ingRes :=
    if !confirmed.isEmpty then ingestConfirmedDefects s ledObs br report.headSha confirmed
    else .ok ({ s with ledger := ledObs }, br, [])
  match ingRes with
  | .error err => .error err
  | .ok (sIng, br1, openIds) =>
    match NonEmptyList.ofList? openIds with
    | some nel =>
      match enterFirstPrinciplesRCA br1 nel pendingRecheck report.headSha nowMs with
      | .error err => .error err
      | .ok (brRca, cmds) => .ok (finalizeTransition sIng sIng.ledger brRca nowMs cmds)
    | none =>
      let pr := ParkingReason.verifyInconclusive reason
      .ok (finalizeTransition sIng sIng.ledger
        { br1 with
          phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeSweepStep .verify report.headSha pendingRecheck)
          stepStartedAtMs := nowMs } nowMs [])

def handleVerifyStepReported
    (s : KernelState)
    (nowMs : Nat)
    (nextSeq : Nat)
    (runId : RunId)
    (report : VerifyStepReport) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    match br.phase with
    | .sweeping .verify pendingRecheck sweptHead =>
      if report.headSha != sweptHead then
        .error (.headMismatch sweptHead report.headSha)
      else
        match br.policy with
        | none => .error .policyNotLoaded
        | some pol =>
          let ledObs := recordNonDefectFindings s.ledger report.findings
          let confirmed := report.findings.filterMap fun | .confirmedDefect f => some f | _ => none
          let flakes := report.findings.filterMap fun | .infrastructureFlake _ _ src _ => some src | _ => none
          match report.verdict with
          | .noGo _ =>
            handleVerifyNoGo s ledObs br report confirmed pendingRecheck nowMs
          | .inconclusive reason =>
            handleVerifyInconclusive s ledObs br report reason confirmed pendingRecheck nowMs
          | .noSurface claims =>
            handleVerifyNoSurface s ledObs pol br report claims confirmed flakes pendingRecheck nextSeq nowMs
          | .go claims _ =>
            handleVerifyGo s ledObs pol br report claims confirmed flakes pendingRecheck nextSeq nowMs
    | other => .error (.invalidPhase "sweeping.verify" (reprStr other))

def applyImmediateOwnerProposals
    (baseBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (sweptHead : CommitSha) :
    List PersistedClosureProposal → Except DomainRejection (RepoLedger × BranchRunState)
  | [] => .ok (ledger, br)
  | imm :: rest =>
    match evaluateSingleProposal (upsertBranchRun baseBranchRuns br) ledger br sweptHead br.defects ledger.sm1 ledger.sm1 imm with
    | .error err => .error err
    | .ok res =>
      if !res.parkReasons.isEmpty || res.needsRepairCommit || res.unverifiedCommit?.isSome then
        .error (.internalInvariantViolation
          s!"immediate owner proposal for {imm.defectId.value} did not close cleanly against committed state")
      else
        let l' := { ledger with sm1 := res.sm1s }
        let b' :=
          { br with
            defects := res.defects
            passedWithOverride := hasActiveShippedException res.defects || br.ciOverrideRationale.isSome }
        applyImmediateOwnerProposals baseBranchRuns l' b' sweptHead rest

def dispatchSubmitRepair
    (s : KernelState)
    (br : BranchRunState)
    (sweptHead : CommitSha)
    (pendingRecheck : List CheckStep)
    (nextSeq nowMs : Nat)
    (acc : StagedFoldAcc)
    (nextStaged : List PersistedClosureProposal) : Except DomainRejection StepJournalDisposition :=
  match br.policy with
  | none => .error .policyNotLoaded
  | some pol =>
    let repairStep := inferRepairStep pendingRecheck
    let chargeAutoFix :=
      acc.anyNewNonOwner ||
      nextStaged.any (fun p =>
        !(p.certifierRecord.wasOwnerAuthority && p.certifierRecord.origin == .explicitInteractive))
    let (usedStepRounds, maxRounds) :=
      match repairStep with
      | .verify => (br.verifyRepairRounds, pol.verifyMaxFixRounds)
      | _ => (br.reviewRepairRounds, pol.reviewMaxFixRounds)
    let parkReason? : Option ParkingReason :=
      if pol.disableProjectSettings then
        some (.externalFixRequired repairStep
          "in-gate fixer turn disabled under disable_project_settings; apply fix externally and resume")
      else if chargeAutoFix && autoFixUsedForStep br.autoFixUsed repairStep >= autoFixBudgetForStep pol.autoFixBudgets repairStep then
        some (.autoFixBudgetExhausted repairStep)
      else if usedStepRounds + 1 > maxRounds then
        some (.boundedEffortExhausted repairStep)
      else
        none
    match parkReason? with
    | some pr =>
      match applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
      | .error err => .error err
      | .ok (curLed, curBr) =>
        .ok (finalizeTransition s curLed
          { curBr with
            stagedClosures := nextStaged
            phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
            stepStartedAtMs := nowMs } nowMs [])
    | none =>
      match acc.firstFixer? with
      | none => .error (.fixerActorRequired "fixedBeforeLanding repair requires explicit fixerActor")
      | some fixer =>
        match applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
        | .error err => .error err
        | .ok (curLed, curBr) =>
          let postFixers := (fixer :: nextStaged.filterMap (·.fixerActor)).eraseDups
          let sPost : KernelState := { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns curBr }
          match validateActorsCompatibleWithExistingCertifiers sPost (curBr.changes.map (·.changeId)) postFixers (some (curBr, nextStaged)) with
          | .error err => .error err
          | .ok () =>
            let b1 :=
              match repairStep with
              | .verify => { curBr with verifyRepairRounds := curBr.verifyRepairRounds + 1 }
              | _ => { curBr with reviewRepairRounds := curBr.reviewRepairRounds + 1 }
            let b2 := if chargeAutoFix then { b1 with autoFixUsed := bumpAutoFixUsed b1.autoFixUsed repairStep } else b1
            let brBumped := { b2 with stagedClosures := nextStaged }
            match emitRepairCommitEffect curLed nextSeq brBumped repairStep fixer sweptHead CheckStep.allCore nowMs with
            | .error err => .error err
            | .ok (ledFix, brWait, cmds) => .ok (finalizeTransition s ledFix brWait nowMs cmds)

def parkSubmitProposals
    (s : KernelState)
    (br : BranchRunState)
    (sweptHead : CommitSha)
    (pendingRecheck : List CheckStep)
    (nowMs : Nat)
    (expSm1s : List SM1Record)
    (parkReasons : List ParkingReason)
    (specRs : NonEmptyList ParkingReason) : Except DomainRejection StepJournalDisposition :=
  let ledParked := { s.ledger with sm1 := expSm1s }
  let unresolvedRes :=
    if pendingRecheck.isEmpty then
      .ok (collectUnresolvedParkingReasons ledParked.sm1 br.defects)
    else
      collectUnresolvedWithStaged s.branchRuns ledParked br sweptHead br.stagedClosures
  match unresolvedRes with
  | .error err => .error err
  | .ok unresolved =>
    let finalReasons := (parkReasons ++ unresolved).eraseDups
    let finalRs := (NonEmptyList.ofList? finalReasons).getD specRs
    .ok (finalizeTransition s ledParked
      { br with
        phase := .parkedForOwner finalRs (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
        stepStartedAtMs := nowMs } nowMs [])

def handleSubmitClosureProposals
    (s : KernelState)
    (nowMs : Nat)
    (nextSeq : Nat)
    (runId : RunId)
    (proposals : NonEmptyList PersistedClosureProposal) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    let phaseInfo : Except DomainRejection (List ParkingReason × List CheckStep × CommitSha) :=
      match br.phase with
      | .firstPrinciplesRCA _ rem h => .ok ([], rem, h)
      | .parkedForOwner rs (.resumeTwoPartClosure h rem) => .ok (rs.toList, rem, h)
      | other => .error (.invalidPhase "firstPrinciplesRCA or parkedForOwner(resumeTwoPartClosure)" (reprStr other))
    match phaseInfo with
    | .error err => .error err
    | .ok (priorReasons, pendingRecheck, sweptHead) =>
      let wasParked : Bool := br.phase.isParked
      let propIds := proposals.toList.map (·.defectId)
      if propIds.eraseDups.length != propIds.length then
        .error (.duplicateDefectProposal "duplicate defectId within submitClosureProposals batch")
      else
        let priorEffortReasons := priorReasons.filter fun
          | .boundedEffortExhausted _ | .autoFixBudgetExhausted _ | .externalFixRequired _ _ => true
          | _ => false
        let priorStaged := br.stagedClosures.filter fun p => !propIds.contains p.defectId
        let combined := orderProposalsForEval (priorStaged ++ proposals.toList)
        let fixersCheck :=
          allExcept
            (fun prop =>
              match prop.fixerActor with
              | some fx => validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fx] (some (br, combined))
              | none => .ok ())
            combined
        match fixersCheck with
        | .error err => .error err
        | .ok () =>
          match foldStagedProposals s.branchRuns s.ledger br sweptHead false propIds (initStagedFoldAcc s.ledger br) combined with
          | .error err => .error err
          | .ok acc =>
            if !priorEffortReasons.isEmpty && acc.anyNewNonOwner then
              let unresolvedRes :=
                if pendingRecheck.isEmpty then .ok (collectUnresolvedParkingReasons s.ledger.sm1 br.defects)
                else collectUnresolvedWithStaged s.branchRuns s.ledger br sweptHead br.stagedClosures
              match unresolvedRes with
              | .error err => .error err
              | .ok unresolved =>
                let keptReasons := (priorEffortReasons ++ unresolved).eraseDups
                let rs := (NonEmptyList.ofList? keptReasons).getD (NonEmptyList.singleton (.boundedEffortExhausted .review))
                .ok (finalizeTransition s s.ledger
                  { br with
                    phase := .parkedForOwner rs (.resumeTwoPartClosure sweptHead (normalizeCheckSteps pendingRecheck))
                    stepStartedAtMs := nowMs } nowMs [])
            else
              let allReasons := (acc.parkReasons ++ collectUnresolvedParkingReasons acc.sm1s acc.defs).eraseDups
              match NonEmptyList.ofList? allReasons with
              | some specRs =>
                parkSubmitProposals s br sweptHead pendingRecheck nowMs acc.expSm1s acc.parkReasons specRs
              | none =>
                let nextStaged := orderProposalsForEval acc.stagedProps
                match acc.firstUnverified? with
                | some (src, forms, landedSha, certRec, churnAck) =>
                  match applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                  | .error err => .error err
                  | .ok (curLed, curBr) =>
                    let stagedFixers := (nextStaged.filterMap (·.fixerActor)).eraseDups
                    let postFixCheck :=
                      if stagedFixers.isEmpty then .ok ()
                      else
                        let sPost : KernelState := { s with ledger := curLed, branchRuns := upsertBranchRun s.branchRuns curBr }
                        validateActorsCompatibleWithExistingCertifiers sPost (curBr.changes.map (·.changeId)) stagedFixers (some (curBr, nextStaged))
                    match postFixCheck with
                    | .error err => .error err
                    | .ok () =>
                      let cmd := EffectCommand.verifyUpstreamCommit curBr.runId curLed.repo src landedSha sweptHead
                      let pend := mkPendingEffectAtSeq curLed.repo curBr.runId nextSeq .verifyUpstreamCommit cmd
                      let verifyRem := if !acc.repairDefectIds.isEmpty && !pendingRecheck.isEmpty then pendingRecheck else CheckStep.allCore
                      let tgt := EffectResumeTarget.afterVerifyUpstreamCommit src forms landedSha certRec churnAck sweptHead verifyRem
                      .ok (finalizeTransition s curLed
                        { curBr with
                          stagedClosures := nextStaged
                          phase := .awaitingEffect pend tgt
                          reconcileAttempts := 0
                          stepStartedAtMs := nowMs
                          roundStartedAtMs := if wasParked then nowMs else curBr.roundStartedAtMs } nowMs [pend.command])
                | none =>
                  if !acc.repairDefectIds.isEmpty then
                    dispatchSubmitRepair s br sweptHead pendingRecheck nextSeq nowMs acc nextStaged
                  else
                    match applyImmediateOwnerProposals s.branchRuns s.ledger br sweptHead acc.immediateOwnerProps with
                    | .error err => .error err
                    | .ok (curLed, curBr) =>
                      let brWithStaged := { curBr with stagedClosures := nextStaged }
                      let needsFullRecheck :=
                        pendingRecheck.isEmpty &&
                        nextStaged.any (stagedProposalNeedsFullRecheck curLed.repo curBr.defects)
                      let nextRecheck := if needsFullRecheck then CheckStep.allCore else pendingRecheck
                      match enterSweepStep s.branchRuns curLed nextSeq brWithStaged nextRecheck sweptHead nowMs with
                      | .error err => .error err
                      | .ok (led', br', cmds) =>
                        let brFinal := if wasParked then resetRoundIfWorking nowMs br' else br'
                        .ok (finalizeTransition s led' brFinal nowMs cmds)

end

end VandVCore
