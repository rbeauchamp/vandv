module

public import VandVCore.Step.Publish

namespace VandVCore

@[expose] public section

def parkOnReconcileLimit
    (br : BranchRunState)
    (key : IdempotencyKey)
    (target : EffectResumeTarget)
    (nowMs : Nat) : BranchRunState :=
  let settled := br.settledEffects ++ [key]
  let (reason, resumeTgt) :=
    match target with
    | .afterPolicyLoad =>
      (ParkingReason.boundedEffortExhausted .rebase, ParkedResumeTarget.resumeWorktreePrepare br.submittedHead)
    | .afterWorktreePrepare =>
      (ParkingReason.boundedEffortExhausted .rebase, ParkedResumeTarget.resumeWorktreePrepare br.submittedHead)
    | .afterResweepWorktree parkedHead targetHead rem repairStep =>
      (ParkingReason.pushSafetyBlocked "author re-sweep worktree reconciliation retry limit exceeded",
        ParkedResumeTarget.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps rem) repairStep)
    | .afterRebase baseHead rem =>
      (ParkingReason.boundedEffortExhausted .rebase, ParkedResumeTarget.resumeSweepStep .rebase baseHead (normalizeCheckSteps rem))
    | .afterRepairCommit baseHead rem _ =>
      let st := (nextSweepStep? rem).getD .review
      (ParkingReason.boundedEffortExhausted st, ParkedResumeTarget.resumeSweepStep st baseHead (normalizeCheckSteps rem))
    | .afterVerifyUpstreamCommit _ _ _ _ _ h rem =>
      (ParkingReason.boundedEffortExhausted .verify, ParkedResumeTarget.resumeTwoPartClosure h (normalizeCheckSteps rem))
    | .afterPublishFacts h =>
      (ParkingReason.pushSafetyBlocked "publish facts reconciliation retry limit exceeded", ParkedResumeTarget.resumePublish h)
    | .afterPrePushAttestation plan _ _ =>
      (ParkingReason.pushSafetyBlocked "pre-push attestation reconciliation retry limit exceeded", ParkedResumeTarget.resumePublish plan.proposedHead)
    | .afterPush h _ _ =>
      (ParkingReason.pushSafetyBlocked "push reconciliation retry limit exceeded", ParkedResumeTarget.resumePublish h)
    | .afterPublishPR h =>
      (ParkingReason.pushSafetyBlocked "PR publish reconciliation retry limit exceeded", ParkedResumeTarget.resumePublish h)
    | .afterCleanup outcome =>
      (ParkingReason.pushSafetyBlocked "worktree cleanup reconciliation retry limit exceeded", ParkedResumeTarget.resumeCleanup outcome)
  { br with
    settledEffects := settled
    stagedClosures := []
    reconcileAttempts := 0
    phase := .parkedForOwner (NonEmptyList.singleton reason) resumeTgt
    stepStartedAtMs := nowMs
    lastActivityAtMs := nowMs }

def retryOrParkPendingEffect
    (s : KernelState)
    (br : BranchRunState)
    (key : IdempotencyKey)
    (pending : PendingEffect)
    (target : EffectResumeTarget)
    (nowMs : Nat) : StepJournalDisposition :=
  let landingBlock? : Option (NonEmptyList ParkingReason) :=
    match pending.command with
    | .preparePublishFacts _ _ _ _ | .writePrePushAttestation _ _ _ | .pushWithSafety _ _ =>
      NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 br.defects)
    | _ => none
  match landingBlock? with
  | some rs =>
    let headSha := currentHeadOfRun br
    let brParked :=
      { br with
        settledEffects := br.settledEffects ++ [key]
        reconcileAttempts := 0
        custody := restorePipelineCustodyFromPush br.custody br.submittedHead headSha
        phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
        stepStartedAtMs := nowMs
        lastActivityAtMs := nowMs }
    finalizeTransition s s.ledger brParked nowMs []
  | none =>
    if br.reconcileAttempts + 1 >= defaultMaxReconcileAttempts then
      let brParked := parkOnReconcileLimit br key target nowMs
      finalizeTransition s s.ledger brParked nowMs []
    else
      let brRetry := { br with reconcileAttempts := br.reconcileAttempts + 1, lastActivityAtMs := nowMs }
      finalizeTransition s s.ledger brRetry nowMs [pending.command]

def reconcileResweepObserved
    (s : KernelState)
    (nowMs : Nat)
    (br : BranchRunState)
    (key : IdempotencyKey)
    (pending : PendingEffect)
    (target : EffectResumeTarget)
    (parkedHead targetHead : CommitSha)
    (observedHead : CommitSha)
    (cleanliness : WorktreeCleanliness)
    (modifiedPaths : List String) : Except DomainRejection StepJournalDisposition :=
  if cleanliness != .clean then
    applyEffectCompleted s nowMs key (.resweepWorktreePrepared observedHead cleanliness false modifiedPaths)
  else if observedHead == targetHead then
    match br.policy.bind (·.commands.prepare) with
    | none =>
      applyEffectCompleted s nowMs key (.resweepWorktreePrepared observedHead .clean true modifiedPaths)
    | some _ =>
      let brObs :=
        { br with
          custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
          verifiedUpstreamCommits := [] }
      .ok (retryOrParkPendingEffect s brObs key pending target nowMs)
  else if observedHead == parkedHead then
    let brObs :=
      { br with
        custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness }
    .ok (retryOrParkPendingEffect s brObs key pending target nowMs)
  else
    applyEffectCompleted s nowMs key (.resweepWorktreePrepared observedHead .clean false modifiedPaths)

def reconcileRebaseObserved
    (s : KernelState)
    (nowMs : Nat)
    (br : BranchRunState)
    (key : IdempotencyKey)
    (pending : PendingEffect)
    (target : EffectResumeTarget)
    (baseHead : CommitSha)
    (pendingRecheck : List CheckStep)
    (observedHead : CommitSha)
    (cleanliness : WorktreeCleanliness)
    (targetBaseAnc custodyPres : Bool)
    (modifiedPaths : List String) : Except DomainRejection StepJournalDisposition :=
  let normRecheck := normalizeCheckSteps pendingRecheck
  if cleanliness != .clean then
    let parkRecheck := if observedHead != baseHead then CheckStep.allCore else normRecheck
    let reason := ParkingReason.pushSafetyBlocked s!"crashed rebase left unclean worktree: {reprStr cleanliness}"
    .ok (finalizeTransition s s.ledger
      { br with
        settledEffects := br.settledEffects ++ [key]
        stagedClosures := []
        verifiedUpstreamCommits := if observedHead != baseHead then [] else br.verifiedUpstreamCommits
        reconcileAttempts := 0
        custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
        phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .rebase observedHead parkRecheck)
        stepStartedAtMs := nowMs } nowMs [])
  else if observedHead != baseHead then
    if targetBaseAnc && custodyPres then
      applyEffectCompleted s nowMs key (.rebaseCompleted observedHead .clean true true modifiedPaths)
    else
      let reason := ParkingReason.pushSafetyBlocked "crashed rebase head moved without verified target-base ancestry or custody preservation"
      .ok (finalizeTransition s s.ledger
        { br with
          settledEffects := br.settledEffects ++ [key]
          stagedClosures := []
          verifiedUpstreamCommits := []
          reconcileAttempts := 0
          custody := updateCustodyHead br.custody br.submittedHead observedHead .clean
          phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .rebase observedHead CheckStep.allCore)
          stepStartedAtMs := nowMs } nowMs [])
  else
    .ok (retryOrParkPendingEffect s br key pending target nowMs)

def reconcilePushObserved
    (s : KernelState)
    (nowMs : Nat)
    (br : BranchRunState)
    (key : IdempotencyKey)
    (pending : PendingEffect)
    (target : EffectResumeTarget)
    (proposedHead : CommitSha)
    (remoteHead? : Option CommitSha) : Except DomainRejection StepJournalDisposition :=
  match remoteHead? with
  | some remoteSha =>
    if remoteSha == proposedHead then
      applyEffectCompleted s nowMs key (.pushSucceeded proposedHead)
    else
      match pending.command with
      | .pushWithSafety _ witness =>
        if witness.expectedRemoteHead == some remoteSha then
          .ok (retryOrParkPendingEffect s br key pending target nowMs)
        else
          applyEffectCompleted s nowMs key (.pushCasConflict remoteSha)
      | _ => .error (.incompatibleEffectOutcome "non-push command under afterPush target")
  | none =>
    match pending.command with
    | .pushWithSafety _ witness =>
      if witness.expectedRemoteHead.isNone then
        .ok (retryOrParkPendingEffect s br key pending target nowMs)
      else
        match requireActiveWorktreeId br with
        | .error err => .error err
        | .ok wtId =>
          let reason := ParkingReason.pushSafetyBlocked "remote ref externally deleted; CAS refused push retry"
          .ok (finalizeTransition s s.ledger
            { br with
              settledEffects := br.settledEffects ++ [key]
              reconcileAttempts := 0
              custody := some (.strandedRecoverable wtId proposedHead witness.archiveRef .diverged)
              phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumePublish proposedHead)
              stepStartedAtMs := nowMs } nowMs [])
    | _ => .error (.incompatibleEffectOutcome "non-push command under afterPush target")

def handleReconcilePendingEffect
    (s : KernelState)
    (nowMs : Nat)
    (key : IdempotencyKey)
    (observed : ObservedExternalFact) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s key.runId with
  | .error err => .error err
  | .ok br =>
    if br.settledEffects.contains key then
      .ok (.idempotentNoOp s)
    else if nowMs < s.lastTimestampMs then
      .error (.nonMonotonicTimestamp s.lastTimestampMs nowMs)
    else
      match br.phase with
      | .awaitingEffect pending target =>
        if pending.idempotencyKey != key then
          .error (.pendingEffectKeyMismatch pending.idempotencyKey key)
        else
          match target, observed with
          | .afterPolicyLoad, .policyObserved pol =>
            applyEffectCompleted s nowMs key (.policyLoaded pol)
          | .afterWorktreePrepare, .worktreeObserved wtId headSha cleanliness =>
            match validateWorktreeId wtId with
            | .error err => .error err
            | .ok cleanWtId =>
              if headSha != br.submittedHead then
                let reason := ParkingReason.pushSafetyBlocked
                  s!"observed worktree head {headSha.value} does not match submittedHead {br.submittedHead.value}"
                .ok (finalizeTransition s s.ledger
                  { br with
                    settledEffects := br.settledEffects ++ [key]
                    reconcileAttempts := 0
                    custody := some (.pipelineOwned cleanWtId br.submittedHead headSha cleanliness)
                    phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeWorktreePrepare br.submittedHead)
                    stepStartedAtMs := nowMs } nowMs [])
              else
                applyEffectCompleted s nowMs key (.worktreePrepared cleanWtId headSha cleanliness)
          | .afterWorktreePrepare, .worktreeMissing =>
            .ok (retryOrParkPendingEffect s br key pending target nowMs)
          | .afterResweepWorktree parkedHead targetHead _ _,
            .resweepWorktreeObserved observedHead cleanliness modifiedPaths =>
            reconcileResweepObserved s nowMs br key pending target parkedHead targetHead observedHead cleanliness modifiedPaths
          | .afterResweepWorktree parkedHead targetHead pendingRecheck repairStep, .worktreeMissing =>
            let reason := ParkingReason.pushSafetyBlocked "worktree missing during author re-sweep reconciliation"
            .ok (finalizeTransition s s.ledger
              { br with
                settledEffects := br.settledEffects ++ [key]
                stagedClosures := []
                verifiedUpstreamCommits := []
                reconcileAttempts := 0
                custody := degradeCustodyCleanliness br.custody br.submittedHead
                phase := .parkedForOwner (NonEmptyList.singleton reason)
                  (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps pendingRecheck) repairStep)
                stepStartedAtMs := nowMs } nowMs [])
          | .afterRebase baseHead pendingRecheck, .rebaseObserved observedHead cleanliness targetBaseAnc custodyPres modifiedPaths =>
            reconcileRebaseObserved s nowMs br key pending target baseHead pendingRecheck observedHead cleanliness targetBaseAnc custodyPres modifiedPaths
          | .afterRebase baseHead pendingRecheck, .worktreeMissing =>
            let reason := ParkingReason.pushSafetyBlocked "worktree missing during rebase reconciliation"
            .ok (finalizeTransition s s.ledger
              { br with
                settledEffects := br.settledEffects ++ [key]
                stagedClosures := []
                verifiedUpstreamCommits := []
                reconcileAttempts := 0
                custody := degradeCustodyCleanliness br.custody br.submittedHead
                phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .rebase baseHead (normalizeCheckSteps pendingRecheck))
                stepStartedAtMs := nowMs } nowMs [])
          | .afterRepairCommit baseHead _ dispatchedFixer, .repairCommitObserved observedHead cleanliness actualFixer? modifiedPaths =>
            if cleanliness != .clean then
              applyEffectCompleted s nowMs key
                (.repairCommitLanded observedHead cleanliness (actualFixer?.getD dispatchedFixer) modifiedPaths)
            else if observedHead != baseHead then
              match actualFixer? with
              | none => .error (.fixerActorRequired "observed clean repair commit is missing actual fixerActor")
              | some actualFixer =>
                applyEffectCompleted s nowMs key (.repairCommitLanded observedHead .clean actualFixer modifiedPaths)
            else
              .ok (retryOrParkPendingEffect s br key pending target nowMs)
          | .afterRepairCommit baseHead nextRecheck _, .worktreeMissing =>
            let normRecheck := normalizeCheckSteps nextRecheck
            let firstStep := (nextSweepStep? normRecheck).getD .rebase
            let reason := ParkingReason.pushSafetyBlocked "worktree missing during repair commit reconciliation"
            .ok (finalizeTransition s s.ledger
              { br with
                settledEffects := br.settledEffects ++ [key]
                stagedClosures := []
                verifiedUpstreamCommits := []
                reconcileAttempts := 0
                custody := degradeCustodyCleanliness br.custody br.submittedHead
                phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep firstStep baseHead normRecheck)
                stepStartedAtMs := nowMs } nowMs [])
          | .afterVerifyUpstreamCommit _ _ _ _ _ _ _, .upstreamCommitObserved sha existsOk ancOk =>
            applyEffectCompleted s nowMs key (.upstreamCommitVerified sha existsOk ancOk)
          | .afterPublishFacts _, .publishFactsObserved plan livePr =>
            applyEffectCompleted s nowMs key (.publishFactsReady plan livePr)
          | .afterPrePushAttestation plan expectedPr _, .prePushAttestationObserved prRef sha =>
            if prRef != expectedPr then
              .error (.prRefMismatch expectedPr prRef)
            else if sha == plan.proposedHead then
              applyEffectCompleted s nowMs key (.prePushAttestationWritten prRef sha)
            else
              .ok (retryOrParkPendingEffect s br key pending target nowMs)
          | .afterPrePushAttestation _ _ _, .prePushAttestationMissing =>
            .ok (retryOrParkPendingEffect s br key pending target nowMs)
          | .afterPush proposedHead _ _, .remoteRefObserved remoteHead? =>
            reconcilePushObserved s nowMs br key pending target proposedHead remoteHead?
          | .afterPublishPR headSha, .pullRequestObserved prRef baseBranch obsHead attestOk closesOk =>
            if obsHead == headSha && attestOk && closesOk then
              applyEffectCompleted s nowMs key (.pullRequestPublished prRef baseBranch obsHead true true)
            else
              .ok (retryOrParkPendingEffect s br key pending target nowMs)
          | .afterPublishPR _, .pullRequestMissing =>
            .ok (retryOrParkPendingEffect s br key pending target nowMs)
          | .afterCleanup _, .worktreeMissing =>
            applyEffectCompleted s nowMs key .worktreeCleaned
          | .afterCleanup _, .worktreeObserved _ _ _ =>
            .ok (retryOrParkPendingEffect s br key pending target nowMs)
          | _, _ =>
            .error (.incompatibleEffectOutcome "observed external fact does not match awaiting PendingEffect")
      | other => .error (.invalidPhase "awaitingEffect" (reprStr other))

def handleResumeInterruptedStep
    (s : KernelState)
    (nowMs : Nat)
    (runId : RunId)
    (observedHead : CommitSha)
    (cleanliness : WorktreeCleanliness) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    match br.phase with
    | .awaitingEffect _ _ =>
      .error (.invalidPhase "sweeping, firstPrinciplesRCA, or awaitingCI (use reconcilePendingEffect for awaitingEffect)" (reprStr br.phase))
    | .sweeping activeStep pendingRecheck sweptHead =>
      let normRecheck := normalizeCheckSteps pendingRecheck
      if cleanliness != .clean || observedHead != sweptHead then
        let nextRecheck := if observedHead != sweptHead then CheckStep.allCore else normRecheck
        let reason := ParkingReason.pushSafetyBlocked
          s!"interrupted {reprStr activeStep} step observed unexpected worktree state (clean={cleanliness == .clean}, headMatch={observedHead == sweptHead})"
        .ok (finalizeTransition s s.ledger
          { br with
            stagedClosures := []
            verifiedUpstreamCommits := if observedHead != sweptHead then [] else br.verifiedUpstreamCommits
            stepResumeAttempts := 0
            custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep activeStep observedHead nextRecheck)
            stepStartedAtMs := nowMs } nowMs [])
      else if br.stepResumeAttempts + 1 >= defaultMaxStepResumeAttempts then
        let reason := ParkingReason.boundedEffortExhausted activeStep
        .ok (finalizeTransition s s.ledger
          { br with
            stagedClosures := []
            stepResumeAttempts := 0
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep activeStep sweptHead normRecheck)
            stepStartedAtMs := nowMs } nowMs [])
      else
        match checkStepCommands br activeStep sweptHead with
        | .error err => .error err
        | .ok cmds =>
          .ok (finalizeTransition s s.ledger { br with stepResumeAttempts := br.stepResumeAttempts + 1 } nowMs cmds)
    | .firstPrinciplesRCA _ pendingRecheck sweptHead =>
      let normRecheck := normalizeCheckSteps pendingRecheck
      if cleanliness != .clean || observedHead != sweptHead then
        let reason := ParkingReason.pushSafetyBlocked
          s!"interrupted firstPrinciplesRCA observed unexpected worktree state (clean={cleanliness == .clean}, headMatch={observedHead == sweptHead})"
        .ok (finalizeTransition s s.ledger
          { br with
            stagedClosures := []
            verifiedUpstreamCommits := if observedHead != sweptHead then [] else br.verifiedUpstreamCommits
            stepResumeAttempts := 0
            custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
            phase := .parkedForOwner (NonEmptyList.singleton reason)
              (.resumeSweepStep ((nextSweepStep? normRecheck).getD .rebase) observedHead CheckStep.allCore)
            stepStartedAtMs := nowMs } nowMs [])
      else if br.stepResumeAttempts + 1 >= defaultMaxStepResumeAttempts then
        let st := (nextSweepStep? normRecheck).getD .review
        let reason := ParkingReason.boundedEffortExhausted st
        .ok (finalizeTransition s s.ledger
          { br with
            stagedClosures := []
            stepResumeAttempts := 0
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeTwoPartClosure sweptHead normRecheck)
            stepStartedAtMs := nowMs } nowMs [])
      else
        match br.policy with
        | none => .error .policyNotLoaded
        | some pol =>
          match requireActiveWorktreeId br with
          | .error err => .error err
          | .ok wtId =>
            match resolveStepNeutralization pol .readOnlyRca wtId with
            | .error err => .error err
            | .ok neut =>
              let cmd := EffectCommand.invokeNeutralizedAgent ⟨br.runId, .readOnlyRca, neut, sweptHead, changeIntentsOf br, false⟩
              .ok (finalizeTransition s s.ledger { br with stepResumeAttempts := br.stepResumeAttempts + 1 } nowMs [cmd])
    | .awaitingCI headSha prRef =>
      if cleanliness != .clean || observedHead != headSha then
        let reason := ParkingReason.pushSafetyBlocked
          s!"interrupted awaitingCI observed unexpected worktree state (clean={cleanliness == .clean}, headMatch={observedHead == headSha})"
        .ok (finalizeTransition s s.ledger
          { br with
            stagedClosures := []
            verifiedUpstreamCommits := if observedHead != headSha then [] else br.verifiedUpstreamCommits
            stepResumeAttempts := 0
            custody := updateCustodyHead br.custody br.submittedHead observedHead cleanliness
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeCI headSha prRef)
            stepStartedAtMs := nowMs } nowMs [])
      else if br.stepResumeAttempts + 1 >= defaultMaxStepResumeAttempts then
        let reason := ParkingReason.forgeCIBlocking "interrupted CI poll resume limit exceeded"
        .ok (finalizeTransition s s.ledger
          { br with
            stepResumeAttempts := 0
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeCI headSha prRef)
            stepStartedAtMs := nowMs } nowMs [])
      else
        .ok (finalizeTransition s s.ledger
          { br with stepResumeAttempts := br.stepResumeAttempts + 1 } nowMs [.pollForgeCI br.runId prRef headSha])
    | other => .error (.invalidPhase "sweeping, firstPrinciplesRCA, or awaitingCI" (reprStr other))

def mergeEntryChanges
    (s : KernelState)
    (ledger : RepoLedger) :
    List ChangeRecord → Except DomainRejection (RepoLedger × List ChangeRecord)
  | [] => .ok (ledger, [])
  | c :: rest =>
    match validateActorsCompatibleWithExistingCertifiers s [c.changeId] c.authorsAndFixers.toList with
    | .error err => .error err
    | .ok () =>
      let (led1, mergedAuthors) := recordChangeAuthorsInLedger ledger c.changeId c.authorsAndFixers
      match mergeEntryChanges s led1 rest with
      | .error err => .error err
      | .ok (ledFinal, restMerged) =>
        .ok (ledFinal, { c with authorsAndFixers := mergedAuthors } :: restMerged)

def narrowInstanceClosure (ic? : Option InstanceClosure) (newOcc : OccurrenceKey) :
    Option InstanceClosure :=
  match ic? with
  | some (.scopedShippedException r approvedBy rat _) =>
    some (.scopedShippedException r approvedBy rat newOcc)
  | other => other

def splitTransferEjectedDefects
    (s : KernelState)
    (changeIds : List ChangeId)
    (transferredAcc remainingAcc : List ChangeDefect) :
    List ChangeDefect → Except DomainRejection (List ChangeDefect × List ChangeDefect)
  | [] => .ok (transferredAcc, remainingAcc)
  | d :: rest =>
    let matched := d.attributedChanges.changes.toList.filter (fun cid => changeIds.contains cid)
    let unmatched := d.attributedChanges.changes.toList.filter (fun cid => !changeIds.contains cid)
    match NonEmptyList.ofList? matched with
    | none =>
      splitTransferEjectedDefects s changeIds transferredAcc (remainingAcc ++ [d]) rest
    | some matchedNel =>
      let matchedOcc := OccurrenceKey.normalize matchedNel
      match NonEmptyList.ofList? unmatched with
      | none =>
        let d' :=
          if matchedOcc == d.attributedChanges then d
          else
            { d with
              attributedChanges := matchedOcc
              instanceClosure := narrowInstanceClosure d.instanceClosure matchedOcc }
        splitTransferEjectedDefects s changeIds (transferredAcc ++ [d']) remainingAcc rest
      | some unmatchedNel =>
        let residualOcc := OccurrenceKey.normalize unmatchedNel
        let residual :=
          { d with
            attributedChanges := residualOcc
            instanceClosure := narrowInstanceClosure d.instanceClosure residualOcc }
        match allocateFreshDefectIdFromBase s transferredAcc s!"{d.defectId.value}-split" (transferredAcc.length + 1) with
        | .error err => .error err
        | .ok freshId =>
          let splitDef :=
            { d with
              defectId := freshId
              attributedChanges := matchedOcc
              instanceClosure := narrowInstanceClosure d.instanceClosure matchedOcc }
          splitTransferEjectedDefects s changeIds (transferredAcc ++ [splitDef]) (remainingAcc ++ [residual]) rest

def checkEntryPreconditions (s : KernelState) (req : GateEntryRequest) : Except DomainRejection Unit :=
  if req.repo != s.ledger.repo then
    .error (.repoMismatch s.ledger.repo req.repo)
  else if req.ownership.repo != s.ledger.repo then
    .error (.repoMismatch s.ledger.repo req.ownership.repo)
  else if req.ownership != s.ledger.ownership then
    .error (.authorityRejected (.unauthorizedPrincipal "entry ownership does not match repository kernel ownership"))
  else
    match allExcept (fun c => if c.repo != s.ledger.repo then .error (.repoMismatch s.ledger.repo c.repo) else .ok ()) req.changes.toList with
    | .error err => .error err
    | .ok () =>
      let branchCheck : Except DomainRejection Unit :=
        match findBranchRunByBranch? s req.branch.branch with
        | some existing =>
          if !existing.phase.isTerminal then .error (.branchHasNonTerminalRun req.branch.branch existing.runId)
          else .ok ()
        | none => .ok ()
      match branchCheck with
      | .error err => .error err
      | .ok () =>
        if s.branchRuns.any (fun br => br.runId == req.runId) then
          .error (.invalidPhase "fresh runId" req.runId.value)
        else
          let changeIds := req.changes.toList.map (·.changeId)
          if changeIds.eraseDups.length != changeIds.length then
            .error (.authorityRejected (.duplicateIdentifier "changes" "duplicate change_id in changeset entry"))
          else
            allExcept
              (fun br =>
                if !br.phase.isTerminal then
                  allExcept
                    (fun cid =>
                      if br.changes.any (fun c => c.changeId == cid) then
                        .error (.changeAlreadyActiveInOtherRun cid br.runId)
                      else
                        .ok ())
                    changeIds
                else
                  .ok ())
              s.branchRuns

def handleEnterChangeSet
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (req : GateEntryRequest) : Except DomainRejection StepJournalDisposition :=
  match checkEntryPreconditions s req with
  | .error err => .error err
  | .ok () =>
    let changeIds := req.changes.toList.map (·.changeId)
    match mergeEntryChanges s s.ledger req.changes.toList with
    | .error err => .error err
    | .ok (led1, mergedChanges) =>
      match splitTransferEjectedDefects s changeIds [] [] led1.ejectedDefects with
      | .error err => .error err
      | .ok (transferred, remainingEjected) =>
        let led2 := { led1 with ejectedDefects := remainingEjected }
        let loadCmd := EffectCommand.loadTrustedPolicy req.repo req.branch.defaultBranch
        let pending := mkPendingEffectAtSeq req.repo req.runId nextSeq .loadPolicy loadCmd
        let newBr : BranchRunState :=
          { branch := req.branch
            runId := req.runId
            changeSetId := req.changeSetId
            submittedHead := req.submittedHead
            closingRefs := req.closingRefs
            policy := none
            changes := mergedChanges
            ejectedChanges := []
            sweptChanges := changeIds
            lastObservedChangedPaths := []
            custody := some (.userOwned req.submittedHead)
            phase := .awaitingEffect pending .afterPolicyLoad
            defects := transferred
            stagedClosures := []
            verifiedUpstreamCommits := []
            settledEffects := []
            reviewRepairRounds := 0
            verifyRepairRounds := 0
            autoFixUsed := zeroAutoFixBudgets
            reconcileAttempts := 0
            stepResumeAttempts := 0
            ciPollAttempts := 0
            sweepsCompleted := 0
            passedWithOverride := hasActiveShippedException transferred
            ciOverrideRationale := none
            stepStartedAtMs := nowMs
            roundStartedAtMs := nowMs
            lastActivityAtMs := nowMs }
        .ok (finalizeTransition s led2 newBr nowMs [pending.command])

def splitEjectedRunDefects
    (s : KernelState)
    (remainingIds : List ChangeId)
    (keptAcc ejectedAcc : List ChangeDefect) :
    List ChangeDefect → Except DomainRejection (List ChangeDefect × List ChangeDefect)
  | [] => .ok (keptAcc, ejectedAcc)
  | d :: rest =>
    let matched := d.attributedChanges.changes.toList.filter (fun c => !remainingIds.contains c)
    let unmatched := d.attributedChanges.changes.toList.filter (fun c => remainingIds.contains c)
    match NonEmptyList.ofList? matched with
    | none =>
      splitEjectedRunDefects s remainingIds (keptAcc ++ [d]) ejectedAcc rest
    | some matchedNel =>
      let matchedOcc := OccurrenceKey.normalize matchedNel
      match NonEmptyList.ofList? unmatched with
      | none =>
        let dEj :=
          if matchedOcc == d.attributedChanges then d
          else
            { d with
              attributedChanges := matchedOcc
              instanceClosure := narrowInstanceClosure d.instanceClosure matchedOcc }
        splitEjectedRunDefects s remainingIds keptAcc (ejectedAcc ++ [dEj]) rest
      | some unmatchedNel =>
        let keptOcc := OccurrenceKey.normalize unmatchedNel
        let keptDef :=
          { d with
            attributedChanges := keptOcc
            instanceClosure := narrowInstanceClosure d.instanceClosure keptOcc }
        let kept' := keptAcc ++ [keptDef]
        match allocateFreshDefectIdFromBase s (kept' ++ ejectedAcc) s!"{d.defectId.value}-split" (ejectedAcc.length + 1) with
        | .error err => .error err
        | .ok freshId =>
          let splitDef :=
            { d with
              defectId := freshId
              attributedChanges := matchedOcc
              instanceClosure := narrowInstanceClosure d.instanceClosure matchedOcc }
          splitEjectedRunDefects s remainingIds kept' (ejectedAcc ++ [splitDef]) rest

def handleEjectChange
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (runId : RunId)
    (cid : ChangeId) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    match br.phase with
    | .sweeping _ _ _
    | .firstPrinciplesRCA _ _ _
    | .parkedForOwner _ (.clearVerifyNoSurface _ _)
    | .parkedForOwner _ (.resumeWorktreePrepare _)
    | .parkedForOwner _ (.resumeTwoPartClosure _ _)
    | .parkedForOwner _ (.resumeSweepStep _ _ _) =>
      match br.changes.find? (fun c => c.changeId == cid) with
      | none => .error (.unknownChangeId cid)
      | some ejectedRec =>
        let remainingChanges := br.changes.filter (fun c => c.changeId != cid)
        if remainingChanges.isEmpty then
          .error .cannotEjectLastChange
        else
          let remainingIds := remainingChanges.map (·.changeId)
          match splitEjectedRunDefects s remainingIds [] [] br.defects with
          | .error err => .error err
          | .ok (keptDefs, newEjected) =>
            let led1 := { s.ledger with ejectedDefects := s.ledger.ejectedDefects ++ newEjected }
            let updatedEjectedChanges :=
              if br.ejectedChanges.any (fun c => c.changeId == cid) then br.ejectedChanges
              else br.ejectedChanges ++ [ejectedRec]
            let keptIds := keptDefs.map (·.defectId)
            let keptStaged := br.stagedClosures.filter fun p => keptIds.contains p.defectId
            let br1 :=
              { br with
                changes := remainingChanges
                ejectedChanges := updatedEjectedChanges
                sweptChanges := br.sweptChanges.filter (· != cid)
                defects := keptDefs
                stagedClosures := keptStaged
                passedWithOverride := hasActiveShippedException keptDefs || br.ciOverrideRationale.isSome }
            match br1.phase with
            | .firstPrinciplesRCA openIds rem sweptHead =>
              let remainingOpen := openIds.toList.filter (fun id => keptIds.contains id)
              match NonEmptyList.ofList? remainingOpen with
              | some nel =>
                .ok (finalizeTransition s led1 { br1 with phase := .firstPrinciplesRCA nel rem sweptHead } nowMs [])
              | none =>
                match resumeAfterTwoPartUpdate s led1 nextSeq br1 sweptHead rem nowMs [] true with
                | .error err => .error err
                | .ok (led', br', cmds) => .ok (finalizeTransition s led' br' nowMs cmds)
            | .parkedForOwner reasons (.resumeTwoPartClosure headSha rem) =>
              let preservedEffort :=
                if keptDefs.isEmpty then []
                else reasons.toList.filter fun
                  | .boundedEffortExhausted _ | .autoFixBudgetExhausted _ | .externalFixRequired _ _ => true
                  | _ => false
              match resumeAfterTwoPartUpdate s led1 nextSeq br1 headSha rem nowMs preservedEffort true with
              | .error err => .error err
              | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)
            | _ =>
              .ok (finalizeTransition s led1 br1 nowMs [])
    | .parkedForOwner _ (.resumePublish _)
    | .parkedForOwner _ (.resumeCI _ _)
    | .parkedForOwner _ (.resumeCleanup _) =>
      .error (.invalidPhase "pre-publish sweeping, firstPrinciplesRCA, or parkedForOwner" (reprStr br.phase))
    | other =>
      .error (.invalidPhase "sweeping, firstPrinciplesRCA, or parkedForOwner" (reprStr other))

def handleRecordGateEscape
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (esc : GateEscape) : Except DomainRejection StepJournalDisposition :=
  if esc.repo != s.ledger.repo then
    .error (.repoMismatch s.ledger.repo esc.repo)
  else if esc.source.repo != s.ledger.repo then
    .error (.repoMismatch s.ledger.repo esc.source.repo)
  else if !s.ledger.passedChangeSets.contains esc.originChangeSetId then
    .error (.escapeFromUnpassedChangeSet esc.originChangeSetId)
  else
    match allExcept
      (fun cid =>
        if s.ledger.changeAuthors.any (fun p => p.1 == cid) then .ok ()
        else .error (.unknownChangeId cid))
      esc.attributedChanges.changes.toList with
    | .error err => .error err
    | .ok () =>
      let led' := { s.ledger with gateEscapes := s.ledger.gateEscapes ++ [esc] }
      .ok (.appended { s with ledger := led', seqNo := nextSeq, lastTimestampMs := nowMs } [])

def resweepRepairStep (reasons : NonEmptyList ParkingReason) (pendingRecheck : List CheckStep) : CheckStep :=
  let fromReason? := reasons.toList.findSome? fun
    | .autoFixBudgetExhausted st => some st
    | .boundedEffortExhausted st => some st
    | _ => none
  fromReason?.getD (inferRepairStep pendingRecheck)

def handleAuthorResweep
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (runId : RunId)
    (newHead : CommitSha)
    (authorActors : NonEmptyList ActorId) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    match br.policy with
    | none => .error .policyNotLoaded
    | some _ =>
      match br.phase with
      | .parkedForOwner reasons (.resumeTwoPartClosure parkedHead rem) =>
        if !reasons.toList.all ParkingReason.isAuthorResweepable then
          .error (.ownerAuthorityRequired "non-resweepable or reserved Owner pause requires explicit Owner resolution")
        else if newHead == parkedHead || br.allSubmittedHeads.contains newHead then
          .error (.incompatibleEffectOutcome "author re-sweep requires a new commit head")
        else if hasReservedSM1Defect s.ledger.sm1 br.defects then
          .error (.ownerAuthorityRequired "reserved or recurring SM1 defect requires explicit Owner resolution")
        else if !br.stagedClosures.all isNonWaivingStagedProposal then
          .error (.ownerAuthorityRequired "waiving staged closure requires explicit Owner resolution")
        else if hasUnfixedStagedAtHead br.defects br.stagedClosures newHead then
          .error (.incompatibleEffectOutcome "author re-sweep head matches defect detectedAtHead")
        else
          match requireCleanPipelineCustody br with
          | .error err => .error err
          | .ok _ =>
            let actors := authorActors.toList.eraseDups
            let newActors := actors.filter fun a => !isActorRecordedOnAllChanges br a
            match validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) newActors none with
            | .error err => .error err
            | .ok () =>
              let (ledFix, br1) :=
                actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, br)
              let repairStep := resweepRepairStep reasons rem
              let normRem := normalizeCheckSteps rem
              let cmd := EffectCommand.prepareResweepWorktree br1.runId ledFix.repo br1.branch parkedHead newHead
              let pend := mkPendingEffectAtSeq ledFix.repo br1.runId nextSeq .prepareResweep cmd
              .ok (finalizeTransition s ledFix
                { br1 with
                  phase := .awaitingEffect pend (.afterResweepWorktree parkedHead newHead normRem repairStep)
                  reconcileAttempts := 0
                  stepStartedAtMs := nowMs
                  roundStartedAtMs := nowMs } nowMs [pend.command])
      | other => .error (.invalidPhase "parkedForOwner(resumeTwoPartClosure)" (reprStr other))

def handleReapOrphanRun
    (s : KernelState)
    (nowMs : Nat)
    (req : OrphanReapRequest) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s req.runId with
  | .error err => .error err
  | .ok br =>
    match req.lockState with
    | .held =>
      .error (.ownerAuthorityRequired "cannot orphan-reap a live-locked run; use interactive owner abort")
    | .unlockedOrMissing =>
      match orphanRunKindOfPhase br.phase with
      | none =>
        .error (.invalidPhase "non-terminal orphan-eligible phase" (reprStr br.phase))
      | some kind =>
        if currentHeadOfRun br != br.submittedHead ||
            !isOrphanCleanPersistedCustody br.custody br.submittedHead then
          .error (.ownerAuthorityRequired "dirty, stranded, or moved custody requires interactive owner abort")
        else
          match orphanWorktreeArchiveRef? br.custody br.submittedHead req.worktreeState with
          | .error err => .error err
          | .ok archivedRef? =>
            match orphanReapTrigger? kind req.branchState br.lastActivityAtMs nowMs req.retentionMs with
            | none =>
              .error (.ownerAuthorityRequired "active, unverifiable, or within-retention run cannot be orphan-reaped")
            | some _ =>
              let cleanReason := trimStr req.reason
              if cleanReason.isEmpty then
                .error (.authorityRejected (.emptyValue "orphanReap.reason"))
              else if hasForbiddenControl req.reason false then
                .error (.authorityRejected (.controlCharacters "orphanReap.reason"))
              else
                let br' :=
                  { br with
                    stagedClosures := []
                    custody := some (.custodyReturned br.submittedHead archivedRef?)
                    phase := .aborted cleanReason br.submittedHead
                    reconcileAttempts := 0
                    stepResumeAttempts := 0
                    ciPollAttempts := 0
                    stepStartedAtMs := nowMs }
                .ok (finalizeTransition s s.ledger br' nowMs [])

end

end VandVCore
