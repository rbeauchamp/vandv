module

public import VandVCore.Step.Recovery

namespace VandVCore

@[expose] public section

def advanceChronicWatermarks
    (s : KernelState)
    (br : BranchRunState)
    (reasons : NonEmptyList ParkingReason)
    (ownerRec : PersistedAuthorityRecord)
    (churnAck : Option NonVacuousRationale)
    (missingMsg : String) : Except DomainRejection (List SM1Record) :=
  let hasChronicReason := reasons.toList.any fun | .chronicChurn _ => true | _ => false
  match churnAck with
  | some why =>
    let chronicSources :=
      (reasons.toList.filterMap fun | .chronicChurn src => some src | _ => none) ++
      (br.defects.map (·.source))
    match validateChurnWatermarkCrossBranch s.branchRuns s.ledger chronicSources ownerRec with
    | .error err => .error err
    | .ok () =>
      .ok (s.ledger.sm1.map fun r =>
        if r.isChronicChurnActive && chronicSources.contains r.source then
          let wm : ChurnWatermark :=
            { source := r.source
              acknowledgedCount := r.totalDistinctOccurrences
              acknowledgedBy := ownerRec
              rationale := why }
          { r with watermark := some wm }
        else r)
  | none =>
    if hasChronicReason then
      .error (.ownerAuthorityRequired missingMsg)
    else
      .ok s.ledger.sm1

def handleReopenAcceptedRisk
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (ownerRec : PersistedAuthorityRecord)
    (src : DefectSource)
    (rat : NonVacuousRationale) : Except DomainRejection StepJournalDisposition :=
  let activeOnSrc := s.branchRuns.filter fun br =>
    !br.phase.isTerminal && br.defects.any (fun d => d.source == src)
  let inFlightCheck :=
    allExcept
      (fun br =>
        match br.phase with
        | .awaitingEffect _ _ | .awaitingCI _ _ =>
          .error (.invalidPhase "non-in-flight phase for reopenAcceptedRisk" (reprStr br.phase))
        | _ => .ok ())
      activeOnSrc
  match inFlightCheck with
  | .error err => .error err
  | .ok () =>
    let scopedAuthors := reopenScopedAuthors s src
    match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true scopedAuthors false with
    | .error err => .error err
    | .ok () =>
      match findSM1? s.ledger.sm1 src with
      | none => .error (.invalidSM1Transition s!"no SM1 record for {src.render}")
      | some sm =>
        match sm1ReopenByOwner sm ownerRec rat with
        | .error err => .error err
        | .ok sm' =>
          let led1 := { s.ledger with sm1 := upsertSM1 s.ledger.sm1 sm' }
          let updatedRuns := s.branchRuns.map fun br =>
            if !br.phase.isTerminal && br.defects.any (fun d => d.source == src) then
              { br with
                stagedClosures := pruneStagedForSource br.defects br.stagedClosures src
                lastActivityAtMs := nowMs }
            else br
          .ok (.appended { ledger := led1, seqNo := nextSeq, lastTimestampMs := nowMs, branchRuns := updatedRuns } [])

def handleApproveCleanNoSurface
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord) : Except DomainRejection StepJournalDisposition :=
  match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | .error err => .error err
  | .ok () =>
    match br.phase with
    | .parkedForOwner _ (.clearVerifyNoSurface headSha pendingRecheck) =>
      match advanceAfterCleanStep s.branchRuns s.ledger nextSeq br .verify pendingRecheck headSha nowMs with
      | .error err => .error err
      | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)
    | other => .error (.invalidPhase "parkedForOwner(clearVerifyNoSurface)" (reprStr other))

def handleApproveScopedShippedException
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (ownerRec : PersistedAuthorityRecord)
    (did : DefectId)
    (rat : NonVacuousRationale) : Except DomainRejection StepJournalDisposition :=
  match br.phase with
  | .parkedForOwner _ (.resumeTwoPartClosure headSha rem) =>
    match br.defects.find? (fun x => x.defectId == did) with
    | none => .error (.unknownDefectId did)
    | some d =>
      let authors := activeAuthorsForOccurrence s.ledger br d.attributedChanges
      match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true authors false with
      | .error err => .error err
      | .ok () =>
        let ic := InstanceClosure.scopedShippedException s.ledger.repo ownerRec rat d.attributedChanges
        let defects' := br.defects.map fun x =>
          if x.defectId == did then { x with instanceClosure := some ic, detectedAtHead := headSha } else x
        let staged' := br.stagedClosures.filter fun p => p.defectId != did
        let br1 := { br with defects := defects', stagedClosures := staged', passedWithOverride := true }
        match resumeAfterTwoPartUpdate s s.ledger nextSeq br1 headSha rem nowMs [] true with
        | .error err => .error err
        | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)
  | other => .error (.invalidPhase "parkedForOwner(resumeTwoPartClosure)" (reprStr other))

def handleAcceptSystemicRisk
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (ownerRec : PersistedAuthorityRecord)
    (src : DefectSource)
    (rat : NonVacuousRationale) : Except DomainRejection StepJournalDisposition :=
  match br.phase with
  | .parkedForOwner _ (.resumeTwoPartClosure headSha rem) =>
    match requireActiveAuthorsForSource s.ledger br src with
    | .error err => .error err
    | .ok authorsForSrc =>
      match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true authorsForSrc false with
      | .error err => .error err
      | .ok () =>
        match findSM1? s.ledger.sm1 src with
        | none => .error (.invalidSM1Transition s!"no SM1 record for {src.render}")
        | some sm =>
          match validateOwnerAcceptedRiskCrossBranch s.branchRuns s.ledger src authorsForSrc ownerRec sm with
          | .error err => .error err
          | .ok () =>
            match sm1ApplyOwnerAcceptedRisk sm ownerRec rat with
            | .error err => .error err
            | .ok (sm', sc) =>
              let defects' := br.defects.map fun d =>
                if d.source == src then { d with systemicClosure := some sc } else d
              let staged' := pruneStagedForSource br.defects br.stagedClosures src
              let led1 := { s.ledger with sm1 := upsertSM1 s.ledger.sm1 sm' }
              let br1 := { br with defects := defects', stagedClosures := staged' }
              match resumeAfterTwoPartUpdate s led1 nextSeq br1 headSha rem nowMs [] true with
              | .error err => .error err
              | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)
  | other => .error (.invalidPhase "parkedForOwner(resumeTwoPartClosure)" (reprStr other))

def handleCertifyOwnerElimination
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (ownerRec : PersistedAuthorityRecord)
    (src : DefectSource)
    (forms : NonEmptyList EliminationForm)
    (landedSha : CommitSha)
    (churnAck : Option NonVacuousRationale) : Except DomainRejection StepJournalDisposition :=
  match br.phase with
  | .parkedForOwner _ (.resumeTwoPartClosure headSha _) =>
    match requireActiveAuthorsForSource s.ledger br src with
    | .error err => .error err
    | .ok _ =>
      let elimAuthors := activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br br.defects src
      match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true elimAuthors true with
      | .error err => .error err
      | .ok () =>
        match findSM1? s.ledger.sm1 src with
        | none => .error (.invalidSM1Transition s!"no SM1 record for {src.render}")
        | some sm =>
          if sm.isChronicChurnActive && churnAck.isNone then
            .error (.ownerAuthorityRequired s!"chronic churn resolution on {src.render} requires an explicit non-vacuous rationale")
          else
            let cmd := EffectCommand.verifyUpstreamCommit br.runId s.ledger.repo src landedSha headSha
            let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .verifyUpstreamCommit cmd
            let tgt := EffectResumeTarget.afterVerifyUpstreamCommit src forms landedSha ownerRec churnAck headSha CheckStep.allCore
            .ok (finalizeTransition s s.ledger
              { br with
                phase := .awaitingEffect pend tgt
                reconcileAttempts := 0
                stepStartedAtMs := nowMs
                roundStartedAtMs := nowMs } nowMs [pend.command])
  | other => .error (.invalidPhase "parkedForOwner(resumeTwoPartClosure)" (reprStr other))

def prePublishParkedHead? : ParkedResumeTarget → Option CommitSha
  | .clearVerifyNoSurface h _ => some h
  | .resumeTwoPartClosure h _ => some h
  | .resumeSweepStep _ h _ => some h
  | .resumeWorktreePrepare _ | .resumeResweepPrepare _ _ _ _ | .resumePublish _ | .resumeCI _ _ | .resumeCleanup _ => none

def handleDirectRepair
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord)
    (step : CheckStep)
    (fixerActor : ActorId)
    (churnAck : Option NonVacuousRationale) : Except DomainRejection StepJournalDisposition :=
  match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allAuthors ++ [fixerActor]) false with
  | .error err => .error err
  | .ok () =>
    match validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fixerActor] with
    | .error err => .error err
    | .ok () =>
      match br.phase with
      | .parkedForOwner reasons target =>
        if reasons.toList.any (fun | .protectedPathModified _ => true | _ => false) then
          .error (.invalidPhase "use approveProtectedPathModification for protectedPathModified" (reprStr reasons.toList))
        else
          match prePublishParkedHead? target with
          | none => .error (.invalidPhase "parkedForOwner(pre-publish sweep/closure target)" (reprStr target))
          | some head =>
            match requireCleanPipelineCustody br with
            | .error err => .error err
            | .ok _ =>
              match advanceChronicWatermarks s br reasons ownerRec churnAck
                "directing repair from chronic churn requires an explicit non-vacuous rationale" with
              | .error err => .error err
              | .ok sm1Updated =>
                let led1 := { s.ledger with sm1 := sm1Updated }
                match emitRepairCommitEffect led1 nextSeq br step fixerActor head CheckStep.allCore nowMs with
                | .error err => .error err
                | .ok (led2, brWait, cmds) => .ok (finalizeTransition s led2 brWait nowMs cmds)
      | other => .error (.invalidPhase "parkedForOwner" (reprStr other))

def handleResumeAfterExternalFix
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord)
    (newHead : CommitSha)
    (cleanliness : WorktreeCleanliness)
    (fixerActor : ActorId)
    (modifiedPaths : List String)
    (churnAck : Option NonVacuousRationale) : Except DomainRejection StepJournalDisposition :=
  match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true (allAuthors ++ [fixerActor]) false with
  | .error err => .error err
  | .ok () =>
    match validateActorsCompatibleWithExistingCertifiers s (br.changes.map (·.changeId)) [fixerActor] with
    | .error err => .error err
    | .ok () =>
      match br.policy with
      | none => .error .policyNotLoaded
      | some pol =>
        match br.phase with
        | .parkedForOwner reasons target =>
          if reasons.toList.any (fun | .protectedPathModified _ => true | _ => false) then
            .error (.invalidPhase "use approveProtectedPathModification for protectedPathModified" (reprStr reasons.toList))
          else
            match prePublishParkedHead? target with
            | none => .error (.invalidPhase "parkedForOwner(pre-publish sweep/closure target)" (reprStr target))
            | some curHead =>
              if cleanliness != .clean then
                .error (.authorityRejected (.worktreeNotClean (reprStr cleanliness)))
              else
                let hasExternalFix := reasons.toList.any fun | .externalFixRequired _ _ => true | _ => false
                let hasUnfixedStaged := br.stagedClosures.any fun p =>
                  p.instanceAction == .fixedBeforeLanding &&
                  match br.defects.find? (fun d => d.defectId == p.defectId) with
                  | some d => d.detectedAtHead == newHead
                  | none => false
                if hasExternalFix && newHead == curHead then
                  .error (.incompatibleEffectOutcome "external fix must advance commit head")
                else if hasUnfixedStaged then
                  .error (.incompatibleEffectOutcome "external fix head matches defect detectedAtHead")
                else
                  match advanceChronicWatermarks s br reasons ownerRec churnAck
                    "resuming from chronic churn requires an explicit non-vacuous rationale" with
                  | .error err => .error err
                  | .ok sm1Updated =>
                    let led0 := { s.ledger with sm1 := sm1Updated }
                    let (ledFix, br1) := recordFixerOnRun led0 br fixerActor
                    let led1 :=
                      if newHead != curHead then
                        { ledFix with totalFixReworkRounds := ledFix.totalFixReworkRounds + 1 }
                      else
                        ledFix
                    let brCust :=
                      { br1 with
                        custody := updateCustodyHead br1.custody br1.submittedHead newHead .clean
                        verifiedUpstreamCommits := if newHead != curHead then [] else br1.verifiedUpstreamCommits
                        stepResumeAttempts := 0 }
                    match NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
                    | some protNel =>
                      .ok (finalizeTransition s led1
                        { brCust with
                          stagedClosures := []
                          phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                            (.resumeSweepStep .rebase newHead CheckStep.allCore)
                          stepStartedAtMs := nowMs } nowMs [])
                    | none =>
                      match enterSweepStep s.branchRuns led1 nextSeq brCust CheckStep.allCore newHead nowMs with
                      | .error err => .error err
                      | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)
        | other => .error (.invalidPhase "parkedForOwner" (reprStr other))

def handleRetryParkedStep
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord) : Except DomainRejection StepJournalDisposition :=
  match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | .error err => .error err
  | .ok () =>
    let isCleanCustody :=
      match br.custody with
      | some (.pipelineOwned _ _ _ .clean) => true
      | _ => false
    match br.phase with
    | .parkedForOwner _ (.resumeWorktreePrepare subHead) =>
      let cmd := EffectCommand.prepareWorktree br.runId s.ledger.repo br.branch subHead
      let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .prepareWorktree cmd
      .ok (finalizeTransition s s.ledger
        { br with
          phase := .awaitingEffect pend .afterWorktreePrepare
          reconcileAttempts := 0
          stepStartedAtMs := nowMs
          roundStartedAtMs := nowMs } nowMs [pend.command])
    | .parkedForOwner _ (.resumeResweepPrepare parkedHead targetHead rem repairStep) =>
      let cmd := EffectCommand.prepareResweepWorktree br.runId s.ledger.repo br.branch parkedHead targetHead
      let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .prepareResweep cmd
      .ok (finalizeTransition s s.ledger
        { br with
          phase := .awaitingEffect pend (.afterResweepWorktree parkedHead targetHead (normalizeCheckSteps rem) repairStep)
          reconcileAttempts := 0
          stepStartedAtMs := nowMs
          roundStartedAtMs := nowMs } nowMs [pend.command])
    | .parkedForOwner reasons (.resumeSweepStep step headSha rem) =>
      if reasons.toList.any (fun | .protectedPathModified _ => true | _ => false) then
        .error (.invalidPhase "use approveProtectedPathModification for protectedPathModified" (reprStr reasons.toList))
      else
        let effRem := if rem.isEmpty then CheckStep.allCore else rem
        let nextStep := nextSweepStep? (normalizeCheckSteps effRem)
        if (step != .rebase || nextStep != some .rebase) && !isCleanCustody then
          .error (.authorityRejected (.worktreeNotClean "cannot retry non-rebase sweep step on unclean worktree"))
        else
          match enterSweepStep s.branchRuns s.ledger nextSeq br effRem headSha nowMs with
          | .error err => .error err
          | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)
    | .parkedForOwner _ (.clearVerifyNoSurface headSha rem) =>
      if !isCleanCustody then
        .error (.authorityRejected (.worktreeNotClean "cannot retry verify no-surface on unclean worktree"))
      else
        match enterSweepStep s.branchRuns s.ledger nextSeq br rem headSha nowMs with
        | .error err => .error err
        | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)
    | .parkedForOwner _ (.resumePublish headSha) =>
      if !br.stagedClosures.isEmpty then
        .error (.openOrUnclosedDefectsRemain br.stagedClosures.length)
      else
        match NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 br.defects) with
        | some rs =>
          .ok (finalizeTransition s s.ledger
            { br with
              custody := restorePipelineCustodyFromPush br.custody br.submittedHead headSha
              phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
              stepStartedAtMs := nowMs } nowMs [])
        | none =>
          let cmd := EffectCommand.preparePublishFacts br.runId s.ledger.repo br.branch headSha
          let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .preparePublishFacts cmd
          .ok (finalizeTransition s s.ledger
            { br with
              phase := .awaitingEffect pend (.afterPublishFacts headSha)
              reconcileAttempts := 0
              stepStartedAtMs := nowMs
              roundStartedAtMs := nowMs } nowMs [pend.command])
    | .parkedForOwner _ (.resumeCI headSha prRef) =>
      .ok (finalizeTransition s s.ledger
        { br with
          phase := .awaitingCI headSha prRef
          ciPollAttempts := 0
          stepStartedAtMs := nowMs
          roundStartedAtMs := nowMs } nowMs [.pollForgeCI br.runId prRef headSha])
    | .parkedForOwner _ (.resumeTwoPartClosure _ _)
    | .parkedForOwner _ (.resumeCleanup _) =>
      .error (.invalidPhase "parkedForOwner(retryable target)" (reprStr br.phase))
    | other => .error (.invalidPhase "parkedForOwner(retryable target)" (reprStr other))

def handleRetryCleanup
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord) : Except DomainRejection StepJournalDisposition :=
  match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | .error err => .error err
  | .ok () =>
    match br.phase with
    | .parkedForOwner _ (.resumeCleanup termOutcome) =>
      match requireActiveWorktreeId br with
      | .error err => .error err
      | .ok wtId =>
        let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .cleanupWorktree
          (.cleanupWorktree br.runId wtId)
        .ok (finalizeTransition s s.ledger
          { br with
            phase := .awaitingEffect pend (.afterCleanup termOutcome)
            reconcileAttempts := 0
            stepStartedAtMs := nowMs
            roundStartedAtMs := nowMs } nowMs [pend.command])
    | other => .error (.invalidPhase "parkedForOwner(resumeCleanup)" (reprStr other))

def handleOverrideBlockingCI
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord)
    (rat : NonVacuousRationale) : Except DomainRejection StepJournalDisposition :=
  match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | .error err => .error err
  | .ok () =>
    match br.phase with
    | .parkedForOwner reasons (.resumeCI headSha prRef) =>
      if !reasons.toList.any (fun | .forgeCIBlocking _ => true | _ => false) then
        .error (.invalidPhase "parkedForOwner(forgeCIBlocking)" (reprStr reasons.toList))
      else
        let brOv :=
          { br with
            ciOverrideRationale := some rat
            passedWithOverride := true }
        let termOutcome := TerminalOutcomeKind.passedWithClosure headSha (some prRef) true
        scheduleCleanupOrParkForSafety s nowMs nextSeq brOv headSha termOutcome true
    | other => .error (.invalidPhase "parkedForOwner(resumeCI)" (reprStr other))

def handleApproveProtectedPathModification
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord) : Except DomainRejection StepJournalDisposition :=
  match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
  | .error err => .error err
  | .ok () =>
    match br.phase with
    | .parkedForOwner reasons (.resumeSweepStep _ headSha rem) =>
      if !reasons.toList.any (fun | .protectedPathModified _ => true | _ => false) then
        .error (.invalidPhase "parkedForOwner(protectedPathModified)" (reprStr reasons.toList))
      else
        let effRem := if rem.isEmpty then CheckStep.allCore else rem
        match enterSweepStep s.branchRuns s.ledger nextSeq br effRem headSha nowMs with
        | .error err => .error err
        | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)
    | other => .error (.invalidPhase "parkedForOwner(protectedPathModified)" (reprStr other))

def handleAbortRun
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord)
    (reason : String) : Except DomainRejection StepJournalDisposition :=
  match br.phase with
  | .cleanPass _ _ | .passedWithClosure _ _ _ | .aborted _ _ =>
    .error (.invalidPhase "active non-terminal phase" (reprStr br.phase))
  | .awaitingEffect _ _ =>
    .error (.invalidPhase "non-awaitingEffect phase (settle or reconcile in-flight effect first)" (reprStr br.phase))
  | .parkedForOwner _ (.resumeCleanup out) =>
    if out.isPublishedPass then
      .error (.invalidPhase "cannot abort an already-published pass; use retryCleanup" (reprStr out))
    else
      match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
      | .error err => .error err
      | .ok () =>
        .ok (finalizeTransition s s.ledger
          { br with
            stagedClosures := []
            phase := .aborted reason out.headSha
            stepStartedAtMs := nowMs } nowMs [])
  | .parkedForOwner _ (.resumeResweepPrepare parkedHead _ _ _) =>
    match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
    | .error err => .error err
    | .ok () =>
      .ok (finalizeTransition s s.ledger
        { br with
          stagedClosures := []
          phase := .aborted reason parkedHead
          stepStartedAtMs := nowMs } nowMs [])
  | .sweeping _ _ _ | .firstPrinciplesRCA _ _ _ | .awaitingCI _ _ | .parkedForOwner _ _ =>
    match validatePersistedAuthorityRecord s.ledger.ownership ownerRec true allAuthors false with
    | .error err => .error err
    | .ok () =>
      let heldHead := currentHeadOfRun br
      let br1 := { br with stagedClosures := [] }
      let abortWithoutCleanup : Except DomainRejection StepJournalDisposition :=
        .ok (finalizeTransition s s.ledger
          { br1 with phase := .aborted reason heldHead, stepStartedAtMs := nowMs } nowMs [])
      let abortWithCleanup (wtId : String) : Except DomainRejection StepJournalDisposition :=
        match validateWorktreeId wtId with
        | .error err => .error err
        | .ok cleanWtId =>
          let pend := mkPendingEffectAtSeq s.ledger.repo br1.runId nextSeq .cleanupWorktree
            (.cleanupWorktree br1.runId cleanWtId)
          let nextRoundStart := if br1.phase.isParked then nowMs else br1.roundStartedAtMs
          .ok (finalizeTransition s s.ledger
            { br1 with
              phase := .awaitingEffect pend (.afterCleanup (.aborted reason heldHead))
              reconcileAttempts := 0
              stepStartedAtMs := nowMs
              roundStartedAtMs := nextRoundStart } nowMs [pend.command])
      match br1.custody with
      | some (.pipelineOwned wtId subHead curHead .clean) =>
        if curHead == heldHead && curHead == subHead && curHead == br1.submittedHead then
          abortWithCleanup wtId
        else
          abortWithoutCleanup
      | some (.pushInProgress wtId curHead _ _)
      | some (.strandedRecoverable wtId curHead _ _) =>
        if curHead == heldHead then
          abortWithCleanup wtId
        else
          abortWithoutCleanup
      | some (.pipelineOwned _ _ _ .dirtyUncommitted)
      | some (.pipelineOwned _ _ _ .untrackedFiles)
      | some (.pipelineOwned _ _ _ .inProgressGitOp)
      | some (.pipelineOwned _ _ _ .assumeUnchangedOrSkipWorktree)
      | some (.pipelineOwned _ _ _ .dirtySubmodule)
      | some (.pipelineOwned _ _ _ .unreadableStatus)
      | some (.userOwned _)
      | some (.custodyReturned _ _)
      | none =>
        abortWithoutCleanup

def handleOwnerDecided
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (runId? : Option RunId)
    (decision : PersistedOwnerDecision) : Except DomainRejection StepJournalDisposition :=
  match decision with
  | .reopenAcceptedRisk ownerRec src rat =>
    handleReopenAcceptedRisk s nowMs nextSeq ownerRec src rat
  | otherDec =>
    match runId? with
    | none => .error (.invalidPhase "runId required for run-scoped OwnerDecision" "none")
    | some rid =>
      match requireBranchRun s rid with
      | .error err => .error err
      | .ok br =>
        let allAuthors := allActiveAuthorsForRun s.ledger br
        match otherDec with
        | .approveCleanNoSurface ownerRec =>
          handleApproveCleanNoSurface s nowMs nextSeq br allAuthors ownerRec
        | .approveScopedShippedException ownerRec did rat =>
          handleApproveScopedShippedException s nowMs nextSeq br ownerRec did rat
        | .acceptSystemicRisk ownerRec src rat =>
          handleAcceptSystemicRisk s nowMs nextSeq br ownerRec src rat
        | .certifyOwnerElimination ownerRec src forms landedSha churnAck =>
          handleCertifyOwnerElimination s nowMs nextSeq br ownerRec src forms landedSha churnAck
        | .directRepair ownerRec step fixerActor churnAck =>
          handleDirectRepair s nowMs nextSeq br allAuthors ownerRec step fixerActor churnAck
        | .resumeAfterExternalFix ownerRec newHead cleanliness fixerActor modifiedPaths churnAck =>
          handleResumeAfterExternalFix s nowMs nextSeq br allAuthors ownerRec newHead cleanliness fixerActor modifiedPaths churnAck
        | .retryParkedStep ownerRec =>
          handleRetryParkedStep s nowMs nextSeq br allAuthors ownerRec
        | .retryCleanup ownerRec =>
          handleRetryCleanup s nowMs nextSeq br allAuthors ownerRec
        | .overrideBlockingCI ownerRec rat =>
          handleOverrideBlockingCI s nowMs nextSeq br allAuthors ownerRec rat
        | .approveProtectedPathModification ownerRec _ =>
          handleApproveProtectedPathModification s nowMs nextSeq br allAuthors ownerRec
        | .abortRun ownerRec reason =>
          handleAbortRun s nowMs nextSeq br allAuthors ownerRec reason
        | .reopenAcceptedRisk _ _ _ =>
          .error (.internalInvariantViolation "unreachable reopenAcceptedRisk branch")

end

end VandVCore
