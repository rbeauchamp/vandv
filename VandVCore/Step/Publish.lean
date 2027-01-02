module

public import VandVCore.Step.Sweep

namespace VandVCore

@[expose] public section

def applyPolicyLoaded
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (pol : TrustedPolicySnapshot) : Except DomainRejection StepJournalDisposition :=
  if pol.repo != s.ledger.repo then
    .error (.repoMismatch s.ledger.repo pol.repo)
  else if pol.trustedDefaultBranch != brSettled.branch.defaultBranch then
    .error (.branchMismatch brSettled.branch.defaultBranch pol.trustedDefaultBranch)
  else
    let brPol := { brSettled with policy := some pol }
    let cmd := EffectCommand.prepareWorktree brPol.runId s.ledger.repo brPol.branch brPol.submittedHead
    let nextPend := mkPendingEffectAtSeq s.ledger.repo brPol.runId nextSeq .prepareWorktree cmd
    .ok (finalizeTransition s s.ledger
      { brPol with
        phase := .awaitingEffect nextPend .afterWorktreePrepare
        stepStartedAtMs := nowMs } nowMs [nextPend.command])

def applyWorktreePrepared
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (wtId : String)
    (headSha : CommitSha)
    (cleanliness : WorktreeCleanliness) : Except DomainRejection StepJournalDisposition :=
  match validateWorktreeId wtId with
  | .error err => .error err
  | .ok cleanWtId =>
    if headSha != brSettled.submittedHead then
      .error (.headMismatch brSettled.submittedHead headSha)
    else if cleanliness != .clean then
      let reason := ParkingReason.pushSafetyBlocked s!"prepared worktree not clean: {reprStr cleanliness}"
      .ok (finalizeTransition s s.ledger
        { brSettled with
          custody := some (.pipelineOwned cleanWtId brSettled.submittedHead headSha cleanliness)
          phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeWorktreePrepare brSettled.submittedHead)
          stepStartedAtMs := nowMs } nowMs [])
    else
      let brWt := { brSettled with custody := some (.pipelineOwned cleanWtId brSettled.submittedHead headSha .clean) }
      match enterSweepStep s.branchRuns s.ledger nextSeq brWt CheckStep.allCore headSha nowMs with
      | .error err => .error err
      | .ok (led', br', cmds) => .ok (finalizeTransition s led' br' nowMs cmds)

def applyResweepWorktreePrepared
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (parkedHead targetHead : CommitSha)
    (pendingRecheck : List CheckStep)
    (repairStep : CheckStep)
    (observedHead : CommitSha)
    (cleanliness : WorktreeCleanliness)
    (prepareOk : Bool)
    (modifiedPaths : List String) : Except DomainRejection StepJournalDisposition :=
  match brSettled.policy with
  | none => .error .policyNotLoaded
  | some pol =>
    let normRecheck := normalizeCheckSteps pendingRecheck
    if cleanliness != .clean || !prepareOk then
      let moved := observedHead != parkedHead
      let reason := ParkingReason.pushSafetyBlocked
        s!"author re-sweep worktree prepare unsafe (clean={cleanliness == .clean}, prepareOk={prepareOk})"
      .ok (finalizeTransition s s.ledger
        { brSettled with
          stagedClosures := if moved then [] else brSettled.stagedClosures
          verifiedUpstreamCommits := if moved then [] else brSettled.verifiedUpstreamCommits
          custody := updateCustodyHead brSettled.custody brSettled.submittedHead observedHead cleanliness
          phase := .parkedForOwner (NonEmptyList.singleton reason)
            (.resumeResweepPrepare parkedHead targetHead normRecheck repairStep)
          stepStartedAtMs := nowMs } nowMs [])
    else if observedHead != targetHead then
      .error (.headMismatch targetHead observedHead)
    else
      let led1 := { s.ledger with totalFixReworkRounds := s.ledger.totalFixReworkRounds + 1 }
      let brRounds :=
        match repairStep with
        | .verify =>
          { brSettled with verifyRepairRounds := min (brSettled.verifyRepairRounds + 1) pol.verifyMaxFixRounds }
        | _ =>
          { brSettled with reviewRepairRounds := min (brSettled.reviewRepairRounds + 1) pol.reviewMaxFixRounds }
      let nextResweepHeads :=
        if brSettled.allSubmittedHeads.contains targetHead then
          brSettled.resweepSubmittedHeads
        else
          brSettled.resweepSubmittedHeads ++ [targetHead]
      let brCust :=
        { brRounds with
          resweepSubmittedHeads := nextResweepHeads
          custody := updateCustodyHead brRounds.custody brRounds.submittedHead targetHead .clean
          verifiedUpstreamCommits := []
          stepResumeAttempts := 0 }
      match NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
      | some protNel =>
        .ok (finalizeTransition s led1
          { brCust with
            stagedClosures := []
            phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
              (.resumeSweepStep .rebase targetHead CheckStep.allCore)
            stepStartedAtMs := nowMs } nowMs [])
      | none =>
        if hasReservedSM1Defect s.ledger.sm1 brCust.defects ||
           !brCust.stagedClosures.all isNonWaivingStagedProposal ||
           hasUnfixedStagedAtHead brCust.defects brCust.stagedClosures targetHead then
          let unresolved := collectUnresolvedParkingReasons s.ledger.sm1 brCust.defects
          let rs := (NonEmptyList.ofList? unresolved).getD
            (NonEmptyList.singleton (.pushSafetyBlocked "author re-sweep preconditions no longer hold at settlement"))
          .ok (finalizeTransition s led1
            { brCust with
              stagedClosures := []
              phase := .parkedForOwner rs (.resumeTwoPartClosure targetHead CheckStep.allCore)
              stepStartedAtMs := nowMs } nowMs [])
        else
          match enterSweepStep s.branchRuns led1 nextSeq brCust CheckStep.allCore targetHead nowMs with
          | .error err => .error err
          | .ok (led', br', cmds) => .ok (finalizeTransition s led' (resetRoundIfWorking nowMs br') nowMs cmds)

def applyRebaseCompleted
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (baseHead : CommitSha)
    (pendingRecheck : List CheckStep)
    (newHead : CommitSha)
    (cleanliness : WorktreeCleanliness)
    (targetBaseAnc custodyPres : Bool)
    (modifiedPaths : List String) : Except DomainRejection StepJournalDisposition :=
  match brSettled.policy with
  | none => .error .policyNotLoaded
  | some pol =>
    let normRecheck := normalizeCheckSteps pendingRecheck
    let verifiedCommits' := if newHead != baseHead then [] else brSettled.verifiedUpstreamCommits
    if cleanliness != .clean || !targetBaseAnc || !custodyPres then
      let parkRecheck := if newHead != baseHead then CheckStep.allCore else normRecheck
      let reason := ParkingReason.pushSafetyBlocked
        s!"rebase unsafe (clean={cleanliness == .clean}, baseAncestor={targetBaseAnc}, custody={custodyPres})"
      .ok (finalizeTransition s s.ledger
        { brSettled with
          stagedClosures := []
          verifiedUpstreamCommits := verifiedCommits'
          custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead cleanliness
          phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeSweepStep .rebase newHead parkRecheck)
          stepStartedAtMs := nowMs } nowMs [])
    else
      match NonEmptyList.ofList? (matchProtectedPaths pol modifiedPaths) with
      | some protNel =>
        let brProt :=
          { brSettled with
            stagedClosures := []
            verifiedUpstreamCommits := verifiedCommits'
            custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead .clean
            phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
              (.resumeSweepStep .rebase newHead CheckStep.allCore)
            stepStartedAtMs := nowMs }
        .ok (finalizeTransition s s.ledger brProt nowMs [])
      | none =>
        let brReb :=
          { brSettled with
            custody := updateCustodyHead brSettled.custody brSettled.submittedHead newHead .clean
            verifiedUpstreamCommits := verifiedCommits' }
        let effectiveRecheck := if newHead != baseHead then CheckStep.allCore else normRecheck
        match advanceAfterCleanStep s.branchRuns s.ledger nextSeq brReb .rebase effectiveRecheck newHead nowMs with
        | .error err => .error err
        | .ok (led', br', cmds) => .ok (finalizeTransition s led' br' nowMs cmds)

def resolveRepairActorCompatibility
    (s : KernelState)
    (brSettled : BranchRunState)
    (newActors : List ActorId) : Except DomainRejection (BranchRunState × Option String) :=
  if newActors.isEmpty then
    .ok (brSettled, none)
  else
    match validateActorsCompatibleWithExistingCertifiers s (brSettled.changes.map (·.changeId)) newActors with
    | .ok () => .ok (brSettled, none)
    | .error (.authorityRejected (.authorFixerConflict a)) =>
      if brSettled.stagedClosures.isEmpty then
        .error (.authorityRejected (.authorFixerConflict a))
      else
        let brNoStaged := { brSettled with stagedClosures := [] }
        let sNoStaged : KernelState := { s with branchRuns := upsertBranchRun s.branchRuns brNoStaged }
        match validateActorsCompatibleWithExistingCertifiers sNoStaged (brNoStaged.changes.map (·.changeId)) newActors with
        | .error err => .error err
        | .ok () => .ok (brNoStaged, some a)
    | .error e => .error e

def applyRepairCommitLanded
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (baseHead : CommitSha)
    (nextRecheck : List CheckStep)
    (dispatchedFixer : ActorId)
    (newHead : CommitSha)
    (cleanliness : WorktreeCleanliness)
    (actualFixer : ActorId)
    (modifiedPaths : List String) : Except DomainRejection StepJournalDisposition :=
  match brSettled.policy with
  | none => .error .policyNotLoaded
  | some pol =>
    let actors := ([dispatchedFixer, actualFixer]).eraseDups
    let newActors := actors.filter (fun a => !isActorRecordedOnAllChanges brSettled a)
    match resolveRepairActorCompatibility s brSettled newActors with
    | .error err => .error err
    | .ok (brAfterCompat, stagedConflictActor?) =>
      let (led2, br2) :=
        actors.foldl (fun (accLed, accBr) a => recordFixerOnRun accLed accBr a) (s.ledger, brAfterCompat)
      let normRecheck := normalizeCheckSteps nextRecheck
      let parkRecheck := if newHead != baseHead then CheckStep.allCore else normRecheck
      let firstStep := (nextSweepStep? parkRecheck).getD .rebase
      let verifiedCommits' := if newHead != baseHead then [] else br2.verifiedUpstreamCommits
      if cleanliness != .clean then
        let uncleanReason := ParkingReason.pushSafetyBlocked s!"repair commit left worktree unclean: {reprStr cleanliness}"
        let reasons : NonEmptyList ParkingReason :=
          match stagedConflictActor? with
          | some a =>
            ⟨.checkerProtocolViolation .verify s!"repair fixer ({a}) conflicted with staged certifier; staged closures cleared",
             [uncleanReason]⟩
          | none => NonEmptyList.singleton uncleanReason
        .ok (finalizeTransition s led2
          { br2 with
            stagedClosures := []
            verifiedUpstreamCommits := verifiedCommits'
            custody := updateCustodyHead br2.custody br2.submittedHead newHead cleanliness
            phase := .parkedForOwner reasons (.resumeSweepStep firstStep newHead parkRecheck)
            stepStartedAtMs := nowMs } nowMs [])
      else if newHead == baseHead then
        .error (.incompatibleEffectOutcome "repair commit did not advance commit head")
      else
        let ledRep := { led2 with totalFixReworkRounds := led2.totalFixReworkRounds + 1 }
        let prot := matchProtectedPaths pol modifiedPaths
        let brRepaired :=
          { br2 with
            custody := updateCustodyHead br2.custody br2.submittedHead newHead .clean
            verifiedUpstreamCommits := [] }
        match stagedConflictActor?, NonEmptyList.ofList? prot with
        | none, none =>
          match enterSweepStep s.branchRuns ledRep nextSeq brRepaired normRecheck newHead nowMs with
          | .error err => .error err
          | .ok (led', br', cmds) => .ok (finalizeTransition s led' br' nowMs cmds)
        | none, some protNel =>
          .ok (finalizeTransition s ledRep
            { brRepaired with
              stagedClosures := []
              phase := .parkedForOwner (NonEmptyList.singleton (.protectedPathModified protNel))
                (.resumeSweepStep .rebase newHead CheckStep.allCore)
              stepStartedAtMs := nowMs } nowMs [])
        | some a, none =>
          let reason := ParkingReason.checkerProtocolViolation .verify
            s!"landed repair commit fixer ({a}) conflicted with staged certifier; staged closures cleared for re-sweep"
          .ok (finalizeTransition s ledRep
            { brRepaired with
              stagedClosures := []
              phase := .parkedForOwner (NonEmptyList.singleton reason)
                (.resumeSweepStep .rebase newHead CheckStep.allCore)
              stepStartedAtMs := nowMs } nowMs [])
        | some a, some protNel =>
          let reasons : NonEmptyList ParkingReason :=
            ⟨.protectedPathModified protNel,
             [.checkerProtocolViolation .verify
               s!"landed repair commit fixer ({a}) conflicted with staged certifier; staged closures cleared for re-sweep"]⟩
          .ok (finalizeTransition s ledRep
            { brRepaired with
              stagedClosures := []
              phase := .parkedForOwner reasons
                (.resumeSweepStep .rebase newHead CheckStep.allCore)
              stepStartedAtMs := nowMs } nowMs [])

def isStagedOwnerShippedException (repo : RepoId) (p : PersistedClosureProposal) : Bool :=
  p.certifierRecord.repo == repo &&
  p.certifierRecord.wasOwnerAuthority &&
  p.certifierRecord.origin == .explicitInteractive &&
  match p.instanceAction with
  | .requestScopedShippedException _ => true
  | .fixedBeforeLanding => false

def buildVerifiedElimStagedProposal
    (repo : RepoId)
    (stagedClosures : List PersistedClosureProposal)
    (hasMatchingElimForSource : Bool)
    (forms : NonEmptyList EliminationForm)
    (landedSha : CommitSha)
    (certRec : PersistedAuthorityRecord)
    (churnAck : Option NonVacuousRationale)
    (d : ChangeDefect) : Option PersistedClosureProposal :=
  let isExplicitOwner := certRec.wasOwnerAuthority && certRec.origin == .explicitInteractive
  let prev? := stagedClosures.find? (fun p => p.defectId == d.defectId)
  let stagedShippedExc :=
    match prev? with
    | some prev => isStagedOwnerShippedException repo prev
    | none => false
  let hasShippedExc := (matchingShippedException? repo d).isSome || stagedShippedExc
  if hasShippedExc && !isExplicitOwner then
    none
  else
    match prev? with
    | some prev =>
      if prev.systemicAction == .proposeEliminatedUpstream forms landedSha &&
         prev.certifierRecord == certRec then
        some { prev with churnAck := churnAck.orElse (fun _ => prev.churnAck) }
      else if prev.systemicAction == .keepStanding && hasMatchingElimForSource then
        none
      else
        let instAct :=
          if stagedShippedExc then prev.instanceAction
          else defaultInstanceActionForDefect repo d
        let keptFixer :=
          match prev.fixerActor with
          | some fx => if authorityConflictsWithAuthor certRec true fx then none else some fx
          | none => none
        some
          { defectId := d.defectId
            instanceAction := instAct
            systemicAction := .proposeEliminatedUpstream forms landedSha
            certifierRecord := certRec
            fixerActor := keptFixer
            churnAck := churnAck }
    | none =>
      let instAct := defaultInstanceActionForDefect repo d
      some
        { defectId := d.defectId
          instanceAction := instAct
          systemicAction := .proposeEliminatedUpstream forms landedSha
          certifierRecord := certRec
          fixerActor := none
          churnAck := churnAck }

def applyUpstreamCommitVerified
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (src : DefectSource)
    (forms : NonEmptyList EliminationForm)
    (landedSha : CommitSha)
    (certRec : PersistedAuthorityRecord)
    (churnAck : Option NonVacuousRationale)
    (headSha : CommitSha)
    (rem : List CheckStep)
    (verifiedSha : CommitSha)
    (commitExists isAncOrPinned : Bool) : Except DomainRejection StepJournalDisposition :=
  if verifiedSha != landedSha then
    .error (.headMismatch landedSha verifiedSha)
  else if !commitExists || !isAncOrPinned then
    let reason := ParkingReason.checkerProtocolViolation .verify
      s!"claimed upstream elimination commit {landedSha.value} not found or not ancestor/pinned"
    .ok (finalizeTransition s s.ledger
      { brSettled with
        stagedClosures := pruneStagedForSource brSettled.defects brSettled.stagedClosures src
        phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
        stepStartedAtMs := nowMs } nowMs [])
  else
    let verifiedCommits' := (brSettled.verifiedUpstreamCommits ++ [landedSha]).eraseDups
    let matchingDefs := brSettled.defects.filter (fun d => d.source == src)
    if matchingDefs.isEmpty then
      .error (.invalidSM1Transition s!"no active defect references {src.render}")
    else
      let elimAuthors := activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger brSettled brSettled.defects src
      match validatePersistedAuthorityRecord s.ledger.ownership certRec false elimAuthors true with
      | .error _ =>
        let reason := ParkingReason.checkerProtocolViolation .verify
          s!"upstream elimination certifier {certRec.actor.value} conflicts with active authors for {src.render}"
        .ok (finalizeTransition s s.ledger
          { brSettled with
            stagedClosures := pruneStagedForSource brSettled.defects brSettled.stagedClosures src
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
            stepStartedAtMs := nowMs } nowMs [])
      | .ok () =>
        let hasMatchingElimForSource : Bool :=
          brSettled.stagedClosures.any fun p =>
            p.systemicAction == .proposeEliminatedUpstream forms landedSha &&
            matchingDefs.any (fun md => md.defectId == p.defectId)
        let newStaged :=
          matchingDefs.filterMap
            (buildVerifiedElimStagedProposal s.ledger.repo brSettled.stagedClosures hasMatchingElimForSource
              forms landedSha certRec churnAck)
        let newIds := newStaged.map (·.defectId)
        let keptStaged := brSettled.stagedClosures.filter fun p => !newIds.contains p.defectId
        let allStaged := orderProposalsForEval (keptStaged ++ newStaged)
        let brStaged :=
          { brSettled with
            verifiedUpstreamCommits := verifiedCommits'
            stagedClosures := allStaged }
        let postSweepUnchanged :=
          rem.isEmpty &&
          allStaged.length == brSettled.stagedClosures.length &&
          allStaged.all (fun p => brSettled.stagedClosures.contains p)
        match resumeAfterTwoPartUpdate s s.ledger nextSeq brStaged headSha rem nowMs [] true postSweepUnchanged with
        | .error err => .error err
        | .ok (led', br', cmds) => .ok (finalizeTransition s led' br' nowMs cmds)

def applyPublishFactsReady
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (headSha : CommitSha)
    (plan : PrePushSafetyPlan)
    (livePr : Option ForgePRInfo) : Except DomainRejection StepJournalDisposition :=
  if plan.proposedHead != headSha then
    .error (.headMismatch headSha plan.proposedHead)
  else
    let prBranchCheck : Except DomainRejection Unit :=
      match livePr with
      | some pr =>
        if pr.branch != brSettled.branch.branch then .error (.branchMismatch brSettled.branch.branch pr.branch)
        else .ok ()
      | none => .ok ()
    match prBranchCheck with
    | .error err => .error err
    | .ok () =>
      let openCount := (brSettled.defects.filter (fun d => !d.isClosed)).length
      if openCount > 0 then
        .error (.openOrUnclosedDefectsRemain openCount)
      else if !brSettled.stagedClosures.isEmpty then
        .error (.openOrUnclosedDefectsRemain brSettled.stagedClosures.length)
      else
        match NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects) with
        | some rs =>
          .ok (finalizeTransition s s.ledger
            { brSettled with
              custody := restorePipelineCustodyFromPush brSettled.custody brSettled.submittedHead headSha
              phase := .parkedForOwner rs (.resumeTwoPartClosure headSha [])
              stepStartedAtMs := nowMs } nowMs [])
        | none =>
          match brSettled.policy with
          | none => .error .policyNotLoaded
          | some pol =>
            let effectiveBase := resolveEffectiveBaseBranch pol livePr
            match livePr with
            | some pr =>
              let cmd := EffectCommand.writePrePushAttestation brSettled.runId pr.prRef plan.proposedHead
              let pend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId nextSeq .prePushAttest cmd
              .ok (finalizeTransition s s.ledger
                { brSettled with
                  phase := .awaitingEffect pend (.afterPrePushAttestation plan pr.prRef effectiveBase)
                  stepStartedAtMs := nowMs } nowMs [pend.command])
            | none =>
              match requireActiveWorktreeId brSettled with
              | .error err => .error err
              | .ok wtId =>
                let witness := PushSafetyWitness.forNewBranch plan
                let cmd := EffectCommand.pushWithSafety brSettled.runId witness
                let pend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId nextSeq .pushSafety cmd
                .ok (finalizeTransition s s.ledger
                  { brSettled with
                    custody := some (.pushInProgress wtId witness.proposedHead witness.archiveRef false)
                    phase := .awaitingEffect pend (.afterPush witness.proposedHead effectiveBase none)
                    stepStartedAtMs := nowMs } nowMs [pend.command])

def applyPrePushAttestationWritten
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (plan : PrePushSafetyPlan)
    (expectedPr : PullRequestRef)
    (baseBranch : String)
    (attestedPr : PullRequestRef)
    (attestedHead : CommitSha) : Except DomainRejection StepJournalDisposition :=
  if attestedPr != expectedPr then
    .error (.prRefMismatch expectedPr attestedPr)
  else if attestedHead != plan.proposedHead then
    .error (.headMismatch plan.proposedHead attestedHead)
  else
    let openCount := (brSettled.defects.filter (fun d => !d.isClosed)).length
    if openCount > 0 then
      .error (.openOrUnclosedDefectsRemain openCount)
    else if !brSettled.stagedClosures.isEmpty then
      .error (.openOrUnclosedDefectsRemain brSettled.stagedClosures.length)
    else
      match NonEmptyList.ofList? (collectUnresolvedParkingReasons s.ledger.sm1 brSettled.defects) with
      | some rs =>
        .ok (finalizeTransition s s.ledger
          { brSettled with
            custody := restorePipelineCustodyFromPush brSettled.custody brSettled.submittedHead plan.proposedHead
            phase := .parkedForOwner rs (.resumeTwoPartClosure plan.proposedHead [])
            stepStartedAtMs := nowMs } nowMs [])
      | none =>
        match requireActiveWorktreeId brSettled with
        | .error err => .error err
        | .ok wtId =>
          let witness := PushSafetyWitness.afterVerifiedAttestation plan expectedPr
          let cmd := EffectCommand.pushWithSafety brSettled.runId witness
          let nextPend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId nextSeq .pushSafety cmd
          .ok (finalizeTransition s s.ledger
            { brSettled with
              custody := some (.pushInProgress wtId witness.proposedHead witness.archiveRef true)
              phase := .awaitingEffect nextPend (.afterPush witness.proposedHead baseBranch witness.existingPr)
              stepStartedAtMs := nowMs } nowMs [nextPend.command])

def applyPushSucceeded
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (proposedHead : CommitSha)
    (baseBranch : String)
    (pushedHead : CommitSha) : Except DomainRejection StepJournalDisposition :=
  if pushedHead != proposedHead then
    .error (.headMismatch proposedHead pushedHead)
  else
    let cmd := EffectCommand.publishPullRequest brSettled.runId brSettled.branch baseBranch pushedHead brSettled.closingRefs
    let nextPend := mkPendingEffectAtSeq s.ledger.repo brSettled.runId nextSeq .publishPr cmd
    .ok (finalizeTransition s s.ledger
      { brSettled with
        phase := .awaitingEffect nextPend (.afterPublishPR pushedHead)
        stepStartedAtMs := nowMs } nowMs [nextPend.command])

def applyPushCasConflict
    (s : KernelState)
    (nowMs : Nat)
    (brSettled : BranchRunState)
    (proposedHead : CommitSha) : Except DomainRejection StepJournalDisposition :=
  match requireActiveWorktreeId brSettled with
  | .error err => .error err
  | .ok wtId =>
    let arch :=
      match brSettled.custody with
      | some (.pushInProgress _ _ a _) => a
      | some (.strandedRecoverable _ _ a _) => a
      | _ => pendingArchiveRef
    let reason := ParkingReason.pushSafetyBlocked "remote ref advanced concurrently; CAS refused force overwrite"
    .ok (finalizeTransition s s.ledger
      { brSettled with
        custody := some (.strandedRecoverable wtId proposedHead arch .diverged)
        phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumePublish proposedHead)
        stepStartedAtMs := nowMs } nowMs [])

def scheduleCleanupOrParkForSafety
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (br : BranchRunState)
    (headSha : CommitSha)
    (termOutcome : TerminalOutcomeKind)
    (resetRound : Bool := false) : Except DomainRejection StepJournalDisposition :=
  match br.custody with
  | some (.pipelineOwned wtId _ curHead cl) =>
    match validateWorktreeId wtId with
    | .error err => .error err
    | .ok cleanWtId =>
      if cl != .clean || curHead != headSha then
        let reason := ParkingReason.pushSafetyBlocked
          s!"refusing automatic worktree cleanup on unsafe worktree state (clean={cl == .clean}, headMatch={curHead == headSha})"
        .ok (finalizeTransition s s.ledger
          { br with
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeCleanup termOutcome)
            ciPollAttempts := 0
            reconcileAttempts := 0
            stepStartedAtMs := nowMs } nowMs [])
      else
        let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .cleanupWorktree
          (.cleanupWorktree br.runId cleanWtId)
        .ok (finalizeTransition s s.ledger
          { br with
            phase := .awaitingEffect pend (.afterCleanup termOutcome)
            ciPollAttempts := 0
            reconcileAttempts := 0
            stepStartedAtMs := nowMs
            roundStartedAtMs := if resetRound then nowMs else br.roundStartedAtMs } nowMs [pend.command])
  | some (.pushInProgress wtId curHead _ _)
  | some (.strandedRecoverable wtId curHead _ _) =>
    match validateWorktreeId wtId with
    | .error err => .error err
    | .ok cleanWtId =>
      if curHead != headSha then
        let reason := ParkingReason.pushSafetyBlocked
          s!"refusing automatic worktree cleanup on head-mismatched worktree state (expected={headSha.value}, observed={curHead.value})"
        .ok (finalizeTransition s s.ledger
          { br with
            phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeCleanup termOutcome)
            ciPollAttempts := 0
            reconcileAttempts := 0
            stepStartedAtMs := nowMs } nowMs [])
      else
        let pend := mkPendingEffectAtSeq s.ledger.repo br.runId nextSeq .cleanupWorktree
          (.cleanupWorktree br.runId cleanWtId)
        .ok (finalizeTransition s s.ledger
          { br with
            phase := .awaitingEffect pend (.afterCleanup termOutcome)
            ciPollAttempts := 0
            reconcileAttempts := 0
            stepStartedAtMs := nowMs
            roundStartedAtMs := if resetRound then nowMs else br.roundStartedAtMs } nowMs [pend.command])
  | some (.userOwned _) | some (.custodyReturned _ _) | none =>
    .error (.internalInvariantViolation "missing active pipeline worktreeId in custody state")

def applyPullRequestPublished
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (brSettled : BranchRunState)
    (headSha : CommitSha)
    (prRef : PullRequestRef)
    (pubHead : CommitSha)
    (attestOk closesOk : Bool) : Except DomainRejection StepJournalDisposition :=
  if pubHead != headSha then
    .error (.headMismatch headSha pubHead)
  else if !attestOk then
    .error (.incompatibleEffectOutcome "published PR attestation does not match pushed head")
  else if !closesOk then
    .error (.incompatibleEffectOutcome "requested --closes references not verified on live PR")
  else
    match brSettled.policy with
    | none => .error .policyNotLoaded
    | some pol =>
      if pol.noCi then
        let withOverride := hasBranchRunOverride brSettled
        let termOutcome : TerminalOutcomeKind :=
          if brSettled.defects.isEmpty && !withOverride then
            .cleanPass headSha (some prRef)
          else
            .passedWithClosure headSha (some prRef) withOverride
        scheduleCleanupOrParkForSafety s nowMs nextSeq brSettled headSha termOutcome
      else
        .ok (finalizeTransition s s.ledger
          { brSettled with
            phase := .awaitingCI headSha prRef
            ciPollAttempts := 0
            stepStartedAtMs := nowMs } nowMs [.pollForgeCI brSettled.runId prRef headSha])

def applyWorktreeCleaned
    (s : KernelState)
    (nowMs : Nat)
    (brSettled : BranchRunState)
    (termOutcome : TerminalOutcomeKind) : StepJournalDisposition :=
  let (ledDone, brDone) :=
    match termOutcome with
    | .cleanPass headSha prRef =>
      let passedCs := (s.ledger.passedChangeSets ++ [brSettled.changeSetId]).eraseDups
      ({ s.ledger with
         passedChangeSets := passedCs
         totalPassedChangeSets := s.ledger.totalPassedChangeSets + 1
         pass1CleanChangeSets := s.ledger.pass1CleanChangeSets + 1 },
       { brSettled with
         custody := some (.custodyReturned headSha none)
         phase := .cleanPass headSha prRef
         stepStartedAtMs := nowMs })
    | .passedWithClosure headSha prRef ov =>
      let passedCs := (s.ledger.passedChangeSets ++ [brSettled.changeSetId]).eraseDups
      ({ s.ledger with
         passedChangeSets := passedCs
         totalPassedChangeSets := s.ledger.totalPassedChangeSets + 1 },
       { brSettled with
         custody := some (.custodyReturned headSha none)
         phase := .passedWithClosure headSha prRef ov
         passedWithOverride := ov
         stepStartedAtMs := nowMs })
    | .aborted reason heldHead =>
      (s.ledger,
       { brSettled with
         custody := some (.custodyReturned heldHead none)
         phase := .aborted reason heldHead
         stepStartedAtMs := nowMs })
  finalizeTransition s ledDone brDone nowMs []

def applyEffectFailed
    (s : KernelState)
    (nowMs : Nat)
    (brSettled : BranchRunState)
    (target : EffectResumeTarget)
    (detail : String) : Except DomainRejection StepJournalDisposition :=
  let brNextRes : Except DomainRejection BranchRunState :=
    match target with
    | .afterPolicyLoad =>
      .ok
        { brSettled with
          phase := .aborted s!"trusted policy load failed: {detail}" (currentHeadOfRun brSettled)
          stepStartedAtMs := nowMs }
    | .afterWorktreePrepare =>
      .ok
        { brSettled with
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"worktree prepare failed: {detail}"))
            (.resumeWorktreePrepare brSettled.submittedHead)
          stepStartedAtMs := nowMs }
    | .afterResweepWorktree parkedHead targetHead pendingRecheck repairStep =>
      .ok
        { brSettled with
          verifiedUpstreamCommits := []
          custody := degradeCustodyCleanliness brSettled.custody brSettled.submittedHead
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"author re-sweep worktree prepare failed: {detail}"))
            (.resumeResweepPrepare parkedHead targetHead (normalizeCheckSteps pendingRecheck) repairStep)
          stepStartedAtMs := nowMs }
    | .afterRebase baseHead pendingRecheck =>
      .ok
        { brSettled with
          stagedClosures := []
          verifiedUpstreamCommits := []
          custody := degradeCustodyCleanliness brSettled.custody brSettled.submittedHead
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"rebase failed: {detail}"))
            (.resumeSweepStep .rebase baseHead (normalizeCheckSteps pendingRecheck))
          stepStartedAtMs := nowMs }
    | .afterRepairCommit baseHead nextRecheck _ =>
      let normRecheck := normalizeCheckSteps nextRecheck
      let firstStep := (nextSweepStep? normRecheck).getD .rebase
      .ok
        { brSettled with
          stagedClosures := []
          verifiedUpstreamCommits := []
          custody := degradeCustodyCleanliness brSettled.custody brSettled.submittedHead
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"repair commit failed: {detail}"))
            (.resumeSweepStep firstStep baseHead normRecheck)
          stepStartedAtMs := nowMs }
    | .afterVerifyUpstreamCommit _ _ _ _ _ headSha rem =>
      .ok
        { brSettled with
          phase := .parkedForOwner (NonEmptyList.singleton (.checkerProtocolViolation .verify s!"upstream commit verification failed: {detail}"))
            (.resumeTwoPartClosure headSha (normalizeCheckSteps rem))
          stepStartedAtMs := nowMs }
    | .afterPublishFacts headSha =>
      .ok
        { brSettled with
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"publish facts preparation failed: {detail}"))
            (.resumePublish headSha)
          stepStartedAtMs := nowMs }
    | .afterPrePushAttestation plan _ _ =>
      .ok
        { brSettled with
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"pre-push attestation failed: {detail}"))
            (.resumePublish plan.proposedHead)
          stepStartedAtMs := nowMs }
    | .afterPush proposedHead _ _ =>
      match requireActiveWorktreeId brSettled with
      | .error err => .error err
      | .ok wtId =>
        let arch :=
          match brSettled.custody with
          | some (.pushInProgress _ _ a _) => a
          | some (.strandedRecoverable _ _ a _) => a
          | _ => pendingArchiveRef
        .ok
          { brSettled with
            custody := some (.strandedRecoverable wtId proposedHead arch .unknown)
            phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"push failed: {detail}"))
              (.resumePublish proposedHead)
            stepStartedAtMs := nowMs }
    | .afterPublishPR headSha =>
      .ok
        { brSettled with
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"pull request publish failed: {detail}"))
            (.resumePublish headSha)
          stepStartedAtMs := nowMs }
    | .afterCleanup termOutcome =>
      .ok
        { brSettled with
          phase := .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked s!"worktree cleanup failed: {detail}"))
            (.resumeCleanup termOutcome)
          stepStartedAtMs := nowMs }
  match brNextRes with
  | .error err => .error err
  | .ok brNext => .ok (finalizeTransition s s.ledger brNext nowMs [])

def applyEffectCompleted
    (s : KernelState)
    (nowMs : Nat)
    (key : IdempotencyKey)
    (outcome : EffectOutcome) : Except DomainRejection StepJournalDisposition :=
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
          let nextSeq := s.seqNo + 1
          let brSettled :=
            { br with
              settledEffects := br.settledEffects ++ [key]
              reconcileAttempts := 0
              lastActivityAtMs := nowMs }
          match target, outcome with
          | .afterPolicyLoad, .policyLoaded pol =>
            applyPolicyLoaded s nowMs nextSeq brSettled pol
          | .afterWorktreePrepare, .worktreePrepared wtId headSha cleanliness =>
            applyWorktreePrepared s nowMs nextSeq brSettled wtId headSha cleanliness
          | .afterResweepWorktree parkedHead targetHead pendingRecheck repairStep,
            .resweepWorktreePrepared observedHead cleanliness prepareOk modifiedPaths =>
            applyResweepWorktreePrepared s nowMs nextSeq brSettled parkedHead targetHead
              pendingRecheck repairStep observedHead cleanliness prepareOk modifiedPaths
          | .afterRebase baseHead pendingRecheck, .rebaseCompleted newHead cleanliness targetBaseAnc custodyPres modifiedPaths =>
            applyRebaseCompleted s nowMs nextSeq brSettled baseHead pendingRecheck newHead cleanliness targetBaseAnc custodyPres modifiedPaths
          | .afterRepairCommit baseHead nextRecheck dispatchedFixer, .repairCommitLanded newHead cleanliness actualFixer modifiedPaths =>
            applyRepairCommitLanded s nowMs nextSeq brSettled baseHead nextRecheck dispatchedFixer newHead cleanliness actualFixer modifiedPaths
          | .afterVerifyUpstreamCommit src forms landedSha certRec churnAck headSha rem,
            .upstreamCommitVerified verifiedSha commitExists isAncOrPinned =>
            applyUpstreamCommitVerified s nowMs nextSeq brSettled src forms landedSha certRec churnAck headSha rem verifiedSha commitExists isAncOrPinned
          | .afterPublishFacts headSha, .publishFactsReady plan livePr =>
            applyPublishFactsReady s nowMs nextSeq brSettled headSha plan livePr
          | .afterPrePushAttestation plan expectedPr baseBranch, .prePushAttestationWritten attestedPr attestedHead =>
            applyPrePushAttestationWritten s nowMs nextSeq brSettled plan expectedPr baseBranch attestedPr attestedHead
          | .afterPush proposedHead baseBranch _, .pushSucceeded pushedHead =>
            applyPushSucceeded s nowMs nextSeq brSettled proposedHead baseBranch pushedHead
          | .afterPush proposedHead _ _, .pushCasConflict _ =>
            applyPushCasConflict s nowMs brSettled proposedHead
          | .afterPublishPR headSha, .pullRequestPublished prRef _ pubHead attestOk closesOk =>
            applyPullRequestPublished s nowMs nextSeq brSettled headSha prRef pubHead attestOk closesOk
          | .afterCleanup termOutcome, .worktreeCleaned =>
            .ok (applyWorktreeCleaned s nowMs brSettled termOutcome)
          | _, .effectFailed detail =>
            applyEffectFailed s nowMs brSettled target detail
          | _, _ =>
            .error (.incompatibleEffectOutcome "effect outcome does not match awaiting PendingEffect")
      | other => .error (.invalidPhase "awaitingEffect" (reprStr other))

def handleForgeCIReported
    (s : KernelState)
    (nowMs nextSeq : Nat)
    (runId : RunId)
    (ci : ForgeCIOutcome) : Except DomainRejection StepJournalDisposition :=
  match requireBranchRun s runId with
  | .error err => .error err
  | .ok br =>
    match br.phase with
    | .awaitingCI headSha prRef =>
      if ci.headSha != headSha then
        .error (.headMismatch headSha ci.headSha)
      else
        match ci with
        | .checksPassed _ | .noCiConfigured _ =>
          let withOverride := hasBranchRunOverride br
          let termOutcome : TerminalOutcomeKind :=
            if br.defects.isEmpty && !withOverride then
              .cleanPass headSha (some prRef)
            else
              .passedWithClosure headSha (some prRef) withOverride
          scheduleCleanupOrParkForSafety s nowMs nextSeq br headSha termOutcome
        | .checksPending _ =>
          if br.ciPollAttempts + 1 >= defaultMaxCIPollAttempts then
            let pr := ParkingReason.forgeCIBlocking "CI polling attempt limit exceeded"
            .ok (finalizeTransition s s.ledger
              { br with
                ciPollAttempts := 0
                phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeCI headSha prRef)
                stepStartedAtMs := nowMs } nowMs [])
          else
            .ok (finalizeTransition s s.ledger
              { br with ciPollAttempts := br.ciPollAttempts + 1 } nowMs [.pollForgeCI br.runId prRef headSha])
        | .emptyChecksRefused _ =>
          if br.ciPollAttempts + 1 < defaultMaxEmptyCIPollAttempts then
            .ok (finalizeTransition s s.ledger
              { br with ciPollAttempts := br.ciPollAttempts + 1 } nowMs [.pollForgeCI br.runId prRef headSha])
          else
            let pr := ParkingReason.forgeCIBlocking "forge reported zero CI checks while no_ci is false"
            .ok (finalizeTransition s s.ledger
              { br with
                ciPollAttempts := 0
                phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeCI headSha prRef)
                stepStartedAtMs := nowMs } nowMs [])
        | .reviewBotParked _ appName =>
          let pr := ParkingReason.forgeCIBlocking s!"review bot check requires owner review: {appName}"
          .ok (finalizeTransition s s.ledger
            { br with
              ciPollAttempts := 0
              phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeCI headSha prRef)
              stepStartedAtMs := nowMs } nowMs [])
        | .checksFailed _ failedNames =>
          let pr := ParkingReason.forgeCIBlocking s!"required CI checks failed: {String.intercalate ", " failedNames.toList}"
          .ok (finalizeTransition s s.ledger
            { br with
              ciPollAttempts := 0
              phase := .parkedForOwner (NonEmptyList.singleton pr) (.resumeCI headSha prRef)
              stepStartedAtMs := nowMs } nowMs [])
    | other => .error (.invalidPhase "awaitingCI" (reprStr other))

end

end VandVCore
