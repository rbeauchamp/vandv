module

public import VandVCore.Step.Owner

namespace VandVCore

@[expose] public section

def stepPersisted (s : KernelState) (nowMs : Nat) (ev : PersistedEvent) :
    Except DomainRejection StepJournalDisposition :=
  match ev with
  | .effectCompleted key outcome =>
    applyEffectCompleted s nowMs key outcome
  | .reconcilePendingEffect key observed =>
    handleReconcilePendingEffect s nowMs key observed
  | otherEv =>
    if nowMs < s.lastTimestampMs then
      .error (.nonMonotonicTimestamp s.lastTimestampMs nowMs)
    else
      let nextSeq := s.seqNo + 1
      match otherEv with
      | .enterChangeSet req =>
        handleEnterChangeSet s nowMs nextSeq req
      | .resumeInterruptedStep runId observedHead cleanliness =>
        handleResumeInterruptedStep s nowMs runId observedHead cleanliness
      | .authorResweep runId newHead authorActors =>
        handleAuthorResweep s nowMs nextSeq runId newHead authorActors
      | .reapOrphanRun req =>
        handleReapOrphanRun s nowMs req
      | .cleanStepCompleted runId step headSha =>
        handleCleanStepCompleted s nowMs nextSeq runId step headSha
      | .pass1AutoEditReported runId step kind headSha modifiedPaths editorActor? defectsIfFactual nonDefectFindings =>
        handlePass1AutoEditReported s nowMs nextSeq runId step kind headSha modifiedPaths editorActor? defectsIfFactual nonDefectFindings
      | .reviewStepReported runId report =>
        handleReviewStepReported s nowMs nextSeq runId report
      | .verifyStepReported runId report =>
        handleVerifyStepReported s nowMs nextSeq runId report
      | .submitClosureProposals runId proposals =>
        handleSubmitClosureProposals s nowMs nextSeq runId proposals
      | .ownerDecided runId? decision =>
        handleOwnerDecided s nowMs nextSeq runId? decision
      | .ejectChange runId cid _ =>
        handleEjectChange s nowMs nextSeq runId cid
      | .forgeCIReported runId ci =>
        handleForgeCIReported s nowMs nextSeq runId ci
      | .recordGateEscape esc =>
        handleRecordGateEscape s nowMs nextSeq esc
      | .effectCompleted _ _ | .reconcilePendingEffect _ _ =>
        .error (.internalInvariantViolation "unreachable effect/reconcile branch")

def validateLiveProposalAuthority
    (s : KernelState)
    (br : BranchRunState)
    (allAuthors : List ActorId)
    (prop : ClosureProposal) : Except DomainRejection Unit :=
  let defect? := br.defects.find? (fun d => d.defectId == prop.defectId)
  let persisted := eraseClosureProposal prop
  let authorsForCheck :=
    match defect? with
    | none => allAuthors
    | some d =>
      let occAuthors := activeAuthorsForOccurrence s.ledger br d.attributedChanges
      if proposalIsSourceWide persisted then
        (activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br br.defects d.source ++ occAuthors).eraseDups
      else
        occAuthors
  let checkRes :=
    if proposalIsElimination persisted then
      prop.certifier.validateForEliminationCertification s.ledger.repo authorsForCheck
    else
      prop.certifier.validateForChangeAuthors s.ledger.repo authorsForCheck
  match checkRes with
  | .ok () => .ok ()
  | .error e => .error (.authorityRejected e)

def validateLiveOwnerDecisionAuthority
    (s : KernelState)
    (runId? : Option RunId)
    (dec : OwnerDecision) : Except DomainRejection Unit :=
  match dec with
  | .reopenAcceptedRisk o src _ =>
    match o.validateForChangeAuthors s.ledger.repo (reopenScopedAuthors s src) with
    | .ok () => .ok ()
    | .error e => .error (.authorityRejected e)
  | otherDec =>
    match runId? with
    | none => .error (.invalidPhase "runId required for run-scoped OwnerDecision" "none")
    | some rid =>
      match requireBranchRun s rid with
      | .error err => .error err
      | .ok br =>
        let allAuthors := allActiveAuthorsForRun s.ledger br
        let checkRes : Except DomainRejection Unit :=
          match otherDec with
          | .certifyOwnerElimination o src _ _ _ =>
            match requireActiveAuthorsForSource s.ledger br src with
            | .error err => .error err
            | .ok _ =>
              let elimAuthors := activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br br.defects src
              match o.validateForEliminationCertification s.ledger.repo elimAuthors with
              | .ok () => .ok ()
              | .error e => .error (.authorityRejected e)
          | .approveScopedShippedException o did _ =>
            let authors :=
              match br.defects.find? (fun d => d.defectId == did) with
              | some d => activeAuthorsForOccurrence s.ledger br d.attributedChanges
              | none => allAuthors
            match o.validateForChangeAuthors s.ledger.repo authors with
            | .ok () => .ok ()
            | .error e => .error (.authorityRejected e)
          | .acceptSystemicRisk o src _ =>
            match requireActiveAuthorsForSource s.ledger br src with
            | .error err => .error err
            | .ok authors =>
              let sourceAuthors :=
                (activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br br.defects src ++ authors).eraseDups
              match o.validateForChangeAuthors s.ledger.repo sourceAuthors with
              | .ok () => .ok ()
              | .error e => .error (.authorityRejected e)
          | .approveCleanNoSurface o
          | .directRepair o _ _ _
          | .resumeAfterExternalFix o _ _ _ _ _
          | .retryParkedStep o
          | .retryCleanup o
          | .overrideBlockingCI o _
          | .approveProtectedPathModification o _
          | .abortRun o _ =>
            match o.validateForChangeAuthors s.ledger.repo allAuthors with
            | .ok () => .ok ()
            | .error e => .error (.authorityRejected e)
          | .reopenAcceptedRisk _ _ _ => .ok ()
        checkRes

def step (s : KernelState) (nowMs : Nat) (ev : InputEvent) :
    Except DomainRejection StepJournalDisposition :=
  let authCheck : Except DomainRejection Unit :=
    match ev with
    | .submitClosureProposals runId proposals =>
      match requireBranchRun s runId with
      | .error err => .error err
      | .ok br =>
        let allAuthors := allActiveAuthorsForRun s.ledger br
        allExcept (validateLiveProposalAuthority s br allAuthors) proposals.toList
    | .ownerDecided runId? dec =>
      validateLiveOwnerDecisionAuthority s runId? dec
    | _ => .ok ()
  match authCheck with
  | .error err => .error err
  | .ok () => stepPersisted s nowMs (eraseToPersistedEvent ev)

def takeSnapshot (s : KernelState) : Snapshot :=
  { schemaVersion := currentSchemaVersion
    repo := s.ledger.repo
    snapshotSeq := s.seqNo
    state := s }

def applyJournalEntry (s : KernelState) (entry : JournalEntry) :
    Except RehydrationError KernelState :=
  if entry.repo != s.ledger.repo then
    .error (.crossRepoEntry s.ledger.repo entry.repo)
  else if entry.seqNo != s.seqNo + 1 then
    .error (.nonMonotonicSequence (s.seqNo + 1) entry.seqNo)
  else
    match stepPersisted s entry.timestampMs entry.event with
    | .ok (.appended s' _) => .ok s'
    | .ok (.idempotentNoOp _) => .error (.invalidJournalNoOp entry.seqNo)
    | .error rej => .error (.transitionReplayFailed entry.seqNo rej)

def replayEntries (s : KernelState) : List JournalEntry → Except RehydrationError KernelState
  | [] => .ok s
  | entry :: rest =>
    match applyJournalEntry s entry with
    | .error err => .error err
    | .ok s' => replayEntries s' rest

def replaySnapshot (expectedOwnership : RepoOwnership) (snap : Snapshot) (tail : List JournalEntry) :
    Except RehydrationError KernelState :=
  match validatePersistedSnapshot expectedOwnership snap with
  | .error err => .error err
  | .ok validSnap => replayEntries validSnap.state tail

def replayFull (ownership : RepoOwnership) (entries : List JournalEntry) :
    Except RehydrationError KernelState :=
  replayEntries (init ownership) entries

end

end VandVCore
