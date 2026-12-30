module

public import VandVShell.Driver.Effects

open VandVCore

public section

namespace VandVShell.Driver

private def withRepoCommitDriver {α : Type}
    (runLease : Locks.RunLease)
    (action : IO (Except DriverError α)) : IO (Except DriverError α) := do
  let resRef ← IO.mkRef (Except.error (.ioError "withRepoCommitDriver" "uninitialized") : Except DriverError α)
  match ← Locks.withRepoCommitLease runLease (fun _ => do
    resRef.set (← action)
    return .ok ()) with
  | .error e => return .error (.lockError e)
  | .ok () => resRef.get

private def withBranchDriver {α : Type}
    (vandvHome : String)
    (repo : RepoId)
    (branchName : String)
    (mode : Locks.BranchAcquireMode)
    (action : Locks.BranchLease → IO (Except DriverError α)) : IO (Except DriverError α) := do
  let resRef ← IO.mkRef (Except.error (.ioError "withBranchDriver" "uninitialized") : Except DriverError α)
  match ← Locks.withBranchLease vandvHome repo branchName mode (fun bLease => do
    resRef.set (← action bLease)
    return .ok ()) with
  | .error e => return .error (.lockError e)
  | .ok () => resRef.get

private def withRunDriver {α : Type}
    (branchLease : Locks.BranchLease)
    (runId : RunId)
    (action : Locks.RunLease → IO (Except DriverError α)) : IO (Except DriverError α) := do
  let resRef ← IO.mkRef (Except.error (.ioError "withRunDriver" "uninitialized") : Except DriverError α)
  match ← Locks.withRunLease branchLease runId (fun runLease => do
    resRef.set (← action runLease)
    return .ok ()) with
  | .error e => return .error (.lockError e)
  | .ok () => resRef.get

private def withBranchAndRunDriver {α : Type}
    (vandvHome : String)
    (repo : RepoId)
    (branchName : String)
    (runId : RunId)
    (mode : Locks.BranchAcquireMode)
    (action : Locks.RunLease → IO (Except DriverError α)) : IO (Except DriverError α) := do
  let resRef ← IO.mkRef (Except.error (.ioError "withBranchAndRunDriver" "uninitialized") : Except DriverError α)
  match ← Locks.withBranchAndRunLease vandvHome repo branchName runId mode (fun runLease => do
    resRef.set (← action runLease)
    return .ok ()) with
  | .error e => return .error (.lockError e)
  | .ok () => resRef.get

def applyEventAtomic
    (cfg : DriverConfig)
    (store : Store.StoreHandle)
    (runLease : Locks.RunLease)
    (expectedOwnership : RepoOwnership)
    (ev : InputEvent)
    (forceSnapshot : Bool := false) :
    IO (Except DriverError (KernelState × List EffectCommand)) :=
  withRepoCommitDriver runLease do
    let state ← match ← Store.rehydrateRepoState store expectedOwnership with
      | .ok s => pure s
      | .error e => return .error (.storeError e)
    let wallMs ← cfg.nowMs
    let nowMs := max wallMs state.lastTimestampMs
    match VandVCore.step state nowMs ev with
    | .error rej => return .error (.domainRejection rej)
    | .ok disp =>
      match ← Store.commitStepDisposition store nowMs ev disp (some state) forceSnapshot with
      | .error e => return .error (.storeError e)
      | .ok res => return .ok res

private def buildDriverResult
    (rt : DriverRuntime)
    (state : KernelState)
    (runId : RunId) : IO DriverResult := do
  let status := projectRunStatus state runId
  let receipt := projectAuditReceipt state runId
  let wtDir? := (findBranchRunByRunId? state runId).bind fun br =>
    (activeWorktreeId? br).map (worktreeDirForId rt.paths)
  let cmdsExec ← rt.commandsExecutedRef.get
  return
    { runId := runId
      finalSeqNo := state.seqNo
      status := status
      receipt := receipt
      worktreeDir := wtDir?
      commandsExecuted := cmdsExec }

private def driveLoop
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (store : Store.StoreHandle)
    (runLease : Locks.RunLease)
    (expectedOwnership : RepoOwnership)
    (runId : RunId)
    (state : KernelState)
    (cmds : List EffectCommand) : Nat → IO (Except DriverError DriverResult)
  | 0 => pure (.error (.stepLimitExceeded cfg.maxDriverSteps))
  | fuel + 1 => do
    if cmds.isEmpty then
      return .ok (← buildDriverResult rt state runId)
    match ← executeCommandBatchLoop cfg rt state runId [] false cmds with
    | .error e => return .error e
    | .ok nextEv =>
      match ← applyEventAtomic cfg store runLease expectedOwnership nextEv with
      | .error e => return .error e
      | .ok (s', nextCmds) =>
        driveLoop cfg rt store runLease expectedOwnership runId s' nextCmds fuel

def seedVerifyEvidenceFromStore
    (store : Store.StoreHandle)
    (rt : DriverRuntime)
    (repo : RepoId)
    (runId : RunId) : IO (Except DriverError Unit) := do
  if (← rt.lastVerifyEvidenceRef.get).isSome then
    return .ok ()
  match ← Store.loadAllJournalEntries store repo with
  | .error e => return .error (.storeError e)
  | .ok entries =>
    let latest? :=
      entries.foldl
        (fun acc e =>
          match e.event with
          | .verifyStepReported rid rep =>
            if rid == runId then
              some { headSha := rep.headSha, report := rep, cmdRecords := [] }
            else
              acc
          | _ => acc)
        none
    rt.lastVerifyEvidenceRef.set latest?
    return .ok ()

def driveToQuiescence
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (store : Store.StoreHandle)
    (runLease : Locks.RunLease)
    (expectedOwnership : RepoOwnership)
    (runId : RunId)
    (state : KernelState)
    (cmds : List EffectCommand)
    (fuel : Nat := cfg.maxDriverSteps) : IO (Except DriverError DriverResult) := do
  if cmds.isEmpty then
    return .ok (← buildDriverResult rt state runId)
  match ← seedVerifyEvidenceFromStore store rt expectedOwnership.repo runId with
  | .error e => return .error e
  | .ok () =>
    driveLoop cfg rt store runLease expectedOwnership runId state cmds fuel

def runGate
    (cfg : DriverConfig)
    (rawReq : RawGateEntryRequest) : IO (Except DriverError DriverResult) := do
  let req ← match decodeGateEntryRequest rawReq with
    | .ok r => pure r
    | .error e => return .error (.decodeError e)
  let cfg ←
    match cfg.prTitleOverride with
    | none => pure cfg
    | some rawTitle =>
      let validated ← match decodeExplicitPRTitle "pr_title_override" rawTitle with
        | .ok t => pure t
        | .error e => return .error (.decodeError e)
      match GitHub.checkPRTitleOutboundHygiene validated (some req.runId.value) with
      | .ok cleanTitle => pure { cfg with prTitleOverride := some cleanTitle }
      | .error hostErr => return .error (.hostError hostErr)
  let paths ← match resolveDriverPaths cfg.vandvHome req.repo with
    | .ok p => pure p
    | .error e => return .error e
  let rt ← mkDriverRuntime paths
  withBranchDriver cfg.vandvHome req.repo req.branch.branch .failFastRun fun bLease => do
    let store ← match ← Store.openReadWrite cfg.vandvHome cfg.dbRelName cfg.storeConfig with
      | .ok s => pure s
      | .error e => return .error (.storeError e)
    try
      let initState ← match ← Store.rehydrateRepoState store req.ownership with
        | .ok s => pure s
        | .error e => return .error (.storeError e)
      match projectAuthorResweepCandidate initState req.branch.branch req.submittedHead with
      | some cand =>
        withRunDriver bLease cand.runId fun runLease => do
          let allAuthors := (req.changes.toList.flatMap fun c => c.authorsAndFixers.toList).eraseDups
          let authorActors := (NonEmptyList.ofList? allAuthors).getD req.changes.head.authorsAndFixers
          match ← applyEventAtomic cfg store runLease req.ownership
              (.authorResweep cand.runId req.submittedHead authorActors) with
          | .error e => return .error e
          | .ok (s1, cmds1) =>
            driveToQuiescence cfg rt store runLease req.ownership cand.runId s1 cmds1 cfg.maxDriverSteps
      | none =>
        withRunDriver bLease req.runId fun runLease => do
          match ← applyEventAtomic cfg store runLease req.ownership (.enterChangeSet req) with
          | .error e => return .error e
          | .ok (s1, cmds1) =>
            driveToQuiescence cfg rt store runLease req.ownership req.runId s1 cmds1 cfg.maxDriverSteps
    finally
      let _ ← store.close

private def verifyBranchLeaseBinding
    (state : KernelState)
    (branch : BranchRef)
    (runId : RunId) : Except DriverError (Option BranchRunState) :=
  match findBranchRunByRunId? state runId with
  | none => .ok none
  | some br =>
    if br.branch.branch != branch.branch then
      .error (.domainRejection (.branchMismatch br.branch.branch branch.branch))
    else
      .ok (some br)

def recoverAndDrive
    (cfg : DriverConfig)
    (expectedOwnership : RepoOwnership)
    (branch : BranchRef)
    (runId : RunId) : IO (Except DriverError DriverResult) := do
  let paths ← match resolveDriverPaths cfg.vandvHome expectedOwnership.repo with
    | .ok p => pure p
    | .error e => return .error e
  let rt ← mkDriverRuntime paths
  withBranchAndRunDriver cfg.vandvHome expectedOwnership.repo branch.branch runId .blockingRespond fun runLease => do
    let store ← match ← Store.openReadWrite cfg.vandvHome cfg.dbRelName cfg.storeConfig with
      | .ok s => pure s
      | .error e => return .error (.storeError e)
    try
      let state ← match ← withRepoCommitDriver runLease (do
        match ← Store.rehydrateRepoState store expectedOwnership with
        | .ok s => return .ok s
        | .error e => return .error (.storeError e)) with
        | .ok s => pure s
        | .error e => return .error e
      let br ← match verifyBranchLeaseBinding state branch runId with
        | .error e => return .error e
        | .ok none => return .error (.missingRunState runId)
        | .ok (some b) => pure b
      match projectPendingRecovery state runId with
      | .noneRequired =>
        return .ok (← buildDriverResult rt state runId)
      | .probePendingEffect pending =>
        match ← probePendingEffectForRecovery cfg rt state pending with
        | .error e => return .error e
        | .ok observed =>
          match ← applyEventAtomic cfg store runLease expectedOwnership (.reconcilePendingEffect pending.idempotencyKey observed) with
          | .error e => return .error e
          | .ok (s', nextCmds) =>
            driveToQuiescence cfg rt store runLease expectedOwnership runId s' nextCmds cfg.maxDriverSteps
      | .probeWorktreeAndResume =>
        let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
          | .ok v => pure v
          | .error e => return .error e
        let obsHead ← match ← Git.revParseCommit cfg.gitConfig wtDir "HEAD" with
          | .ok h => pure h
          | .error e => return .error (.gitError e)
        let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig wtDir with
          | .ok c => pure c
          | .error e => return .error (.gitError e)
        match ← applyEventAtomic cfg store runLease expectedOwnership (.resumeInterruptedStep runId obsHead cl) with
        | .error e => return .error e
        | .ok (s', nextCmds) =>
          driveToQuiescence cfg rt store runLease expectedOwnership runId s' nextCmds cfg.maxDriverSteps
    finally
      let _ ← store.close

private def collectAuthorsForOwnerPayload
    (state : KernelState)
    (br : BranchRunState)
    (payload : OwnerCommandPayload) : List ActorId :=
  match payload with
  | .approveScopedShippedException did _ =>
    match br.defects.find? (fun d => d.defectId == did) with
    | some d => activeAuthorsForOccurrence state.ledger br d.attributedChanges
    | none => allActiveAuthorsForRun state.ledger br
  | .acceptSystemicRisk src _ =>
    let activeForSrc :=
      (br.defects.filter (fun d => d.source == src)).flatMap fun d =>
        activeAuthorsForOccurrence state.ledger br d.attributedChanges
    (activeAuthorsForSourceAcrossRuns state.branchRuns state.ledger br br.defects src ++ activeForSrc).eraseDups
  | .certifyOwnerElimination src _ _ _ =>
    activeAuthorsForSourceAcrossRuns state.branchRuns state.ledger br br.defects src
  | .reopenAcceptedRisk src _ =>
    reopenScopedAuthors state src
  | .directRepair _ fx _ =>
    (allActiveAuthorsForRun state.ledger br ++ [fx]).eraseDups
  | .resumeAfterExternalFix fx _ =>
    (allActiveAuthorsForRun state.ledger br ++ [fx]).eraseDups
  | _ => allActiveAuthorsForRun state.ledger br

private def buildOwnerDecisionFromPayload
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (br : BranchRunState)
    (proof : OwnerAuthorityProof)
    (payload : OwnerCommandPayload) : IO (Except DriverError OwnerDecision) := do
  match payload with
  | .approveCleanNoSurface => return .ok (.approveCleanNoSurface proof)
  | .approveScopedShippedException did rat => return .ok (.approveScopedShippedException proof did rat)
  | .acceptSystemicRisk src rat => return .ok (.acceptSystemicRisk proof src rat)
  | .reopenAcceptedRisk src rat => return .ok (.reopenAcceptedRisk proof src rat)
  | .certifyOwnerElimination src forms sha ack =>
    return .ok (.certifyOwnerElimination proof src forms sha ack)
  | .directRepair step fx ack => return .ok (.directRepair proof step fx ack)
  | .resumeAfterExternalFix fx ack =>
    let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
      | .ok v => pure v
      | .error e => return .error e
    let newHead ← match ← Git.revParseCommit cfg.gitConfig wtDir "HEAD" with
      | .ok h => pure h
      | .error e => return .error (.gitError e)
    let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig wtDir with
      | .ok c => pure c
      | .error e => return .error (.gitError e)
    let mods ← match ← diffNamesBetween cfg.gitConfig wtDir (currentHeadOfRun br) newHead with
      | .ok ms => pure ms
      | .error e => return .error e
    return .ok (.resumeAfterExternalFix proof newHead cl fx mods ack)
  | .retryParkedStep => return .ok (.retryParkedStep proof)
  | .retryCleanup => return .ok (.retryCleanup proof)
  | .overrideBlockingCI rat => return .ok (.overrideBlockingCI proof rat)
  | .approveProtectedPathModification rat => return .ok (.approveProtectedPathModification proof rat)
  | .abortRun reason => return .ok (.abortRun proof reason)

def respondOwner
    (cfg : DriverConfig)
    (expectedOwnership : RepoOwnership)
    (branch : BranchRef)
    (runId : RunId)
    (req : OwnerCommandRequest) : IO (Except DriverError DriverResult) := do
  let paths ← match resolveDriverPaths cfg.vandvHome expectedOwnership.repo with
    | .ok p => pure p
    | .error e => return .error e
  let rt ← mkDriverRuntime paths
  withBranchAndRunDriver cfg.vandvHome expectedOwnership.repo branch.branch runId .blockingRespond fun runLease => do
    let store ← match ← Store.openReadWrite cfg.vandvHome cfg.dbRelName cfg.storeConfig with
      | .ok s => pure s
      | .error e => return .error (.storeError e)
    try
      let state ← match ← withRepoCommitDriver runLease (do
        match ← Store.rehydrateRepoState store expectedOwnership with
        | .ok s => return .ok s
        | .error e => return .error (.storeError e)) with
        | .ok s => pure s
        | .error e => return .error e
      let boundBr? ← match verifyBranchLeaseBinding state branch runId with
        | .error e => return .error e
        | .ok b? => pure b?
      let authEv ←
        match cfg.authProbe with
        | some probe => probe
        | none => Auth.probeOwnerAuth cfg.authConfig.maxAncestryDepth
      match req.payload with
      | .reopenAcceptedRisk src rat =>
        let authors := reopenScopedAuthors state src
        let ownerProof ← match Auth.evaluateOwnerAuth cfg.authConfig authEv expectedOwnership req.actor req.principal authors with
          | .ok p => pure p
          | .error e => return .error (.authError e)
        match ← applyEventAtomic cfg store runLease expectedOwnership (.ownerDecided none (.reopenAcceptedRisk ownerProof src rat)) with
        | .error e => return .error e
        | .ok (s', nextCmds) =>
          driveToQuiescence cfg rt store runLease expectedOwnership runId s' nextCmds cfg.maxDriverSteps
      | _ =>
        let br ← match boundBr? with
          | some b => pure b
          | none => return .error (.missingRunState runId)
        let authors := collectAuthorsForOwnerPayload state br req.payload
        let ownerProof ← match Auth.evaluateOwnerAuth cfg.authConfig authEv expectedOwnership req.actor req.principal authors with
          | .ok p => pure p
          | .error e => return .error (.authError e)
        let decision ← match ← buildOwnerDecisionFromPayload cfg rt br ownerProof req.payload with
          | .ok d => pure d
          | .error e => return .error e
        match ← applyEventAtomic cfg store runLease expectedOwnership (.ownerDecided (some runId) decision) with
        | .error e => return .error e
        | .ok (s', nextCmds) =>
          driveToQuiescence cfg rt store runLease expectedOwnership runId s' nextCmds cfg.maxDriverSteps
    finally
      let _ ← store.close

def abortOwner
    (cfg : DriverConfig)
    (expectedOwnership : RepoOwnership)
    (branch : BranchRef)
    (runId : RunId)
    (actor : ActorId)
    (principal : Principal)
    (reason : String) : IO (Except DriverError DriverResult) :=
  respondOwner cfg expectedOwnership branch runId
    { actor := actor, principal := principal, payload := .abortRun reason }

end VandVShell.Driver
