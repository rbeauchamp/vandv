module

public import VandVCore.Step.SM1

namespace VandVCore

@[expose] public section

def mergeNonEmptyActors (a b : NonEmptyList ActorId) : NonEmptyList ActorId :=
  let combined := (a.toList ++ b.toList).eraseDups
  match NonEmptyList.ofList? combined with
  | some nel => nel
  | none => a

def recordChangeAuthorsInLedger
    (ledger : RepoLedger)
    (cid : ChangeId)
    (actors : NonEmptyList ActorId) : RepoLedger × NonEmptyList ActorId :=
  match ledger.changeAuthors.find? (fun p => p.1 == cid) with
  | none =>
    ({ ledger with changeAuthors := ledger.changeAuthors ++ [(cid, actors)] }, actors)
  | some (_, existing) =>
    let merged := mergeNonEmptyActors existing actors
    let updated := ledger.changeAuthors.map fun p => if p.1 == cid then (cid, merged) else p
    ({ ledger with changeAuthors := updated }, merged)

def recordFixerOnChanges
    (ledger : RepoLedger)
    (fixer : ActorId) : List ChangeRecord → RepoLedger × List ChangeRecord
  | [] => (ledger, [])
  | c :: rest =>
    let mergedLocal := mergeNonEmptyActors c.authorsAndFixers (NonEmptyList.singleton fixer)
    let (led1, mergedGlobal) := recordChangeAuthorsInLedger ledger c.changeId mergedLocal
    let (ledFinal, restUpdated) := recordFixerOnChanges led1 fixer rest
    (ledFinal, { c with authorsAndFixers := mergedGlobal } :: restUpdated)

def recordFixerOnRun
    (ledger : RepoLedger)
    (br : BranchRunState)
    (fixer : ActorId) : RepoLedger × BranchRunState :=
  let (led', updatedChanges) := recordFixerOnChanges ledger fixer br.changes
  (led', { br with changes := updatedChanges })

def isActorRecordedOnAllChanges (br : BranchRunState) (actor : ActorId) : Bool :=
  br.changes.all fun c => c.authorsAndFixers.contains actor

def activeAuthorsForOccurrence
    (ledger : RepoLedger)
    (br : BranchRunState)
    (occ : OccurrenceKey) : List ActorId :=
  lookupLedgerAuthors ledger occ (br.changes ++ br.ejectedChanges)

def allActiveAuthorsForRun (ledger : RepoLedger) (br : BranchRunState) : List ActorId :=
  let fromChanges := (br.changes ++ br.ejectedChanges).flatMap fun c =>
    lookupLedgerAuthors ledger (OccurrenceKey.normalize (NonEmptyList.singleton c.changeId)) [c]
  let fromDefects := br.defects.flatMap fun d => activeAuthorsForOccurrence ledger br d.attributedChanges
  (fromChanges ++ fromDefects).eraseDups

def requireActiveAuthorsForSource (ledger : RepoLedger) (br : BranchRunState) (src : DefectSource) :
    Except DomainRejection (List ActorId) :=
  let matchingDefs := br.defects.filter (fun d => d.source == src)
  if matchingDefs.isEmpty then
    .error (.invalidSM1Transition s!"no active defect references {src.render}")
  else
    .ok ((matchingDefs.flatMap fun d =>
      activeAuthorsForOccurrence ledger br d.attributedChanges).eraseDups)

def activeAuthorsForSourceAcrossRuns
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (curBr : BranchRunState)
    (curDefects : List ChangeDefect)
    (src : DefectSource) : List ActorId :=
  let curAuthors :=
    (curDefects.filter fun d => d.source == src).flatMap fun d =>
      activeAuthorsForOccurrence ledger curBr d.attributedChanges
  let otherRunAuthors :=
    (allBranchRuns.filter fun b => !b.phase.isTerminal && b.runId != curBr.runId).flatMap fun b =>
      (b.defects.filter fun d => d.source == src).flatMap fun d =>
        activeAuthorsForOccurrence ledger b d.attributedChanges
  let ejectedAuthors :=
    (ledger.ejectedDefects.filter fun d => d.source == src).flatMap fun d =>
      lookupLedgerAuthors ledger d.attributedChanges []
  let seenOccAuthors :=
    (ledger.sm1.filter fun r => r.source == src).flatMap fun r =>
      r.seenOccurrences.toList.flatMap fun occ =>
        lookupLedgerAuthors ledger occ []
  (curAuthors ++ otherRunAuthors ++ ejectedAuthors ++ seenOccAuthors).eraseDups

def reopenScopedAuthors (s : KernelState) (src : DefectSource) : List ActorId :=
  let fromBranches :=
    s.branchRuns.flatMap fun br =>
      (br.defects.filter (fun d => d.source == src)).flatMap fun d =>
        activeAuthorsForOccurrence s.ledger br d.attributedChanges
  let fromEjected :=
    (s.ledger.ejectedDefects.filter (fun d => d.source == src)).flatMap fun d =>
      lookupLedgerAuthors s.ledger d.attributedChanges []
  let fromSeen :=
    (s.ledger.sm1.filter fun r => r.source == src).flatMap fun r =>
      r.seenOccurrences.toList.flatMap fun occ =>
        lookupLedgerAuthors s.ledger occ []
  (fromBranches ++ fromEjected ++ fromSeen).eraseDups

def validatePersistedAuthorityRecord
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (requireOwner : Bool)
    (authorsAndFixers : List ActorId)
    (forElimination : Bool := false) : Except DomainRejection Unit :=
  if rec.repo != ownership.repo then
    .error (.authorityRejected (.crossRepoAuthority ownership.repo.value rec.repo.value))
  else
    match rec.principal, rec.origin, rec.wasOwnerAuthority with
    | .humanOwner, .explicitInteractive, true =>
      if !ownership.hasOwner rec.actor then
        .error (.authorityRejected (.unauthorizedPrincipal rec.actor.value))
      else if forElimination && authorsAndFixers.contains rec.actor then
        .error (.authorityRejected (.authorFixerConflict rec.actor.value))
      else
        .ok ()
    | .authorizedOwnerCoordinator, .explicitInteractive, true =>
      if !ownership.hasOwner rec.actor then
        .error (.authorityRejected (.unauthorizedPrincipal rec.actor.value))
      else if ownership.humanOnlyGovernance then
        .error (.authorityRejected .humanOnlyGovernanceRequired)
      else if authorsAndFixers.contains rec.actor then
        .error (.authorityRejected (.authorFixerConflict rec.actor.value))
      else
        .ok ()
    | .independentChecker, _, false =>
      if requireOwner then
        .error (.ownerAuthorityRequired "explicit non-automated authorized Owner required")
      else if authorsAndFixers.contains rec.actor then
        .error (.authorityRejected (.authorFixerConflict rec.actor.value))
      else
        .ok ()
    | _, _, _ =>
      if requireOwner then
        .error (.ownerAuthorityRequired "explicit non-automated authorized Owner required")
      else
        .error (.authorityRejected (.unauthorizedPrincipal rec.principal.wireName))

def defectsAuthorsForSourceInRuns
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (src : DefectSource)
    (pred : ChangeDefect → Bool) : List ActorId :=
  let fromEjected :=
    (ledger.ejectedDefects.filter fun d => d.source == src && pred d).flatMap fun d =>
      lookupLedgerAuthors ledger d.attributedChanges []
  let fromBranches :=
    allBranchRuns.flatMap fun br =>
      (br.defects.filter fun d => d.source == src && pred d).flatMap fun d =>
        lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)
  (fromEjected ++ fromBranches).eraseDups

def sourceWideAuthorsInRuns
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (src : DefectSource)
    (sm : SM1Record) : List ActorId :=
  let fromActive :=
    (allBranchRuns.filter fun br => !br.phase.isTerminal).flatMap fun br =>
      (br.defects.filter fun d => d.source == src).flatMap fun d =>
        lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)
  let fromEjected :=
    (ledger.ejectedDefects.filter fun d => d.source == src).flatMap fun d =>
      lookupLedgerAuthors ledger d.attributedChanges []
  let fromSeen :=
    sm.seenOccurrences.toList.flatMap fun occ =>
      lookupLedgerAuthors ledger occ []
  (fromActive ++ fromEjected ++ fromSeen).eraseDups

def validateOwnerAcceptedRiskCrossBranch
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (src : DefectSource)
    (newAuthors : List ActorId)
    (ownerRec : PersistedAuthorityRecord)
    (sm : SM1Record) : Except DomainRejection Unit :=
  let sourceAuthors := sourceWideAuthorsInRuns allBranchRuns ledger src sm
  let priorRiskOrWmAuthors :=
    (sourceAuthors ++
      defectsAuthorsForSourceInRuns allBranchRuns ledger src fun x =>
        match x.systemicClosure with
        | some (.ownerAcceptedRisk _ acc _) => acc.actor == ownerRec.actor
        | some (.eliminatedUpstream _ _ cert _) => cert.actor == ownerRec.actor
        | _ => false).eraseDups
  match validatePersistedAuthorityRecord ledger.ownership ownerRec true priorRiskOrWmAuthors false with
  | .error err => .error err
  | .ok () =>
    let priorAccCheck : Except DomainRejection Unit :=
      match sm.state with
      | .ownerAcceptedRisk priorAcc _ =>
        if priorAcc.actor == ownerRec.actor then
          validatePersistedAuthorityRecord ledger.ownership priorAcc true (sourceAuthors ++ newAuthors).eraseDups false
        else
          .ok ()
      | _ => .ok ()
    match priorAccCheck with
    | .error err => .error err
    | .ok () =>
      match sm.watermark with
      | some wm =>
        if wm.acknowledgedBy.actor == ownerRec.actor then
          validatePersistedAuthorityRecord ledger.ownership wm.acknowledgedBy true (sourceAuthors ++ newAuthors).eraseDups false
        else
          .ok ()
      | none => .ok ()

def validateChurnWatermarkCrossBranch
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (chronicSources : List DefectSource)
    (ownerRec : PersistedAuthorityRecord) : Except DomainRejection Unit :=
  let wmAuthors :=
    (ledger.sm1.filter fun r => r.isChronicChurnActive && chronicSources.contains r.source).flatMap fun r =>
      sourceWideAuthorsInRuns allBranchRuns ledger r.source r ++
      defectsAuthorsForSourceInRuns allBranchRuns ledger r.source fun d =>
        match d.systemicClosure with
        | some (.ownerAcceptedRisk _ acc _) => acc.actor == ownerRec.actor
        | some (.eliminatedUpstream _ _ cert _) => cert.actor == ownerRec.actor
        | _ => false
  validatePersistedAuthorityRecord ledger.ownership ownerRec true wmAuthors.eraseDups false

def authorityConflictsWithAuthor
    (rec : PersistedAuthorityRecord) (forElimination : Bool) (actor : ActorId) : Bool :=
  rec.actor == actor &&
  match rec.principal with
  | .humanOwner => forElimination
  | .authorizedOwnerCoordinator | .independentChecker | .authorOrFixer => true

def checkCertifierAgainstActors
    (candidateActors : List ActorId)
    (rec : PersistedAuthorityRecord)
    (forElim : Bool) : Except DomainRejection Unit :=
  allExcept
    (fun a =>
      if authorityConflictsWithAuthor rec forElim a then
        .error (.authorityRejected (.authorFixerConflict a.value))
      else
        .ok ())
    candidateActors

def proposalIsElimination (p : PersistedClosureProposal) : Bool :=
  match p.systemicAction with
  | .proposeEliminatedUpstream _ _ => true
  | _ => false

def proposalIsSourceWide (p : PersistedClosureProposal) : Bool :=
  proposalIsElimination p ||
  p.churnAck.isSome ||
  match p.systemicAction with
  | .requestOwnerAcceptedRisk _ | .proposeDeferredWithinBounds _ => true
  | _ => false

def checkDefectCertifiersCompatibility
    (occHits : OccurrenceKey → Bool)
    (candidateActors : List ActorId)
    (d : ChangeDefect) : Except DomainRejection Unit :=
  let instRes : Except DomainRejection Unit :=
    match d.instanceClosure with
    | some (.scopedShippedException _ approvedBy _ attrChanges) =>
      if occHits d.attributedChanges || occHits attrChanges then
        checkCertifierAgainstActors candidateActors approvedBy false
      else
        .ok ()
    | _ => .ok ()
  match instRes with
  | .error err => .error err
  | .ok () =>
    if !occHits d.attributedChanges then
      .ok ()
    else
      match d.systemicClosure with
      | some (.eliminatedUpstream _ _ certifiedBy _) =>
        checkCertifierAgainstActors candidateActors certifiedBy true
      | some (.deferredWithinBounds _ _ certifiedBy) =>
        checkCertifierAgainstActors candidateActors certifiedBy false
      | some (.ownerAcceptedRisk _ acceptedBy _) =>
        checkCertifierAgainstActors candidateActors acceptedBy false
      | none => .ok ()

def checkProposalListCertifiersCompatibility
    (occHits : OccurrenceKey → Bool)
    (activeAndEjectedDefs : List ChangeDefect)
    (srcSeenOccHits : DefectSource → Bool)
    (candidateActors : List ActorId)
    (br : BranchRunState)
    (proposals : List PersistedClosureProposal) : Except DomainRejection Unit :=
  allExcept
    (fun p =>
      match br.defects.find? (fun d => d.defectId == p.defectId) with
      | none => .ok ()
      | some d =>
        let forElim := proposalIsElimination p
        let sourceWide := proposalIsSourceWide p
        if occHits d.attributedChanges ||
           (sourceWide && (activeAndEjectedDefs.any (fun d2 => d2.source == d.source && occHits d2.attributedChanges) || srcSeenOccHits d.source)) then
          checkCertifierAgainstActors candidateActors p.certifierRecord forElim
        else
          .ok ())
    proposals

def checkBranchRunCertifiersCompatibility
    (occHits : OccurrenceKey → Bool)
    (activeAndEjectedDefs : List ChangeDefect)
    (srcSeenOccHits : DefectSource → Bool)
    (candidateActors : List ActorId)
    (br : BranchRunState) : Except DomainRejection Unit :=
  match checkProposalListCertifiersCompatibility occHits activeAndEjectedDefs srcSeenOccHits candidateActors br br.stagedClosures with
  | .error err => .error err
  | .ok () =>
    match br.phase with
    | .awaitingEffect _ (.afterVerifyUpstreamCommit src _ _ certRec _ _ _) =>
      if br.defects.any (fun d => d.source == src && occHits d.attributedChanges) ||
         activeAndEjectedDefs.any (fun d => d.source == src && occHits d.attributedChanges) ||
         srcSeenOccHits src then
        checkCertifierAgainstActors candidateActors certRec true
      else
        .ok ()
    | _ => .ok ()

def checkSM1CertifiersCompatibility
    (occHits : OccurrenceKey → Bool)
    (allDefects activeAndEjectedDefs : List ChangeDefect)
    (candidateActors : List ActorId)
    (r : SM1Record) : Except DomainRejection Unit :=
  let sourceHit : Bool :=
    r.seenOccurrences.toList.any occHits ||
    activeAndEjectedDefs.any (fun d => d.source == r.source && occHits d.attributedChanges)
  let stateRes : Except DomainRejection Unit :=
    match r.state with
    | .deferredActive _ certifiedBy originOcc =>
      if sourceHit || occHits originOcc then checkCertifierAgainstActors candidateActors certifiedBy false else .ok ()
    | .eliminatedUpstream _ certifiedBy _ =>
      if sourceHit then checkCertifierAgainstActors candidateActors certifiedBy true else .ok ()
    | .ownerAcceptedRisk acceptedBy _ =>
      if sourceHit || allDefects.any (fun d =>
          d.source == r.source && occHits d.attributedChanges &&
          match d.systemicClosure with
          | some (.ownerAcceptedRisk _ acc _) => acc.actor == acceptedBy.actor
          | _ => false) then
        checkCertifierAgainstActors candidateActors acceptedBy false
      else
        .ok ()
    | .reopenedByOwner priorAcceptedBy reopenedBy _ =>
      let priorRes : Except DomainRejection Unit :=
        if sourceHit || allDefects.any (fun d =>
            d.source == r.source && occHits d.attributedChanges &&
            match d.systemicClosure with
            | some (.ownerAcceptedRisk _ acc _) => acc.actor == priorAcceptedBy.actor
            | _ => false) then
          checkCertifierAgainstActors candidateActors priorAcceptedBy false
        else
          .ok ()
      match priorRes with
      | .error err => .error err
      | .ok () =>
        if sourceHit || allDefects.any (fun d =>
            d.source == r.source && occHits d.attributedChanges &&
            match d.systemicClosure with
            | some (.ownerAcceptedRisk _ acc _) =>
              acc.actor == priorAcceptedBy.actor || acc.actor == reopenedBy.actor
            | _ => false) then
          checkCertifierAgainstActors candidateActors reopenedBy false
        else
          .ok ()
    | .defectDetected | .eliminationFalsified _ _ | .deferredExpired _ _ => .ok ()
  match stateRes with
  | .error err => .error err
  | .ok () =>
    match r.watermark with
    | none => .ok ()
    | some wm =>
      if sourceHit || allDefects.any (fun d =>
          d.source == r.source && occHits d.attributedChanges &&
          match d.systemicClosure with
          | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
          | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
          | _ => false) then
        checkCertifierAgainstActors candidateActors wm.acknowledgedBy false
      else
        .ok ()

def validateActorsCompatibleWithExistingCertifiers
    (s : KernelState)
    (targetChangeIds : List ChangeId)
    (candidateActors : List ActorId)
    (extraProposalsForBr? : Option (BranchRunState × List PersistedClosureProposal) := none) :
    Except DomainRejection Unit :=
  let occHits (occ : OccurrenceKey) : Bool :=
    occ.changes.toList.any (fun cid => targetChangeIds.contains cid)
  let allDefects := s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)
  let activeAndEjectedDefs :=
    s.ledger.ejectedDefects ++ (s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap (·.defects)
  let srcSeenOccHits (src : DefectSource) : Bool :=
    s.ledger.sm1.any fun r => r.source == src && r.seenOccurrences.toList.any occHits
  match allExcept (checkDefectCertifiersCompatibility occHits candidateActors) allDefects with
  | .error err => .error err
  | .ok () =>
    match allExcept (checkBranchRunCertifiersCompatibility occHits activeAndEjectedDefs srcSeenOccHits candidateActors) s.branchRuns with
    | .error err => .error err
    | .ok () =>
      let extraRes : Except DomainRejection Unit :=
        match extraProposalsForBr? with
        | none => .ok ()
        | some (brEx, extras) =>
          checkProposalListCertifiersCompatibility occHits activeAndEjectedDefs srcSeenOccHits candidateActors brEx extras
      match extraRes with
      | .error err => .error err
      | .ok () =>
        allExcept (checkSM1CertifiersCompatibility occHits allDefects activeAndEjectedDefs candidateActors) s.ledger.sm1

end

end VandVCore
