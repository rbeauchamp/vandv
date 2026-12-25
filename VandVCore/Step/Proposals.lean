module

public import VandVCore.Step.Authority

namespace VandVCore

@[expose] public section

def removeCheckStep (steps : List CheckStep) (step : CheckStep) : List CheckStep :=
  steps.filter (fun st => st != step)

def nextSweepStep? (pendingRecheck : List CheckStep) : Option CheckStep :=
  (normalizeCheckSteps pendingRecheck).head?

def defectMatchesFinding (d : ChangeDefect) (f : ConfirmedDefectFinding) : Bool :=
  d.source == f.source &&
  d.attributedChanges == f.attributedChanges &&
  d.contentKey == f.contentKey &&
  d.repairIntroduced == f.repairIntroduced

def isDefectIdUsed (s : KernelState) (curDefects : List ChangeDefect) (did : DefectId) : Bool :=
  curDefects.any (fun d => d.defectId == did) ||
  s.ledger.ejectedDefects.any (fun d => d.defectId == did) ||
  s.branchRuns.any (fun br => br.defects.any (fun d => d.defectId == did))

def allocateFreshDefectIdFromBase
    (s : KernelState)
    (curDefects : List ChangeDefect)
    (baseStr : String)
    (startCounter : Nat) : Except DomainRejection DefectId :=
  let usedCount :=
    curDefects.length +
    s.ledger.ejectedDefects.length +
    s.branchRuns.foldl (fun acc br => acc + br.defects.length) 0
  let rec go : Nat → Nat → Except DomainRejection DefectId
    | 0, _ => .error (.internalInvariantViolation "exhausted fresh DefectId search")
    | fuel + 1, n =>
      let withSuffix := s!"{baseStr}-{n}"
      let candStr :=
        if withSuffix.utf8ByteSize <= maxIdentifierBytes then withSuffix
        else s!"def-dup-{n}"
      match DefectId.parse candStr with
      | .ok candId =>
        if !isDefectIdUsed s curDefects candId then
          .ok candId
        else
          go fuel (n + 1)
      | .error e => .error (.authorityRejected e)
  if baseStr.utf8ByteSize <= maxIdentifierBytes then
    match DefectId.parse baseStr with
    | .error e => .error (.authorityRejected e)
    | .ok baseId =>
      if !isDefectIdUsed s curDefects baseId then
        .ok baseId
      else
        go (usedCount + 1) startCounter
  else
    go (usedCount + 1) startCounter

def allocateFreshDefectId
    (s : KernelState)
    (curDefects : List ChangeDefect)
    (fid : FindingId)
    (startCounter : Nat) : Except DomainRejection DefectId :=
  allocateFreshDefectIdFromBase s curDefects s!"def-{fid.value}" startCounter

def proposalEvalRank (sys : SystemicProposal) : Nat :=
  match sys with
  | .requestOwnerAcceptedRisk _ => 0
  | .proposeEliminatedUpstream _ _ => 1
  | .proposeDeferredWithinBounds _ => 1
  | .keepStanding => 2

def orderProposalsForEval (ps : List PersistedClosureProposal) : List PersistedClosureProposal :=
  let r0 := ps.filter fun x => proposalEvalRank x.systemicAction == 0
  let r1 := ps.filter fun x => proposalEvalRank x.systemicAction == 1
  let r2 := ps.filter fun x => proposalEvalRank x.systemicAction == 2
  r0 ++ r1 ++ r2

def pruneStagedForSource
    (defects : List ChangeDefect)
    (staged : List PersistedClosureProposal)
    (src : DefectSource) : List PersistedClosureProposal :=
  staged.filter fun p =>
    match defects.find? (fun d => d.defectId == p.defectId) with
    | some d => d.source != src
    | none => false

def pruneConflictingSiblingElimStaged
    (runs : List BranchRunState)
    (curRunId : RunId)
    (src : DefectSource)
    (fAuthors : List ActorId) : List BranchRunState :=
  runs.map fun sib =>
    if !sib.phase.isTerminal && sib.runId != curRunId && !sib.stagedClosures.isEmpty then
      let kept := sib.stagedClosures.filter fun p =>
        let forElim := proposalIsElimination p
        if proposalIsSourceWide p then
          match sib.defects.find? (fun d => d.defectId == p.defectId) with
          | some d => !(d.source == src && fAuthors.any (authorityConflictsWithAuthor p.certifierRecord forElim))
          | none => false
        else
          true
      if kept.length == sib.stagedClosures.length then sib
      else { sib with stagedClosures := kept }
    else sib

def checkSiblingInFlightVerifyElimConflict
    (runs : List BranchRunState)
    (curRunId : RunId)
    (src : DefectSource)
    (fAuthors : List ActorId) : Except DomainRejection Unit :=
  allExcept
    (fun sib =>
      if !sib.phase.isTerminal && sib.runId != curRunId then
        match sib.phase with
        | .awaitingEffect _ (.afterVerifyUpstreamCommit sibSrc _ _ certRec _ _ _) =>
          if sibSrc == src && fAuthors.any (authorityConflictsWithAuthor certRec true) then
            .error (.authorityRejected (.authorFixerConflict certRec.actor.value))
          else
            .ok ()
        | _ => .ok ()
      else
        .ok ())
    runs

structure IngestAcc where
  defects : List ChangeDefect
  sm1s : List SM1Record
  staged : List PersistedClosureProposal
  sibRuns : List BranchRunState
  totalObs : Nat
  openIds : List DefectId
  deriving DecidableEq

def isStagedSystemicExcused
    (defects : List ChangeDefect)
    (sm : SM1Record)
    (staged : List PersistedClosureProposal)
    (existing : ChangeDefect)
    (f : ConfirmedDefectFinding) : Bool :=
  let standingValid : Bool :=
    !sm.isChronicChurnActive &&
    match sm.state with
    | .ownerAcceptedRisk _ _ => true
    | .eliminatedUpstream _ _ _ =>
      !existing.repairIntroduced && sm1CoversOccurrence sm f.attributedChanges
    | .deferredActive _ _ originOcc =>
      !existing.repairIntroduced && occurrenceCoveredBy originOcc f.attributedChanges && !sm.hasRecurred
    | _ => false
  let propValid (targetDef : ChangeDefect) (p : PersistedClosureProposal) : Bool :=
    let isExplicitOwner :=
      p.certifierRecord.wasOwnerAuthority && p.certifierRecord.origin == .explicitInteractive
    match p.systemicAction with
    | .proposeDeferredWithinBounds _ =>
      !sm.isChronicChurnActive && !sm.hasRecurred &&
      match sm.state with
      | .defectDetected =>
        sm.seenOccurrences.tail.isEmpty && occurrenceCoveredBy sm.seenOccurrences.head targetDef.attributedChanges
      | .deferredActive _ _ originOcc =>
        !targetDef.repairIntroduced && occurrenceCoveredBy originOcc targetDef.attributedChanges
      | _ => false
    | .proposeEliminatedUpstream _ landedSha =>
      match sm.state with
      | .ownerAcceptedRisk _ _ => false
      | .eliminatedUpstream _ _ existingSha =>
        (!targetDef.repairIntroduced && !sm.isChronicChurnActive && sm1CoversOccurrence sm targetDef.attributedChanges) ||
        (existingSha == landedSha && isExplicitOwner)
      | _ =>
        (!sm.requiresOwnerResolution || isExplicitOwner) &&
        (!sm.isChronicChurnActive || (isExplicitOwner && p.churnAck.isSome))
    | .requestOwnerAcceptedRisk _ =>
      isExplicitOwner &&
      match sm.state with
      | .eliminatedUpstream _ _ _ => false
      | _ => true
    | .keepStanding => false
  match staged.find? (fun p => p.defectId == existing.defectId) with
  | some p =>
    match p.systemicAction with
    | .keepStanding =>
      standingValid ||
      staged.any fun q =>
        q.defectId != existing.defectId &&
        match defects.find? (fun d2 => d2.defectId == q.defectId && d2.source == existing.source) with
        | none => false
        | some d2 =>
          propValid d2 q &&
          match q.systemicAction with
          | .requestOwnerAcceptedRisk _ => true
          | .proposeEliminatedUpstream _ _ =>
            !existing.repairIntroduced && sm1CoversOccurrence sm f.attributedChanges
          | .proposeDeferredWithinBounds _ =>
            let originOcc :=
              match sm.state with
              | .deferredActive _ _ orig => orig
              | _ => sm.seenOccurrences.head
            !existing.repairIntroduced && !sm.hasRecurred && occurrenceCoveredBy originOcc f.attributedChanges
          | .keepStanding => false
    | _ => propValid existing p
  | none =>
    existing.systemicClosure.isSome && standingValid

def isDefectExcusedByShippedException
    (repo : RepoId)
    (defects : List ChangeDefect)
    (sm1s : List SM1Record)
    (staged : List PersistedClosureProposal)
    (existing : ChangeDefect)
    (f : ConfirmedDefectFinding) : Bool :=
  let hasStagedFix : Bool :=
    staged.any fun p => p.defectId == existing.defectId && p.instanceAction == .fixedBeforeLanding
  let instExcused : Bool :=
    (match existing.instanceClosure with
     | some ic@(.scopedShippedException r _ _ _) =>
       r == repo && ic.coversOccurrence f.attributedChanges
     | _ => false) ||
    staged.any fun p =>
      p.defectId == existing.defectId &&
      p.certifierRecord.repo == repo &&
      p.certifierRecord.wasOwnerAuthority &&
      p.certifierRecord.origin == .explicitInteractive &&
      match p.instanceAction with
      | .requestScopedShippedException _ => true
      | .fixedBeforeLanding => false
  !hasStagedFix && instExcused &&
  match findSM1? sm1s existing.source with
  | some sm => isStagedSystemicExcused defects sm staged existing f
  | none => false

def checkSM1CoordAuthorConflict
    (sm1s : List SM1Record)
    (src : DefectSource)
    (fAuthors : List ActorId) : Except DomainRejection Unit :=
  match findSM1? sm1s src with
  | none => .ok ()
  | some sm =>
    let stateCheck : Except DomainRejection Unit :=
      match sm.state with
      | .ownerAcceptedRisk acc _ =>
        checkCertifierAgainstActors fAuthors acc false
      | .reopenedByOwner priorAcc reopenedBy _ =>
        match checkCertifierAgainstActors fAuthors priorAcc false with
        | .error err => .error err
        | .ok () => checkCertifierAgainstActors fAuthors reopenedBy false
      | _ => .ok ()
    match stateCheck with
    | .error err => .error err
    | .ok () =>
      match sm.watermark with
      | some wm => checkCertifierAgainstActors fAuthors wm.acknowledgedBy false
      | none => .ok ()

def ingestSingleConfirmedDefect
    (s : KernelState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (detectedAtHead : CommitSha)
    (thresh : Nat)
    (hThresh : thresh >= 2)
    (acc : IngestAcc)
    (f : ConfirmedDefectFinding) : Except DomainRejection IngestAcc :=
  if f.source.repo != ledger.repo then
    .error (.repoMismatch ledger.repo f.source.repo)
  else
    match allExcept
      (fun cid =>
        if br.sweptChanges.contains cid then .ok ()
        else .error (.defectAttributedToUnsweptChange cid))
      f.attributedChanges.changes.toList with
    | .error err => .error err
    | .ok () =>
      let fAuthors := activeAuthorsForOccurrence ledger br f.attributedChanges
      match checkSiblingInFlightVerifyElimConflict acc.sibRuns br.runId f.source fAuthors with
      | .error err => .error err
      | .ok () =>
        match checkSM1CoordAuthorConflict acc.sm1s f.source fAuthors with
        | .error err => .error err
        | .ok () =>
          let sibRuns' := pruneConflictingSiblingElimStaged acc.sibRuns br.runId f.source fAuthors
          match acc.defects.find? (fun d => defectMatchesFinding d f) with
          | some existing =>
            if !isDefectExcusedByShippedException ledger.repo acc.defects acc.sm1s acc.staged existing f then
              let staged' :=
                (pruneStagedForSource acc.defects acc.staged existing.source).filter fun p =>
                  p.defectId != existing.defectId
              let reopened :=
                if existing.instanceClosure == some .fixedBeforeLanding then
                  { existing with detectedAtHead := detectedAtHead, instanceClosure := none, systemicClosure := none }
                else
                  { existing with detectedAtHead := detectedAtHead }
              let sm1s' :=
                if existing.instanceClosure == some .fixedBeforeLanding then
                  match findSM1? acc.sm1s existing.source with
                  | some sm =>
                    match sm.state with
                    | .eliminatedUpstream forms _ _ =>
                      upsertSM1 acc.sm1s { sm with state := .eliminationFalsified forms existing.attributedChanges }
                    | _ => acc.sm1s
                  | none => acc.sm1s
                else
                  acc.sm1s
              let defects' := acc.defects.map fun x => if x.defectId == existing.defectId then reopened else x
              .ok
                { defects := defects'
                  sm1s := sm1s'
                  staged := staged'
                  sibRuns := sibRuns'
                  totalObs := acc.totalObs
                  openIds := acc.openIds ++ [existing.defectId] }
            else
              let refreshed := { existing with detectedAtHead := detectedAtHead }
              let defects' := acc.defects.map fun x => if x.defectId == existing.defectId then refreshed else x
              .ok { acc with defects := defects', sibRuns := sibRuns' }
          | none =>
            let staged' := pruneStagedForSource acc.defects acc.staged f.source
            match allocateFreshDefectId s acc.defects f.findingId (acc.totalObs + 1) with
            | .error err => .error err
            | .ok did =>
              let newDef : ChangeDefect :=
                { defectId := did
                  source := f.source
                  attributedChanges := f.attributedChanges
                  rootCauses := f.rootCauses
                  contentKey := f.contentKey
                  description := f.description
                  repairIntroduced := f.repairIntroduced
                  detectedAtHead := detectedAtHead
                  instanceClosure := none
                  systemicClosure := none }
              let sm1s1 := sm1ObserveOccurrence acc.sm1s f.source f.attributedChanges f.repairIntroduced thresh hThresh
              let sm1s2 :=
                match findSM1? sm1s1 f.source with
                | some sm =>
                  match sm.state with
                  | .eliminatedUpstream forms cert _ =>
                    if fAuthors.any (authorityConflictsWithAuthor cert true) then
                      upsertSM1 sm1s1 { sm with state := .eliminationFalsified forms f.attributedChanges }
                    else
                      sm1s1
                  | _ => sm1s1
                | none => sm1s1
              .ok
                { defects := acc.defects ++ [newDef]
                  sm1s := sm1s2
                  staged := staged'
                  sibRuns := sibRuns'
                  totalObs := acc.totalObs + 1
                  openIds := acc.openIds ++ [did] }

def ingestConfirmedDefectsLoop
    (s : KernelState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (detectedAtHead : CommitSha)
    (thresh : Nat)
    (hThresh : thresh >= 2)
    (acc : IngestAcc) : List ConfirmedDefectFinding → Except DomainRejection IngestAcc
  | [] => .ok acc
  | f :: rest =>
    match ingestSingleConfirmedDefect s ledger br detectedAtHead thresh hThresh acc f with
    | .error err => .error err
    | .ok acc' => ingestConfirmedDefectsLoop s ledger br detectedAtHead thresh hThresh acc' rest

def ingestConfirmedDefects
    (s : KernelState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (detectedAtHead : CommitSha)
    (findings : List ConfirmedDefectFinding) :
    Except DomainRejection (KernelState × BranchRunState × List DefectId) :=
  let ⟨thresh, hThresh⟩ := effectiveChurnThreshold br
  let initAcc : IngestAcc :=
    { defects := br.defects
      sm1s := ledger.sm1
      staged := br.stagedClosures
      sibRuns := s.branchRuns
      totalObs := ledger.totalConfirmedDefectsObserved
      openIds := [] }
  match ingestConfirmedDefectsLoop s ledger br detectedAtHead thresh hThresh initAcc findings with
  | .error err => .error err
  | .ok res =>
    let ledger' := { ledger with sm1 := res.sm1s, totalConfirmedDefectsObserved := res.totalObs }
    let br' :=
      { br with
        defects := res.defects
        stagedClosures := res.staged
        passedWithOverride := hasActiveShippedException res.defects || br.ciOverrideRationale.isSome }
    .ok ({ s with ledger := ledger', branchRuns := res.sibRuns }, br', res.openIds.eraseDups)

abbrev UnverifiedUpstreamClaim :=
  DefectSource × NonEmptyList EliminationForm × CommitSha × PersistedAuthorityRecord × Option NonVacuousRationale

structure ProposalEvalOutcome where
  defects : List ChangeDefect
  sm1s : List SM1Record
  expirySm1s : List SM1Record
  parkReasons : List ParkingReason
  needsRepairCommit : Bool
  unverifiedCommit? : Option UnverifiedUpstreamClaim
  isNonOwner : Bool
  isImmediateOwnerOnly : Bool
  deriving DecidableEq

def matchingShippedException? (repo : RepoId) (d : ChangeDefect) : Option InstanceClosure :=
  match d.instanceClosure with
  | some ic@(.scopedShippedException r _ _ _) =>
    if r == repo && ic.coversOccurrence d.attributedChanges then some ic else none
  | _ => none

def stagedProposalNeedsFullRecheck
    (repo : RepoId)
    (defects : List ChangeDefect)
    (p : PersistedClosureProposal) : Bool :=
  (match p.systemicAction with
   | .proposeDeferredWithinBounds _ | .proposeEliminatedUpstream _ _ => true
   | _ => false) ||
  (p.instanceAction == .fixedBeforeLanding &&
    match defects.find? (fun d => d.defectId == p.defectId) with
    | some d => (matchingShippedException? repo d).isSome
    | none => false)

def defaultInstanceActionForDefect (repo : RepoId) (d : ChangeDefect) : InstanceProposal :=
  match matchingShippedException? repo d with
  | some (.scopedShippedException _ _ rat _) => .requestScopedShippedException rat
  | _ => .fixedBeforeLanding

structure InstanceEvalResult where
  instClosure? : Option InstanceClosure
  needsRepair : Bool
  parkReasons : List ParkingReason
  deriving DecidableEq

def evalInstanceProposal
    (ledger : RepoLedger)
    (sweptHead : CommitSha)
    (d : ChangeDefect)
    (authors : List ActorId)
    (prop : PersistedClosureProposal)
    (isExplicitOwner : Bool) : Except DomainRejection InstanceEvalResult :=
  let existingShippedException? := matchingShippedException? ledger.repo d
  match prop.instanceAction with
  | .fixedBeforeLanding =>
    match existingShippedException? with
    | some _ =>
      if isExplicitOwner then
        match validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord true authors false with
        | .error err => .error err
        | .ok () =>
          .ok { instClosure? := some .fixedBeforeLanding, needsRepair := sweptHead == d.detectedAtHead, parkReasons := [] }
      else
        .error (.ownerAuthorityRequired "only explicit Owner may replace an approved scopedShippedException with fixedBeforeLanding")
    | none =>
      .ok { instClosure? := some .fixedBeforeLanding, needsRepair := sweptHead == d.detectedAtHead, parkReasons := [] }
  | .requestScopedShippedException rat =>
    if isExplicitOwner then
      match existingShippedException? with
      | some existingIc =>
        .ok { instClosure? := some existingIc, needsRepair := false, parkReasons := [] }
      | none =>
        match validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord true authors false with
        | .error err => .error err
        | .ok () =>
          .ok
            { instClosure? := some (.scopedShippedException ledger.repo prop.certifierRecord rat d.attributedChanges)
              needsRepair := false
              parkReasons := [] }
    else
      .ok { instClosure? := none, needsRepair := false, parkReasons := [.scopedShippedExceptionApproval d.defectId] }

structure SystemicEvalResult where
  sm1s : List SM1Record
  expirySm1s : List SM1Record
  sysClosure? : Option SystemicClosure
  parkReasons : List ParkingReason
  unverifiedCommit? : Option UnverifiedUpstreamClaim
  deriving DecidableEq

def evalKeepStandingSystemic
    (ledger : RepoLedger)
    (d : ChangeDefect)
    (sm : SM1Record)
    (authors elimAuthors : List ActorId)
    (sm1s expirySm1s : List SM1Record) : SystemicEvalResult :=
  let sourceAuthors := (elimAuthors ++ authors).eraseDups
  match sm.state with
  | .ownerAcceptedRisk acc rat =>
    let wmOk : Except DomainRejection Unit :=
      match sm.watermark with
      | some wm =>
        if wm.acknowledgedBy.actor == acc.actor then
          validatePersistedAuthorityRecord ledger.ownership wm.acknowledgedBy true sourceAuthors false
        else
          .ok ()
      | none => .ok ()
    let accCheck : Except DomainRejection Unit :=
      match validatePersistedAuthorityRecord ledger.ownership acc true sourceAuthors false with
      | .error err => .error err
      | .ok () => wmOk
    match accCheck with
    | .ok () =>
      { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := some (.ownerAcceptedRisk d.source acc rat),
        parkReasons := [], unverifiedCommit? := none }
    | .error _ =>
      { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
        parkReasons := [.ownerAcceptedRiskApproval d.source], unverifiedCommit? := none }
  | .eliminatedUpstream forms cert sha =>
    let committedWasElim : Bool :=
      match findSM1? ledger.sm1 d.source with
      | some comm =>
        match comm.state with
        | .eliminatedUpstream _ _ _ => true
        | _ => false
      | none => false
    match validatePersistedAuthorityRecord ledger.ownership cert false elimAuthors true with
    | .error _ =>
      let smFalsified := { sm with state := .eliminationFalsified forms d.attributedChanges }
      let prs :=
        if smFalsified.isChronicChurnActive then
          [.eliminationFalsified d.source, .chronicChurn d.source]
        else
          [.eliminationFalsified d.source]
      let nextExpiry := if committedWasElim then upsertSM1 expirySm1s smFalsified else expirySm1s
      { sm1s := upsertSM1 sm1s smFalsified, expirySm1s := nextExpiry,
        sysClosure? := none, parkReasons := prs, unverifiedCommit? := none }
    | .ok () =>
      if !d.repairIntroduced && !sm.isChronicChurnActive && sm1CoversOccurrence sm d.attributedChanges then
        { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := some (.eliminatedUpstream d.source forms cert sha),
          parkReasons := [], unverifiedCommit? := none }
      else if d.repairIntroduced || !sm1CoversOccurrence sm d.attributedChanges then
        let smFalsified := { sm with state := .eliminationFalsified forms d.attributedChanges }
        let prs :=
          if smFalsified.isChronicChurnActive then
            [.eliminationFalsified d.source, .chronicChurn d.source]
          else
            [.eliminationFalsified d.source]
        let nextExpiry := if committedWasElim then upsertSM1 expirySm1s smFalsified else expirySm1s
        { sm1s := upsertSM1 sm1s smFalsified, expirySm1s := nextExpiry,
          sysClosure? := none, parkReasons := prs, unverifiedCommit? := none }
      else
        { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
          parkReasons := [.chronicChurn d.source], unverifiedCommit? := none }
  | .deferredActive bounds cert originOcc =>
    if !d.repairIntroduced && occurrenceCoveredBy originOcc d.attributedChanges && !sm.hasRecurred && !sm.isChronicChurnActive then
      match validatePersistedAuthorityRecord ledger.ownership cert false sourceAuthors false with
      | .ok () =>
        { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := some (.deferredWithinBounds d.source bounds cert),
          parkReasons := [], unverifiedCommit? := none }
      | .error _ =>
        { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
          parkReasons := [.recurrenceOwnerResolution d.source], unverifiedCommit? := none }
    else
      let committedWasDeferred : Bool :=
        match findSM1? ledger.sm1 d.source with
        | some comm =>
          match comm.state with
          | .deferredActive _ _ _ => true
          | _ => false
        | none => false
      let trig : DeferralExpiryTrigger :=
        if d.repairIntroduced then .repairIntroducedDefect d.attributedChanges
        else if sm.isChronicChurnActive then .chronicChurnBreach sm.unacknowledgedChurn sm.churnThreshold
        else .recurrenceOnDistinctChange d.attributedChanges
      let smExpired := { sm with state := .deferredExpired bounds trig }
      let nextExpiry := if committedWasDeferred then upsertSM1 expirySm1s smExpired else expirySm1s
      { sm1s := upsertSM1 sm1s smExpired, expirySm1s := nextExpiry,
        sysClosure? := none, parkReasons := [.deferredExpired d.source], unverifiedCommit? := none }
  | .deferredExpired _ _ =>
    { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
      parkReasons := [.deferredExpired d.source], unverifiedCommit? := none }
  | .eliminationFalsified _ _ =>
    { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
      parkReasons := [.eliminationFalsified d.source], unverifiedCommit? := none }
  | .reopenedByOwner _ _ _ =>
    { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
      parkReasons := [.reopenedByOwner d.source], unverifiedCommit? := none }
  | .defectDetected =>
    { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
      parkReasons := [.missingTwoPartClosure d.defectId], unverifiedCommit? := none }

def evalProposeEliminatedSystemic
    (ledger : RepoLedger)
    (br : BranchRunState)
    (sweptHead : CommitSha)
    (d : ChangeDefect)
    (sm : SM1Record)
    (elimAuthors : List ActorId)
    (sm1s expirySm1s : List SM1Record)
    (prop : PersistedClosureProposal)
    (isExplicitOwner : Bool)
    (forms : NonEmptyList EliminationForm)
    (landedSha : CommitSha) : Except DomainRejection SystemicEvalResult :=
  if sm.requiresOwnerResolution && !isExplicitOwner then
    let pr :=
      match sm.state with
      | .deferredExpired _ _ => ParkingReason.deferredExpired d.source
      | .eliminationFalsified _ _ => ParkingReason.eliminationFalsified d.source
      | .reopenedByOwner _ _ _ => ParkingReason.reopenedByOwner d.source
      | _ =>
        if sm.isChronicChurnActive then ParkingReason.chronicChurn d.source
        else ParkingReason.recurrenceOwnerResolution d.source
    .ok
      { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
        parkReasons := [pr], unverifiedCommit? := none }
  else
    let unverified? : Option UnverifiedUpstreamClaim :=
      if landedSha != sweptHead && !br.verifiedUpstreamCommits.contains landedSha then
        some (d.source, forms, landedSha, prop.certifierRecord, prop.churnAck)
      else
        none
    match sm1ApplyEliminatedUpstream sm d.attributedChanges d.repairIntroduced forms landedSha prop.certifierRecord prop.churnAck with
    | .error err => .error err
    | .ok (sm', sc) =>
      let finalCertCheck : Except DomainRejection Unit :=
        match sc with
        | .eliminatedUpstream _ _ finalCert _ =>
          validatePersistedAuthorityRecord ledger.ownership finalCert false elimAuthors true
        | _ => .ok ()
      match finalCertCheck with
      | .error err => .error err
      | .ok () =>
        .ok
          { sm1s := upsertSM1 sm1s sm', expirySm1s := expirySm1s, sysClosure? := some sc,
            parkReasons := [], unverifiedCommit? := unverified? }

def evalProposeDeferredSystemic
    (ledger : RepoLedger)
    (d : ChangeDefect)
    (sm : SM1Record)
    (sourceAuthors : List ActorId)
    (sm1s expirySm1s : List SM1Record)
    (prop : PersistedClosureProposal)
    (bounds : NonEmptyList DeferralBound) : Except DomainRejection SystemicEvalResult :=
  match sm1ApplyDeferredWithinBounds sm d.attributedChanges d.repairIntroduced bounds prop.certifierRecord with
  | .ok (sm', sc) =>
    let finalCertCheck : Except DomainRejection Unit :=
      match sc with
      | .deferredWithinBounds _ _ finalCert =>
        validatePersistedAuthorityRecord ledger.ownership finalCert false sourceAuthors false
      | _ => .ok ()
    match finalCertCheck with
    | .error err => .error err
    | .ok () =>
      .ok
        { sm1s := upsertSM1 sm1s sm', expirySm1s := expirySm1s, sysClosure? := some sc,
          parkReasons := [], unverifiedCommit? := none }
  | .error (.irreversibleDeferralExpiry _) =>
    .ok { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
          parkReasons := [.deferredExpired d.source], unverifiedCommit? := none }
  | .error (.falsifiedEliminationCannotDefer _) =>
    .ok { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
          parkReasons := [.eliminationFalsified d.source], unverifiedCommit? := none }
  | .error (.reopenedRiskCannotDefer _) =>
    .ok { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
          parkReasons := [.reopenedByOwner d.source], unverifiedCommit? := none }
  | .error (.chronicChurnCannotDefer _) =>
    .ok { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
          parkReasons := [.chronicChurn d.source], unverifiedCommit? := none }
  | .error (.recurrenceCannotDefer _) =>
    .ok { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
          parkReasons := [.recurrenceOwnerResolution d.source], unverifiedCommit? := none }
  | .error e => .error e

def evalSystemicProposal
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (sweptHead : CommitSha)
    (d : ChangeDefect)
    (sm : SM1Record)
    (authors elimAuthors : List ActorId)
    (sm1s expirySm1s : List SM1Record)
    (prop : PersistedClosureProposal)
    (isExplicitOwner : Bool)
    (instClosure? : Option InstanceClosure) : Except DomainRejection SystemicEvalResult :=
  if instClosure?.isNone && !isExplicitOwner then
    let extra :=
      match prop.systemicAction with
      | .requestOwnerAcceptedRisk _ => [.ownerAcceptedRiskApproval d.source]
      | _ => []
    .ok { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none, parkReasons := extra, unverifiedCommit? := none }
  else
    match prop.systemicAction with
    | .keepStanding =>
      .ok (evalKeepStandingSystemic ledger d sm authors elimAuthors sm1s expirySm1s)
    | .proposeEliminatedUpstream forms landedSha =>
      evalProposeEliminatedSystemic ledger br sweptHead d sm elimAuthors sm1s expirySm1s prop isExplicitOwner forms landedSha
    | .proposeDeferredWithinBounds bounds =>
      evalProposeDeferredSystemic ledger d sm (elimAuthors ++ authors).eraseDups sm1s expirySm1s prop bounds
    | .requestOwnerAcceptedRisk rat =>
      if isExplicitOwner then
        match validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord true authors false with
        | .error err => .error err
        | .ok () =>
          match validateOwnerAcceptedRiskCrossBranch allBranchRuns ledger d.source authors prop.certifierRecord sm with
          | .error err => .error err
          | .ok () =>
            match sm1ApplyOwnerAcceptedRisk sm prop.certifierRecord rat with
            | .error err => .error err
            | .ok (sm', sc) =>
              .ok
                { sm1s := upsertSM1 sm1s sm', expirySm1s := expirySm1s, sysClosure? := some sc,
                  parkReasons := [], unverifiedCommit? := none }
      else
        .ok
          { sm1s := sm1s, expirySm1s := expirySm1s, sysClosure? := none,
            parkReasons := [.ownerAcceptedRiskApproval d.source], unverifiedCommit? := none }

def evaluateSingleProposal
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (sweptHead : CommitSha)
    (defects : List ChangeDefect)
    (sm1s : List SM1Record)
    (expirySm1s : List SM1Record)
    (prop : PersistedClosureProposal) : Except DomainRejection ProposalEvalOutcome :=
  match defects.find? (fun x => x.defectId == prop.defectId) with
  | none => .error (.unknownDefectId prop.defectId)
  | some d =>
    let authors := activeAuthorsForOccurrence ledger br d.attributedChanges
    let elimAuthors := activeAuthorsForSourceAcrossRuns allBranchRuns ledger br defects d.source
    let forElim := proposalIsElimination prop
    let sourceWide := proposalIsSourceWide prop
    let baseCertAuthors := if sourceWide then (elimAuthors ++ authors).eraseDups else authors
    let certAuthors :=
      match prop.fixerActor with
      | some fx => (fx :: baseCertAuthors).eraseDups
      | none => baseCertAuthors
    let requireOwnerForCert := prop.churnAck.isSome
    match validatePersistedAuthorityRecord ledger.ownership prop.certifierRecord requireOwnerForCert certAuthors forElim with
    | .error err => .error err
    | .ok () =>
      match findSM1? sm1s d.source with
      | none => .error (.internalInvariantViolation s!"missing SM1 record for {d.source.render}")
      | some sm =>
        let isExplicitOwner :=
          prop.certifierRecord.wasOwnerAuthority && prop.certifierRecord.origin == .explicitInteractive
        match evalInstanceProposal ledger sweptHead d authors prop isExplicitOwner with
        | .error err => .error err
        | .ok instRes =>
          match evalSystemicProposal allBranchRuns ledger br sweptHead d sm authors elimAuthors sm1s expirySm1s prop isExplicitOwner instRes.instClosure? with
          | .error err => .error err
          | .ok sysRes =>
            let updatedDef :=
              { d with
                instanceClosure := instRes.instClosure?.orElse (fun _ => d.instanceClosure)
                systemicClosure := sysRes.sysClosure?.orElse (fun _ => d.systemicClosure) }
            let defects' := defects.map fun x => if x.defectId == d.defectId then updatedDef else x
            let isImmediateOwnerOnly :=
              isExplicitOwner &&
              !instRes.needsRepair &&
              instRes.parkReasons.isEmpty &&
              sysRes.parkReasons.isEmpty &&
              sysRes.unverifiedCommit?.isNone &&
              instRes.instClosure?.isSome &&
              sysRes.sysClosure?.isSome &&
              (match prop.instanceAction with | .requestScopedShippedException _ => true | _ => false) &&
              (match prop.systemicAction with | .requestOwnerAcceptedRisk _ | .keepStanding => true | _ => false)
            .ok
              { defects := defects'
                sm1s := sysRes.sm1s
                expirySm1s := sysRes.expirySm1s
                parkReasons := instRes.parkReasons ++ sysRes.parkReasons
                needsRepairCommit := instRes.needsRepair
                unverifiedCommit? := sysRes.unverifiedCommit?
                isNonOwner := !isExplicitOwner
                isImmediateOwnerOnly := isImmediateOwnerOnly }

inductive StagedCommitOutcome where
  | committed (ledger : RepoLedger) (br : BranchRunState) (parkReasons : List ParkingReason)
  | needsVerifyUpstream
      (source : DefectSource)
      (forms : NonEmptyList EliminationForm)
      (landedCommit : CommitSha)
      (certifier : PersistedAuthorityRecord)
      (churnAck : Option NonVacuousRationale)
  | needsRepair (parkReasons : NonEmptyList ParkingReason)
  deriving DecidableEq

def stagedEvalStaleReason? : DomainRejection → Option ParkingReason
  | .authorityRejected (.authorFixerConflict a) =>
    some (.checkerProtocolViolation .verify s!"staged closure certifier conflicts with active authors ({a})")
  | .invalidSM1Transition msg =>
    some (.checkerProtocolViolation .verify s!"staged closure superseded by concurrent SM1 state: {msg}")
  | .ownerAuthorityRequired msg =>
    some (.checkerProtocolViolation .verify s!"staged closure now requires explicit owner resolution: {msg}")
  | _ => none

def stagedMutatesSource
    (defects : List ChangeDefect)
    (staged : List PersistedClosureProposal)
    (src : DefectSource) : Bool :=
  staged.any fun p =>
    (match p.systemicAction with | .keepStanding => false | _ => true) &&
    match defects.find? (fun d => d.defectId == p.defectId) with
    | some d => d.source == src
    | none => false

structure StagedFoldAcc where
  defs : List ChangeDefect
  sm1s : List SM1Record
  expSm1s : List SM1Record
  immediateSm1s : List SM1Record
  parkReasons : List ParkingReason
  repairDefectIds : List DefectId
  conflictingIds : List DefectId
  firstFixer? : Option ActorId
  anyNonOwnerRepair : Bool
  anyNewNonOwner : Bool
  firstUnverified? : Option UnverifiedUpstreamClaim
  immediateOwnerProps : List PersistedClosureProposal
  stagedProps : List PersistedClosureProposal
  deriving DecidableEq

def initStagedFoldAcc (ledger : RepoLedger) (br : BranchRunState) : StagedFoldAcc :=
  { defs := br.defects
    sm1s := ledger.sm1
    expSm1s := ledger.sm1
    immediateSm1s := ledger.sm1
    parkReasons := []
    repairDefectIds := []
    conflictingIds := []
    firstFixer? := none
    anyNonOwnerRepair := false
    anyNewNonOwner := false
    firstUnverified? := none
    immediateOwnerProps := []
    stagedProps := [] }

def foldStagedProposals
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (sweptHead : CommitSha)
    (allowStaleAsPark : Bool)
    (newPropIds : List DefectId)
    (acc : StagedFoldAcc) : List PersistedClosureProposal → Except DomainRejection StagedFoldAcc
  | [] => .ok acc
  | prop :: rest =>
    match evaluateSingleProposal allBranchRuns ledger br sweptHead acc.defs acc.sm1s acc.expSm1s prop with
    | .ok res =>
      let isNew := newPropIds.contains prop.defectId
      let canApplyImmediate : Bool :=
        res.isImmediateOwnerOnly &&
        match prop.systemicAction with
        | .keepStanding =>
          match acc.defs.find? (fun x => x.defectId == prop.defectId) with
          | none => false
          | some d =>
            !stagedMutatesSource acc.defs acc.stagedProps d.source &&
            match evaluateSingleProposal allBranchRuns { ledger with sm1 := acc.immediateSm1s } br sweptHead
              acc.defs acc.immediateSm1s acc.immediateSm1s prop with
            | .ok immRes =>
              immRes.parkReasons.isEmpty && !immRes.needsRepairCommit &&
              immRes.unverifiedCommit?.isNone && immRes.isImmediateOwnerOnly
            | .error _ => false
        | _ => true
      let immediateSm1s' :=
        if canApplyImmediate then
          match res.defects.find? (fun x => x.defectId == prop.defectId) with
          | some d =>
            match findSM1? res.sm1s d.source with
            | some smUpd => upsertSM1 acc.immediateSm1s smUpd
            | none => acc.immediateSm1s
          | none => acc.immediateSm1s
        else
          acc.immediateSm1s
      let acc' : StagedFoldAcc :=
        { defs := res.defects
          sm1s := res.sm1s
          expSm1s := res.expirySm1s
          immediateSm1s := immediateSm1s'
          parkReasons := acc.parkReasons ++ res.parkReasons
          repairDefectIds := if res.needsRepairCommit then acc.repairDefectIds ++ [prop.defectId] else acc.repairDefectIds
          conflictingIds := acc.conflictingIds
          firstFixer? := if res.needsRepairCommit && acc.firstFixer?.isNone then prop.fixerActor else acc.firstFixer?
          anyNonOwnerRepair := acc.anyNonOwnerRepair || (res.needsRepairCommit && res.isNonOwner)
          anyNewNonOwner := acc.anyNewNonOwner || (isNew && res.isNonOwner)
          firstUnverified? := if acc.firstUnverified?.isNone && res.unverifiedCommit?.isSome then res.unverifiedCommit? else acc.firstUnverified?
          immediateOwnerProps := if canApplyImmediate then acc.immediateOwnerProps ++ [prop] else acc.immediateOwnerProps
          stagedProps := if canApplyImmediate then acc.stagedProps else acc.stagedProps ++ [prop] }
      foldStagedProposals allBranchRuns ledger br sweptHead allowStaleAsPark newPropIds acc' rest
    | .error e =>
      if allowStaleAsPark then
        match stagedEvalStaleReason? e with
        | some pr =>
          let acc' :=
            { acc with
              parkReasons := acc.parkReasons ++ [pr]
              conflictingIds := acc.conflictingIds ++ [prop.defectId] }
          foldStagedProposals allBranchRuns ledger br sweptHead allowStaleAsPark newPropIds acc' rest
        | none => .error e
      else
        .error e

def commitStagedClosures
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (sweptHead : CommitSha) : Except DomainRejection StagedCommitOutcome :=
  if br.stagedClosures.isEmpty then
    .ok (.committed ledger br [])
  else
    let ordered := orderProposalsForEval br.stagedClosures
    match foldStagedProposals allBranchRuns ledger br sweptHead true [] (initStagedFoldAcc ledger br) ordered with
    | .error err => .error err
    | .ok acc =>
      let repairReasons := acc.repairDefectIds.map ParkingReason.missingTwoPartClosure
      if !acc.parkReasons.isEmpty then
        .ok (.committed { ledger with sm1 := acc.expSm1s } { br with stagedClosures := [] } (repairReasons ++ acc.parkReasons).eraseDups)
      else
        match NonEmptyList.ofList? repairReasons.eraseDups with
        | some rs => .ok (.needsRepair rs)
        | none =>
          match acc.firstUnverified? with
          | some (src, forms, landedSha, certRec, churnAck) =>
            .ok (.needsVerifyUpstream src forms landedSha certRec churnAck)
          | none =>
            let postUnresolved := collectUnresolvedParkingReasons acc.sm1s acc.defs
            if !postUnresolved.isEmpty then
              .ok (.committed { ledger with sm1 := acc.expSm1s } { br with stagedClosures := [] } postUnresolved)
            else
              let ledger' := { ledger with sm1 := acc.sm1s }
              let br' :=
                { br with
                  defects := acc.defs
                  stagedClosures := []
                  passedWithOverride := hasActiveShippedException acc.defs || br.ciOverrideRationale.isSome }
              .ok (.committed ledger' br' [])

def collectUnresolvedWithStagedLoop
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (sweptHead : CommitSha)
    (defs : List ChangeDefect)
    (sm1s expSm1s : List SM1Record)
    (stagedPrs : List ParkingReason) :
    List PersistedClosureProposal → Except DomainRejection (List ParkingReason)
  | [] => .ok (stagedPrs ++ collectUnresolvedParkingReasons sm1s defs).eraseDups
  | prop :: rest =>
    match evaluateSingleProposal allBranchRuns ledger br sweptHead defs sm1s expSm1s prop with
    | .ok res =>
      let extra :=
        if res.needsRepairCommit || res.unverifiedCommit?.isSome then
          [.missingTwoPartClosure prop.defectId]
        else
          []
      collectUnresolvedWithStagedLoop allBranchRuns ledger br sweptHead res.defects res.sm1s res.expirySm1s
        (stagedPrs ++ res.parkReasons ++ extra) rest
    | .error e =>
      match stagedEvalStaleReason? e with
      | some _ =>
        collectUnresolvedWithStagedLoop allBranchRuns ledger br sweptHead defs sm1s expSm1s
          (stagedPrs ++ [.missingTwoPartClosure prop.defectId]) rest
      | none => .error e

def collectUnresolvedWithStaged
    (allBranchRuns : List BranchRunState)
    (ledger : RepoLedger)
    (br : BranchRunState)
    (sweptHead : CommitSha)
    (staged : List PersistedClosureProposal) : Except DomainRejection (List ParkingReason) :=
  if staged.isEmpty then
    .ok (collectUnresolvedParkingReasons ledger.sm1 br.defects)
  else
    collectUnresolvedWithStagedLoop allBranchRuns ledger br sweptHead br.defects ledger.sm1 ledger.sm1 []
      (orderProposalsForEval staged)

end

end VandVCore
