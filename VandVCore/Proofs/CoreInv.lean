module

public import VandVCore.Proofs.ListLemmas

namespace VandVCore.Proofs

open VandVCore
open VandVCore.Obligations

@[expose] public section

def isPublishCmdFor (rid : RunId) : EffectCommand → Bool
  | .preparePublishFacts rr _ _ _ => rr == rid
  | .writePrePushAttestation rr _ _ => rr == rid
  | .pushWithSafety rr _ => rr == rid
  | _ => false

def isSafeAgentCmd (br : BranchRunState) (cmd : EffectCommand) : Prop :=
  ∀ spec, cmd = .invokeNeutralizedAgent spec →
    spec.runId = br.runId ∧
    (∀ st fx, spec.turnKind = .fixerRepair st fx →
      ∃ pol, br.policy = some pol ∧ pol.disableProjectSettings = false)

def isSafePending (br : BranchRunState) (p : PendingEffect) (tgt : EffectResumeTarget) : Prop :=
  isSafeAgentCmd br p.command ∧
  (∀ rid, isPublishCmdFor rid p.command = true → rid = br.runId) ∧
  (∀ rid w, p.command = .pushWithSafety rid w →
    ∃ base, tgt = .afterPush w.plan.proposedHead base w.existingPr)

def isSafePhase (br : BranchRunState) : Prop :=
  ∀ p tgt, br.phase = .awaitingEffect p tgt → isSafePending br p tgt

def prePushPhaseInv (repo : RepoId) (br : BranchRunState) : Prop :=
  (∀ p plan prRef base,
    br.phase = .awaitingEffect p (.afterPrePushAttestation plan prRef base) →
    p.command = .writePrePushAttestation br.runId prRef plan.proposedHead ∧
    p.idempotencyKey.tag = .prePushAttest ∧
    p.idempotencyKey.repo = repo ∧
    p.idempotencyKey.runId = br.runId) ∧
  (∀ p h base prOpt,
    br.phase = .awaitingEffect p (.afterPush h base prOpt) →
    ∃ w wtId,
      p.command = .pushWithSafety br.runId w ∧
      w.plan.proposedHead = h ∧
      w.existingPr = prOpt ∧
      br.custody = some (.pushInProgress wtId h w.plan.archiveRef w.prePushAttested) ∧
      (∀ prRef, prOpt = some prRef →
        w.prePushAttested = true ∧
        (∃ k ∈ br.settledEffects, k.repo = repo ∧ k.runId = br.runId ∧ k.tag = .prePushAttest)))

def isImmediateOwnerOnlyShape (p : PersistedClosureProposal) : Bool :=
  p.certifierRecord.wasOwnerAuthority &&
  p.certifierRecord.origin == .explicitInteractive &&
  (match p.instanceAction with | .requestScopedShippedException _ => true | _ => false) &&
  (match p.systemicAction with | .requestOwnerAcceptedRisk _ | .keepStanding => true | _ => false)

def occInLedger (ledger : RepoLedger) (occ : OccurrenceKey) : Prop :=
  ∀ cid ∈ occ.changes.toList, ledger.changeAuthors.any (fun p => p.1 == cid) = true

def defectValid (ledger : RepoLedger) (extraChanges : List ChangeRecord) (d : ChangeDefect) : Prop :=
  d.source.repo = ledger.repo ∧
  ledger.sm1.any (fun r => r.source == d.source) = true ∧
  occInLedger ledger d.attributedChanges ∧
  (∀ r approvedBy rat attrChanges,
    d.instanceClosure = some (.scopedShippedException r approvedBy rat attrChanges) →
    r = ledger.repo ∧
    d.attributedChanges.changes.all (fun c => attrChanges.contains c) = true ∧
    occInLedger ledger attrChanges ∧
    validateSnapshotAuthority ledger.ownership approvedBy true
      (lookupLedgerAuthors ledger d.attributedChanges extraChanges ++
        lookupLedgerAuthors ledger attrChanges extraChanges).eraseDups false
      "scopedShippedException.approvedBy" = .ok ()) ∧
  (∀ sc, d.systemicClosure = some sc →
    sc.source = d.source ∧
    (∀ sm1Rec, ledger.sm1.find? (fun r => r.source == d.source) = some sm1Rec →
      sm1Rec.state ≠ .defectDetected) ∧
    match sc with
    | .eliminatedUpstream _ _ certifiedBy _ =>
      validateSnapshotAuthority ledger.ownership certifiedBy false
        (lookupLedgerAuthors ledger d.attributedChanges extraChanges) true
        "systemicClosure.eliminatedUpstream.certifiedBy" = .ok ()
    | .deferredWithinBounds _ _ certifiedBy =>
      validateSnapshotAuthority ledger.ownership certifiedBy false
        (lookupLedgerAuthors ledger d.attributedChanges extraChanges) false
        "systemicClosure.deferredWithinBounds.certifiedBy" = .ok ()
    | .ownerAcceptedRisk _ acceptedBy _ =>
      validateSnapshotAuthority ledger.ownership acceptedBy true
        (lookupLedgerAuthors ledger d.attributedChanges extraChanges) false
        "systemicClosure.ownerAcceptedRisk.acceptedBy" = .ok ())

def triggerOccInLedger (ledger : RepoLedger) : DeferralExpiryTrigger → Prop
  | .recurrenceOnDistinctChange newOcc => occInLedger ledger newOcc
  | .repairIntroducedDefect occ => occInLedger ledger occ
  | .chronicChurnBreach _ _ => True

def sm1RecordValid (s : KernelState) (r : SM1Record) : Prop :=
  let snap := takeSnapshot s
  let ledger := s.ledger
  let sourceAuthors := eliminationAuthorsForSourceInSnapshot snap ledger r.source (some r)
  r.source.repo = ledger.repo ∧
  (∀ occ ∈ r.seenOccurrences.toList, occInLedger ledger occ) ∧
  (match r.state with
   | .defectDetected => True
   | .eliminatedUpstream _ certifiedBy _ =>
     validateSnapshotAuthority ledger.ownership certifiedBy false sourceAuthors true
       "sm1.eliminatedUpstream.certifiedBy" = .ok ()
   | .eliminationFalsified _ falsifyingOcc =>
     occInLedger ledger falsifyingOcc
   | .deferredActive _ certifiedBy originOcc =>
     r.seenOccurrences.toList = [originOcc] ∧
     r.repairIntroducedCount = 0 ∧
     r.isChronicChurnActive = false ∧
     validateSnapshotAuthority ledger.ownership certifiedBy false sourceAuthors false
       "sm1.deferredActive.certifiedBy" = .ok ()
   | .deferredExpired _ trigger =>
     triggerOccInLedger ledger trigger
   | .ownerAcceptedRisk acceptedBy _ =>
     validateSnapshotAuthority ledger.ownership acceptedBy true
       (sourceAuthors ++
         defectsAuthorsForSource snap ledger r.source fun d =>
           match d.systemicClosure with
           | some (.ownerAcceptedRisk _ acc _) => acc.actor == acceptedBy.actor
           | _ => false).eraseDups false
       "sm1.ownerAcceptedRisk.acceptedBy" = .ok ()
   | .reopenedByOwner priorAcceptedBy reopenedBy _ =>
     validateSnapshotAuthority ledger.ownership priorAcceptedBy true
       (sourceAuthors ++
         defectsAuthorsForSource snap ledger r.source fun d =>
           match d.systemicClosure with
           | some (.ownerAcceptedRisk _ acc _) => acc.actor == priorAcceptedBy.actor
           | _ => false).eraseDups false
       "sm1.reopenedByOwner.priorAcceptedBy" = .ok () ∧
     validateSnapshotAuthority ledger.ownership reopenedBy true
       (sourceAuthors ++
         defectsAuthorsForSource snap ledger r.source fun d =>
           match d.systemicClosure with
           | some (.ownerAcceptedRisk _ acc _) =>
             acc.actor == priorAcceptedBy.actor || acc.actor == reopenedBy.actor
           | _ => false).eraseDups false
       "sm1.reopenedByOwner.reopenedBy" = .ok ()) ∧
  (∀ wm, r.watermark = some wm →
    wm.source = r.source ∧
    wm.acknowledgedCount ≤ r.totalDistinctOccurrences ∧
    validateSnapshotAuthority ledger.ownership wm.acknowledgedBy true
      (sourceAuthors ++
        defectsAuthorsForSource snap ledger r.source fun d =>
          match d.systemicClosure with
          | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
          | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
          | _ => false).eraseDups false
      "sm1.watermark.acknowledgedBy" = .ok ())

def sweepRecheckWF (p : SM2Phase) : Prop :=
  ((phasePendingRecheck p).contains .verify = true → (phasePendingRecheck p).contains .lint = true) ∧
  (∀ rem h, p = .sweeping .lint rem h → rem.contains .verify = false) ∧
  (∀ rem h, p = .sweeping .verify rem h → rem.contains .verify = true)

def branchRunPhaseConsistency (br : BranchRunState) : Prop :=
  let ov := hasBranchRunOverride br
  (∀ rs h rem, br.phase = .parkedForOwner rs (.clearVerifyNoSurface h rem) → rem.contains .lint = true) ∧
  (match br.phase with
   | .cleanPass _ _
   | .awaitingEffect _ (.afterCleanup (.cleanPass _ _))
   | .parkedForOwner _ (.resumeCleanup (.cleanPass _ _)) =>
     br.defects = [] ∧ ov = false
   | .passedWithClosure _ _ pOv
   | .awaitingEffect _ (.afterCleanup (.passedWithClosure _ _ pOv))
   | .parkedForOwner _ (.resumeCleanup (.passedWithClosure _ _ pOv)) =>
     (br.defects ≠ [] ∨ ov = true) ∧ pOv = ov
   | .parkedForOwner _ (.resumeWorktreePrepare _) =>
     br.stagedClosures = []
   | _ => True)

def stagedProposalReqOwner (p : PersistedClosureProposal) : Bool :=
  (match p.instanceAction with
   | .requestScopedShippedException _ => true
   | .fixedBeforeLanding => false) ||
  (match p.systemicAction with
   | .requestOwnerAcceptedRisk _ => true
   | _ => false) ||
  p.churnAck.isSome

def stagedProposalForElim (p : PersistedClosureProposal) : Bool :=
  match p.systemicAction with
  | .proposeEliminatedUpstream _ _ => true
  | _ => false

def stagedProposalSourceWide (p : PersistedClosureProposal) : Bool :=
  stagedProposalForElim p ||
  p.churnAck.isSome ||
  (match p.systemicAction with
   | .requestOwnerAcceptedRisk _ | .proposeDeferredWithinBounds _ => true
   | _ => false)

def stagedProposalAuthors (s : KernelState) (br : BranchRunState)
    (d : ChangeDefect) (p : PersistedClosureProposal) : List ActorId :=
  let brAllChanges := br.changes ++ br.ejectedChanges
  let baseAuthors :=
    if stagedProposalSourceWide p then
      (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger d.source ++
        lookupLedgerAuthors s.ledger d.attributedChanges brAllChanges).eraseDups
    else
      lookupLedgerAuthors s.ledger d.attributedChanges brAllChanges
  match p.fixerActor with
  | some fx => (fx :: baseAuthors).eraseDups
  | none => baseAuthors

def pendingMetaFor (s : KernelState) (br : BranchRunState)
    (p : PendingEffect) (tgt : EffectResumeTarget) : Prop :=
  p.idempotencyKey.seqNo ≤ s.seqNo ∧
  br.settledEffects.contains p.idempotencyKey = false ∧
  validatePendingEffectCommand s.ledger br p.command = .ok () ∧
  validatePendingEffectCompatibility p.idempotencyKey.tag p.command tgt = .ok () ∧
  (∀ src forms landedSha certRec churnAck hSha rem,
    tgt = .afterVerifyUpstreamCommit src forms landedSha certRec churnAck hSha rem →
    src.repo = s.ledger.repo ∧ s.ledger.sm1.any (fun r => r.source == src) = true)

def branchRunValid (s : KernelState) (br : BranchRunState) : Prop :=
  let snap := takeSnapshot s
  let ledger := s.ledger
  let brAllChanges := br.changes ++ br.ejectedChanges
  br.changes ≠ [] ∧
  (∀ cid ∈ br.sweptChanges, ledger.changeAuthors.any (fun p => p.1 == cid) = true) ∧
  (∀ pol, br.policy = some pol →
    pol.repo = ledger.repo ∧ pol.trustedDefaultBranch = br.branch.defaultBranch) ∧
  (∀ c ∈ brAllChanges,
    c.repo = ledger.repo ∧
    ∃ recorded, ledger.changeAuthors.find? (fun p => p.1 == c.changeId) = some (c.changeId, recorded) ∧
      ∀ a ∈ c.authorsAndFixers.toList, recorded.contains a = true) ∧
  (∀ d ∈ br.defects,
    (∀ cid ∈ d.attributedChanges.changes.toList, br.sweptChanges.contains cid = true) ∧
    defectValid ledger brAllChanges d) ∧
  (∀ k ∈ br.settledEffects, k.repo = ledger.repo ∧ k.runId = br.runId) ∧
  (∀ p tgt, br.phase = .awaitingEffect p tgt →
    p.idempotencyKey.repo = ledger.repo ∧
    p.idempotencyKey.runId = br.runId ∧
    (∀ src forms landedSha certRec churnAck hSha rem,
      tgt = .afterVerifyUpstreamCommit src forms landedSha certRec churnAck hSha rem →
      validateSnapshotAuthority ledger.ownership certRec churnAck.isSome
        (eliminationAuthorsForSourceInSnapshot snap ledger src) true
        "afterVerifyUpstreamCommit.certRec" = .ok ())) ∧
  (br.stagedClosures ≠ [] →
    allowStagedClosuresInPhase br.phase = true ∧
    (br.stagedClosures.map (·.defectId)).Nodup ∧
    ∀ p ∈ br.stagedClosures,
      ∃ d, br.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
        validateSnapshotAuthority ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
          (stagedProposalAuthors s br d p) (stagedProposalForElim p)
          "stagedClosures.certifierRecord" = .ok ()) ∧
  br.passedWithOverride = hasBranchRunOverride br ∧
  (requiresClosedDefectsForPhase br.phase = true →
    br.stagedClosures = [] ∧
    ∀ d ∈ br.defects, d.isClosed = true ∧ ledger.sm1.any (fun r => r.source == d.source) = true) ∧
  branchRunPhaseConsistency br

def escapeValid (ledger : RepoLedger) (esc : GateEscape) : Prop :=
  esc.repo = ledger.repo ∧
  esc.source.repo = ledger.repo ∧
  ledger.passedChangeSets.contains esc.originChangeSetId = true

structure CoreInv (ownership : RepoOwnership) (s : KernelState) : Prop where
  repoEq : s.ledger.repo = ownership.repo
  ownershipEq : s.ledger.ownership = ownership
  branchNamesNodup : (s.branchRuns.map (·.branch.branch)).Nodup
  runIdsNodup : (s.branchRuns.map (·.runId)).Nodup
  nonTerminalChangesNodup :
    ((s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap fun br => br.changes.map (·.changeId)).Nodup
  changeAuthorKeysNodup : (s.ledger.changeAuthors.map (·.1)).Nodup
  sm1SourcesNodup : (s.ledger.sm1.map (·.source)).Nodup
  defectIdsNodup :
    ((s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)).map (·.defectId)).Nodup
  sm1Valid : ∀ r ∈ s.ledger.sm1, sm1RecordValid s r
  ejectedDefectsValid : ∀ d ∈ s.ledger.ejectedDefects, defectValid s.ledger [] d
  branchRunsValid : ∀ br ∈ s.branchRuns, branchRunValid s br
  escapesValid : ∀ esc ∈ s.ledger.gateEscapes, escapeValid s.ledger esc
  pendingAgentSafe : ∀ br ∈ s.branchRuns, isSafePhase br
  prePushSafe : ∀ br ∈ s.branchRuns, prePushPhaseInv s.ledger.repo br
  recheckWF : ∀ br ∈ s.branchRuns, sweepRecheckWF br.phase
  defectChangesInSeen :
    ∀ d ∈ s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects),
      ∃ r ∈ s.ledger.sm1, r.source = d.source ∧
        ∀ cid ∈ d.attributedChanges.changes.toList, ∃ occ ∈ r.seenOccurrences.toList, occ.contains cid = true
  sm1SeenNodup : ∀ r ∈ s.ledger.sm1, r.seenOccurrences.toList.Nodup
  branchChangesNodup : ∀ br ∈ s.branchRuns, ((br.changes ++ br.ejectedChanges).map (·.changeId)).Nodup
  settledSeqLe : ∀ br ∈ s.branchRuns, ∀ k ∈ br.settledEffects, k.seqNo ≤ s.seqNo
  pendingMetaValid : ∀ br ∈ s.branchRuns, ∀ p tgt, br.phase = .awaitingEffect p tgt →
    pendingMetaFor s br p tgt
  custodyValid : ∀ br ∈ s.branchRuns, validateSnapshotCustody br.custody = .ok ()
  escapesOccInLedger : ∀ esc ∈ s.ledger.gateEscapes, occInLedger s.ledger esc.attributedChanges

def sm1StepMono (sm1s sm1s' : List SM1Record) : Prop :=
  (∀ r ∈ sm1s, ∀ priorBounds trig, r.state = .deferredExpired priorBounds trig →
    ∀ r' ∈ sm1s', r'.source = r.source →
      ∀ b' c' o', r'.state ≠ .deferredActive b' c' o') ∧
  (∀ r ∈ sm1s, ∀ priorForms falsifying, r.state = .eliminationFalsified priorForms falsifying →
    ∀ r' ∈ sm1s', r'.source = r.source →
      ∀ b' c' o', r'.state ≠ .deferredActive b' c' o')

def sm1ExpStep (ledger : RepoLedger) (sm1s sm1s' : List SM1Record) : Prop :=
  (sm1s'.map (·.source)).Nodup ∧
  (∀ r ∈ sm1s, ∃ r' ∈ sm1s', r'.source = r.source) ∧
  (∀ r' ∈ sm1s',
    r' ∈ sm1s ∨
    (∃ r ∈ sm1s, r'.source = r.source ∧ r'.seenOccurrences = r.seenOccurrences ∧
      r'.repairIntroducedCount = r.repairIntroducedCount ∧
      r'.watermark = r.watermark ∧ r'.churnThreshold = r.churnThreshold ∧
      ((∃ bounds trig, r'.state = .deferredExpired bounds trig ∧ triggerOccInLedger ledger trig) ∨
       (∃ forms occ, r'.state = .eliminationFalsified forms occ ∧ occInLedger ledger occ))))

def cmdsAgentSafe (s' : KernelState) (cmds : List EffectCommand) : Prop :=
  ∀ spec, .invokeNeutralizedAgent spec ∈ cmds →
    ∃ br ∈ s'.branchRuns,
      spec.runId = br.runId ∧
      (∀ st fx, spec.turnKind = .fixerRepair st fx →
        ∃ pol, br.policy = some pol ∧ pol.disableProjectSettings = false)

def cmdsPublishSafe (s' : KernelState) (cmds : List EffectCommand) : Prop :=
  ∀ rid, cmds.any (isPublishCmdFor rid) = true →
    ∃ br' ∈ s'.branchRuns,
      br'.runId = rid ∧
      ∀ d ∈ br'.defects,
        d.isClosed = true ∧
        ∃ r ∈ s'.ledger.sm1,
          r.source = d.source ∧
          r.state.isStandingValidForLanding = true ∧
          r.isChronicChurnActive = false

def cmdsPushSafe (s' : KernelState) (cmds : List EffectCommand) : Prop :=
  ∀ rid w, .pushWithSafety rid w ∈ cmds →
    w.plan.cleanliness = .clean ∧
    isValidArchiveRef w.plan.archiveRef = true ∧
    (∀ prRef, w.existingPr = some prRef →
      w.prePushAttested = true ∧
      ∃ br' ∈ s'.branchRuns,
        br'.runId = rid ∧
        (∃ wtId, br'.custody = some (.pushInProgress wtId w.plan.proposedHead w.plan.archiveRef true)) ∧
        (∃ k ∈ br'.settledEffects, k.repo = s'.ledger.repo ∧ k.runId = rid ∧ k.tag = .prePushAttest))

structure StepPost (ownership : RepoOwnership) (s s' : KernelState) (cmds : List EffectCommand) : Prop where
  inv : CoreInv ownership s'
  seqEq : s'.seqNo = s.seqNo + 1
  sm1Mono : sm1StepMono s.ledger.sm1 s'.ledger.sm1
  agentSafe : cmdsAgentSafe s' cmds
  publishSafe : cmdsPublishSafe s' cmds
  pushSafe : cmdsPushSafe s' cmds

theorem sm1StepMono_refl (sm1s : List SM1Record) (hnd : (sm1s.map (·.source)).Nodup) :
    sm1StepMono sm1s sm1s := by
  refine ⟨fun r hr pb trig hst r' hr' hsrc => ?_, fun r hr pf fals hst r' hr' hsrc => ?_⟩
  · have hEq := mem_eq_of_map_nodup hnd hr' hr hsrc
    subst hEq; rw [hst]; intro _ _ _ h; cases h
  · have hEq := mem_eq_of_map_nodup hnd hr' hr hsrc
    subst hEq; rw [hst]; intro _ _ _ h; cases h

theorem sm1StepMono_trans {a b c : List SM1Record}
    (_h1 : sm1StepMono a b) (h2 : sm1StepMono b c)
    (hpres : ∀ r ∈ a,
      ((∃ pb trig, r.state = .deferredExpired pb trig) →
        ∃ r' ∈ b, r'.source = r.source ∧ (∃ pb' trig', r'.state = .deferredExpired pb' trig')) ∧
      ((∃ pf fals, r.state = .eliminationFalsified pf fals) →
        ∃ r' ∈ b, r'.source = r.source ∧ (∃ pf' fals', r'.state = .eliminationFalsified pf' fals'))) :
    sm1StepMono a c := by
  refine ⟨fun r hr pb trig hst r'' hr'' hsrc => ?_, fun r hr pf fals hst r'' hr'' hsrc => ?_⟩
  · obtain ⟨r', hr', hsr', pb', trig', hst'⟩ := (hpres r hr).1 ⟨pb, trig, hst⟩
    exact h2.1 r' hr' pb' trig' hst' r'' hr'' (hsrc.trans hsr'.symm)
  · obtain ⟨r', hr', hsr', pf', fals', hst'⟩ := (hpres r hr).2 ⟨pf, fals, hst⟩
    exact h2.2 r' hr' pf' fals' hst' r'' hr'' (hsrc.trans hsr'.symm)

theorem sm1StepMono_of_expStep {ledger : RepoLedger} {sm1s sm1s' : List SM1Record}
    (hnd : (sm1s.map (·.source)).Nodup) (hexp : sm1ExpStep ledger sm1s sm1s') :
    sm1StepMono sm1s sm1s' := by
  refine ⟨fun r hr pb trig hst r' hr' hsrc b' c' o' hdef => ?_,
          fun r hr pf fals hst r' hr' hsrc b' c' o' hdef => ?_⟩
  · rcases hexp.2.2 r' hr' with hin | ⟨_, _, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
    · have := mem_eq_of_map_nodup hnd hin hr hsrc; subst this; rw [hst] at hdef; cases hdef
    · rw [he] at hdef; cases hdef
    · rw [he] at hdef; cases hdef
  · rcases hexp.2.2 r' hr' with hin | ⟨_, _, _, _, _, _, _, (⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)⟩
    · have := mem_eq_of_map_nodup hnd hin hr hsrc; subst this; rw [hst] at hdef; cases hdef
    · rw [he] at hdef; cases hdef
    · rw [he] at hdef; cases hdef

theorem sm1ExpStep_refl (ledger : RepoLedger) (sm1s : List SM1Record)
    (hnd : (sm1s.map (·.source)).Nodup) : sm1ExpStep ledger sm1s sm1s :=
  ⟨hnd, fun r hr => ⟨r, hr, rfl⟩, fun _ hr => .inl hr⟩

theorem sm1ExpStep_trans {ledger : RepoLedger} {a b c : List SM1Record}
    (h1 : sm1ExpStep ledger a b) (h2 : sm1ExpStep ledger b c) :
    sm1ExpStep ledger a c := by
  refine ⟨h2.1, ?_, ?_⟩
  · intro r hr
    obtain ⟨r1, hr1, hsr1⟩ := h1.2.1 r hr
    obtain ⟨r2, hr2, hsr2⟩ := h2.2.1 r1 hr1
    exact ⟨r2, hr2, hsr2.trans hsr1⟩
  · intro r2 hr2
    rcases h2.2.2 r2 hr2 with hInB | ⟨r1, hr1, hsr2, hso2, hrc2, hwm2, hct2, hst2⟩
    · exact h1.2.2 r2 hInB
    · rcases h1.2.2 r1 hr1 with hInA | ⟨r0, hr0, hsr1, hso1, hrc1, hwm1, hct1, _⟩
      · exact .inr ⟨r1, hInA, hsr2, hso2, hrc2, hwm2, hct2, hst2⟩
      · exact .inr ⟨r0, hr0, hsr2.trans hsr1, hso2.trans hso1, hrc2.trans hrc1, hwm2.trans hwm1, hct2.trans hct1, hst2⟩

theorem sm1ExpStep_upsert_expired {ledger : RepoLedger} {sm1s : List SM1Record} {r : SM1Record}
    (hnd : (sm1s.map (·.source)).Nodup) (hr : r ∈ sm1s)
    (bounds : NonEmptyList DeferralBound) (trig : DeferralExpiryTrigger)
    (htrig : triggerOccInLedger ledger trig) :
    sm1ExpStep ledger sm1s (upsertSM1 sm1s { r with state := .deferredExpired bounds trig }) := by
  refine ⟨upsertSM1_sources_nodup hnd, ?_, ?_⟩
  · intro x hx
    by_cases hxs : x.source = r.source
    · exact ⟨{ r with state := .deferredExpired bounds trig }, self_mem_upsertSM1 _ _, hxs.symm⟩
    · exact ⟨x, upsertSM1_preserves_other hx hxs, rfl⟩
  · intro x hx
    rcases mem_upsertSM1_iff x hx with rfl | ⟨hx', _⟩
    · exact .inr ⟨r, hr, rfl, rfl, rfl, rfl, rfl, .inl ⟨bounds, trig, rfl, htrig⟩⟩
    · exact .inl hx'

theorem sm1ExpStep_upsert_falsified {ledger : RepoLedger} {sm1s : List SM1Record} {r : SM1Record}
    (hnd : (sm1s.map (·.source)).Nodup) (hr : r ∈ sm1s)
    (forms : NonEmptyList EliminationForm) (occ : OccurrenceKey) (hocc : occInLedger ledger occ) :
    sm1ExpStep ledger sm1s (upsertSM1 sm1s { r with state := .eliminationFalsified forms occ }) := by
  refine ⟨upsertSM1_sources_nodup hnd, ?_, ?_⟩
  · intro x hx
    by_cases hxs : x.source = r.source
    · exact ⟨{ r with state := .eliminationFalsified forms occ }, self_mem_upsertSM1 _ _, hxs.symm⟩
    · exact ⟨x, upsertSM1_preserves_other hx hxs, rfl⟩
  · intro x hx
    rcases mem_upsertSM1_iff x hx with rfl | ⟨hx', _⟩
    · exact .inr ⟨r, hr, rfl, rfl, rfl, rfl, rfl, .inr ⟨forms, occ, rfl, hocc⟩⟩
    · exact .inl hx'

theorem cmdsAgentSafe_nil (s' : KernelState) : cmdsAgentSafe s' [] := by
  intro _ h; cases h

theorem cmdsPublishSafe_nil (s' : KernelState) : cmdsPublishSafe s' [] := by
  intro _ h; simp at h

theorem cmdsPushSafe_nil (s' : KernelState) : cmdsPushSafe s' [] := by
  intro _ _ h; cases h

theorem coreInv_init (ownership : RepoOwnership) : CoreInv ownership (init ownership) where
  repoEq := rfl
  ownershipEq := rfl
  branchNamesNodup := by simp [init]
  runIdsNodup := by simp [init]
  nonTerminalChangesNodup := by simp [init]
  changeAuthorKeysNodup := by simp [init]
  sm1SourcesNodup := by simp [init]
  defectIdsNodup := by simp [init]
  sm1Valid := by simp [init]
  ejectedDefectsValid := by simp [init]
  branchRunsValid := by simp [init]
  escapesValid := by simp [init]
  pendingAgentSafe := by simp [init]
  prePushSafe := by simp [init]
  recheckWF := by simp [init]
  defectChangesInSeen := by simp [init]
  sm1SeenNodup := by simp [init]
  branchChangesNodup := by simp [init]
  settledSeqLe := by simp [init]
  pendingMetaValid := by simp [init]
  custodyValid := by simp [init]
  escapesOccInLedger := by simp [init]

theorem validateOccurrenceInLedgerAuthors_of_occInLedger {ledger : RepoLedger} {occ : OccurrenceKey}
    {ctx : String} (h : occInLedger ledger occ) :
    validateOccurrenceInLedgerAuthors ledger occ ctx = .ok () := by
  unfold validateOccurrenceInLedgerAuthors
  apply allExcept_ok_of_forall
  intro cid hcid
  simp only [h cid hcid, ↓reduceIte]

theorem validateSnapshotDefect_of_valid {ledger : RepoLedger} {extra : List ChangeRecord}
    {d : ChangeDefect} (hd : defectValid ledger extra d) :
    validateSnapshotDefect ledger extra d = .ok () := by
  obtain ⟨hrepo, hsm1, hocc, hinst, hsys⟩ := hd
  unfold validateSnapshotDefect
  have hr1 : (d.source.repo != ledger.repo) = false := by simp [hrepo]
  simp only [hr1, Bool.false_eq_true, ↓reduceIte]
  cases hfind : ledger.sm1.find? (fun r => r.source == d.source) with
  | none =>
    obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp hsm1
    exact absurd hsr (List.find?_eq_none.mp hfind r hr)
  | some sm1Rec =>
    dsimp only
    rw [validateOccurrenceInLedgerAuthors_of_occInLedger hocc]
    dsimp only
    have hTail : (match d.systemicClosure with
        | none => Except.ok ()
        | some sc =>
          if sc.source != d.source then
            Except.error (RehydrationError.invalidSnapshotState "systemic closure source mismatch in snapshot")
          else if sm1Rec.state == SM1State.defectDetected then
            Except.error (RehydrationError.invalidSnapshotState
              s!"defect {d.defectId.value} carries systemicClosure while SM1 state is defectDetected in snapshot")
          else
            match sc with
            | .eliminatedUpstream _ _ certifiedBy _ =>
              validateSnapshotAuthority ledger.ownership certifiedBy false
                (lookupLedgerAuthors ledger d.attributedChanges extra) true
                "systemicClosure.eliminatedUpstream.certifiedBy"
            | .deferredWithinBounds _ _ certifiedBy =>
              validateSnapshotAuthority ledger.ownership certifiedBy false
                (lookupLedgerAuthors ledger d.attributedChanges extra) false
                "systemicClosure.deferredWithinBounds.certifiedBy"
            | .ownerAcceptedRisk _ acceptedBy _ =>
              validateSnapshotAuthority ledger.ownership acceptedBy true
                (lookupLedgerAuthors ledger d.attributedChanges extra) false
                "systemicClosure.ownerAcceptedRisk.acceptedBy") = .ok () := by
      cases hsc : d.systemicClosure with
      | none => rfl
      | some sc =>
        obtain ⟨hsrc, hndet, hscAuth⟩ := hsys sc hsc
        have h1 : (sc.source != d.source) = false := by simp [hsrc]
        have h2 : (sm1Rec.state == .defectDetected) = false := by
          have hne := hndet sm1Rec hfind
          cases hst : sm1Rec.state <;> simp [hst] at hne ⊢
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        cases sc with
        | eliminatedUpstream _ _ _ _ => exact hscAuth
        | deferredWithinBounds _ _ _ => exact hscAuth
        | ownerAcceptedRisk _ _ _ => exact hscAuth
    cases hic : d.instanceClosure with
    | none => exact hTail
    | some ic =>
      cases ic with
      | fixedBeforeLanding => exact hTail
      | scopedShippedException r app rat attr =>
        obtain ⟨hrr, hcov, hattrOcc, hauth⟩ := hinst r app rat attr hic
        have h1 : (r != ledger.repo) = false := by simp [hrr]
        have h2 : (!d.attributedChanges.changes.all (fun c => attr.contains c)) = false := by simp [hcov]
        dsimp only
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        rw [validateOccurrenceInLedgerAuthors_of_occInLedger hattrOcc]
        dsimp only
        rw [hauth]
        exact hTail

theorem triggerOccInLedger_mono {l1 l2 : RepoLedger} {trig : DeferralExpiryTrigger}
    (hsub : ∀ cid, l1.changeAuthors.any (fun p => p.1 == cid) = true →
      l2.changeAuthors.any (fun p => p.1 == cid) = true)
    (h : triggerOccInLedger l1 trig) : triggerOccInLedger l2 trig := by
  cases trig with
  | recurrenceOnDistinctChange occ => exact fun cid hcid => hsub cid (h cid hcid)
  | repairIntroducedDefect occ => exact fun cid hcid => hsub cid (h cid hcid)
  | chronicChurnBreach _ _ => trivial

theorem eraseDups_append_sub {α : Type} [BEq α] [LawfulBEq α] {xs1 xs2 ys1 ys2 : List α}
    (hx : ∀ a, a ∈ xs2 → a ∈ xs1) (hy : ∀ a, a ∈ ys2 → a ∈ ys1) :
    ∀ a, a ∈ (xs2 ++ ys2).eraseDups → a ∈ (xs1 ++ ys1).eraseDups := by
  intro a ha
  rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
  rcases ha with h1 | h2
  · exact .inl (hx a h1)
  · exact .inr (hy a h2)

theorem eraseDups_cons_sub {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs1 xs2 : List α}
    (hx : ∀ a, a ∈ xs2 → a ∈ xs1) :
    ∀ a, a ∈ (x :: xs2).eraseDups → a ∈ (x :: xs1).eraseDups := by
  intro a ha
  rw [mem_eraseDups_iff, List.mem_cons] at ha ⊢
  rcases ha with rfl | h1
  · exact .inl rfl
  · exact .inr (hx a h1)

theorem stagedProposalAuthors_sub {s1 s2 : KernelState} {br1 br2 : BranchRunState}
    {d1 d2 : ChangeDefect} {p : PersistedClosureProposal}
    (hElim : ∀ a, a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s2) s2.ledger d2.source →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger d1.source)
    (hLla : ∀ a, a ∈ lookupLedgerAuthors s2.ledger d2.attributedChanges (br2.changes ++ br2.ejectedChanges) →
      a ∈ lookupLedgerAuthors s1.ledger d1.attributedChanges (br1.changes ++ br1.ejectedChanges)) :
    ∀ a, a ∈ stagedProposalAuthors s2 br2 d2 p → a ∈ stagedProposalAuthors s1 br1 d1 p := by
  have hBase : ∀ a, a ∈ (if stagedProposalSourceWide p then
      (eliminationAuthorsForSourceInSnapshot (takeSnapshot s2) s2.ledger d2.source ++
        lookupLedgerAuthors s2.ledger d2.attributedChanges (br2.changes ++ br2.ejectedChanges)).eraseDups
      else lookupLedgerAuthors s2.ledger d2.attributedChanges (br2.changes ++ br2.ejectedChanges)) →
      a ∈ (if stagedProposalSourceWide p then
      (eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger d1.source ++
        lookupLedgerAuthors s1.ledger d1.attributedChanges (br1.changes ++ br1.ejectedChanges)).eraseDups
      else lookupLedgerAuthors s1.ledger d1.attributedChanges (br1.changes ++ br1.ejectedChanges)) := by
    cases hsw : stagedProposalSourceWide p with
    | false => exact hLla
    | true => exact eraseDups_append_sub hElim hLla
  unfold stagedProposalAuthors
  cases p.fixerActor with
  | none => exact hBase
  | some fx => exact eraseDups_cons_sub hBase

theorem not_mem_settled_of_seq_gt {s : KernelState} {br : BranchRunState} {k : IdempotencyKey}
    (hLe : ∀ x ∈ br.settledEffects, x.seqNo ≤ s.seqNo)
    (hGt : k.seqNo = s.seqNo + 1) :
    br.settledEffects.contains k = false := by
  rw [list_contains_eq_false_iff]
  intro hmem
  have := hLe k hmem
  omega

private theorem dropWhile_idem {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.dropWhile p).dropWhile p = xs.dropWhile p
  | [] => rfl
  | x :: rest => by
    simp only [List.dropWhile_cons]
    cases h : p x with
    | true => exact dropWhile_idem p rest
    | false => simp [h]

private theorem dropWhile_append_of_false {α : Type} (p : α → Bool) (a : α) (ha : p a = false) :
    ∀ (xs : List α), (xs ++ [a]).dropWhile p = xs.dropWhile p ++ [a]
  | [] => by simp [ha]
  | x :: rest => by
    simp only [List.cons_append, List.dropWhile_cons]
    cases h : p x with
    | true => exact dropWhile_append_of_false p a ha rest
    | false => rfl

private theorem mem_of_mem_dropWhile_aux {α : Type} {p : α → Bool} {a : α} :
    ∀ {xs : List α}, a ∈ xs.dropWhile p → a ∈ xs
  | [], h => h
  | x :: rest, h => by
    simp only [List.dropWhile_cons] at h
    cases hx : p x with
    | true =>
      simp only [hx] at h
      exact List.mem_cons_of_mem x (mem_of_mem_dropWhile_aux h)
    | false =>
      simp only [hx] at h
      exact h

private theorem dropWhile_reverse_dropWhile_head {α : Type} (p : α → Bool) (xs : List α) :
    ((xs.dropWhile p).reverse.dropWhile p).reverse.dropWhile p =
    ((xs.dropWhile p).reverse.dropWhile p).reverse := by
  have h1 : ∀ (ys : List α), (∀ a, ys.head? = some a → p a = false) →
      (ys.reverse.dropWhile p).reverse.dropWhile p = (ys.reverse.dropWhile p).reverse := by
    intro ys hhead
    cases ys with
    | nil => rfl
    | cons a rest =>
      have ha : p a = false := hhead a rfl
      simp only [List.reverse_cons]
      rw [dropWhile_append_of_false p a ha rest.reverse]
      simp [List.reverse_append, ha]
  apply h1 (xs.dropWhile p)
  intro a ha
  induction xs with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.dropWhile_cons] at ha
    cases hx : p x with
    | true =>
      simp only [hx] at ha
      exact ih ha
    | false =>
      simp only [hx] at ha
      cases ha
      exact hx

theorem trimStr_idem (s : String) : trimStr (trimStr s) = trimStr s := by
  unfold trimStr
  dsimp only
  rw [String.toList_ofList, dropWhile_reverse_dropWhile_head isUnicodeWhitespace s.toList,
    List.reverse_reverse, dropWhile_idem]

theorem mem_trimStr_toList {s : String} {c : Char} (h : c ∈ (trimStr s).toList) : c ∈ s.toList := by
  unfold trimStr at h
  simp only [String.toList_ofList] at h
  have h1 : c ∈ (s.toList.dropWhile isUnicodeWhitespace).reverse.dropWhile isUnicodeWhitespace :=
    List.mem_reverse.mp h
  have h2 : c ∈ (s.toList.dropWhile isUnicodeWhitespace).reverse := mem_of_mem_dropWhile_aux h1
  exact mem_of_mem_dropWhile_aux (List.mem_reverse.mp h2)

theorem validateWorktreeId_valid {wtId trimmed : String}
    (h : validateWorktreeId wtId = .ok trimmed) :
    (trimStr trimmed).isEmpty = false ∧ hasForbiddenControl trimmed false = false := by
  unfold validateWorktreeId at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      rename_i hne hfc
      have hne' : (trimStr wtId).isEmpty = false := by simpa using hne
      have hfc' : hasForbiddenControl wtId false = false := by simpa using hfc
      refine ⟨by rw [trimStr_idem]; exact hne', ?_⟩
      cases h2 : hasForbiddenControl (trimStr wtId) false with
      | false => rfl
      | true =>
        unfold hasForbiddenControl at h2 hfc'
        obtain ⟨c, hcIn, hcBad⟩ := List.any_eq_true.mp h2
        have hBadOrig : (wtId.toList.any fun c =>
            if false && (c == '\n' || c == '\r' || c == '\t') then false else isControlChar c) = true :=
          List.any_eq_true.mpr ⟨c, mem_trimStr_toList hcIn, hcBad⟩
        rw [hfc'] at hBadOrig; cases hBadOrig

theorem validateSnapshotCustody_updateCustodyHead {cust : Option WorktreeCustodyState}
    {sub cur : CommitSha} {cl : WorktreeCleanliness}
    (h : validateSnapshotCustody cust = .ok ()) :
    validateSnapshotCustody (updateCustodyHead cust sub cur cl) = .ok () := by
  cases cust with
  | none => rfl
  | some c =>
    cases c <;> exact h

theorem validateSnapshotCustody_degradeCustodyCleanliness {cust : Option WorktreeCustodyState}
    {sub : CommitSha}
    (h : validateSnapshotCustody cust = .ok ()) :
    validateSnapshotCustody (degradeCustodyCleanliness cust sub) = .ok () := by
  cases cust with
  | none => rfl
  | some c =>
    cases c <;> exact h

theorem isCleanPipelineCustody_degradeCustodyCleanliness
    (cust : Option WorktreeCustodyState) (sub : CommitSha) :
    isCleanPipelineCustody (degradeCustodyCleanliness cust sub) = false := by
  cases cust with
  | none => rfl
  | some c => cases c <;> rfl

theorem pendingEffect_afterResweep_command_eq
    {tag : EffectTag} {cmd : EffectCommand}
    {parkedHead targetHead : CommitSha} {rem : List CheckStep} {repairStep : CheckStep}
    (h : validatePendingEffectCompatibility tag cmd (.afterResweepWorktree parkedHead targetHead rem repairStep) = .ok ()) :
    ∃ rid repo branch ph nh, cmd = .prepareResweepWorktree rid repo branch ph nh := by
  cases cmd with
  | prepareResweepWorktree _ _ _ _ _ => exact ⟨_, _, _, _, _, rfl⟩
  | runTrustedCommand _ st _ => cases tag <;> cases st <;> cases h
  | _ => cases tag <;> cases h

theorem validateSnapshotCustody_restorePipeline {cust : Option WorktreeCustodyState}
    {sub cur : CommitSha}
    (h : validateSnapshotCustody cust = .ok ()) :
    validateSnapshotCustody (restorePipelineCustodyFromPush cust sub cur) = .ok () := by
  cases cust with
  | none => rfl
  | some c =>
    cases c <;> exact h

theorem validateSnapshotSM1Record_of_valid {s : KernelState} {r : SM1Record}
    (hr : sm1RecordValid s r) (hnd : r.seenOccurrences.toList.Nodup) :
    validateSnapshotSM1Record (takeSnapshot s) s.ledger r = .ok () := by
  obtain ⟨hrepo, hseen, hst, hwm⟩ := hr
  unfold validateSnapshotSM1Record
  have hr1 : (r.source.repo != s.ledger.repo) = false := by simp [hrepo]
  have hndB : (r.seenOccurrences.toList.eraseDups.length != r.seenOccurrences.toList.length) = false := by
    simp [(eraseDups_length_eq_iff_nodup _).mpr hnd]
  simp only [hr1, hndB, Bool.false_eq_true, ↓reduceIte]
  have hSeenOk : allExcept (fun occ => validateOccurrenceInLedgerAuthors s.ledger occ "sm1.seenOccurrences")
      r.seenOccurrences.toList = .ok () :=
    allExcept_ok_of_forall (fun occ hocc => validateOccurrenceInLedgerAuthors_of_occInLedger (hseen occ hocc))
  rw [hSeenOk]
  dsimp only
  have hWmOk : (match r.watermark with
      | none => Except.ok ()
      | some wm =>
        if wm.source != r.source then
          Except.error (RehydrationError.invalidSnapshotState "watermark source mismatch in snapshot")
        else if wm.acknowledgedCount > r.totalDistinctOccurrences then
          Except.error (RehydrationError.invalidSnapshotState "watermark acknowledgedCount exceeds seen occurrences")
        else
          let wmAuthors :=
            (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) ++
              defectsAuthorsForSource (takeSnapshot s) s.ledger r.source fun d =>
                match d.systemicClosure with
                | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
                | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
                | _ => false).eraseDups
          validateSnapshotAuthority s.ledger.ownership wm.acknowledgedBy true wmAuthors false
            "sm1.watermark.acknowledgedBy") = .ok () := by
    cases hw : r.watermark with
    | none => rfl
    | some wm =>
      obtain ⟨hws, hwc, hwa⟩ := hwm wm hw
      have h1 : (wm.source != r.source) = false := by simp [hws]
      have h2 : ¬ (wm.acknowledgedCount > r.totalDistinctOccurrences) := Nat.not_lt.mpr hwc
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact hwa
  cases hstate : r.state with
  | defectDetected => exact hWmOk
  | deferredExpired _ trig =>
    rw [hstate] at hst
    cases trig with
    | recurrenceOnDistinctChange occ =>
      dsimp only
      rw [validateOccurrenceInLedgerAuthors_of_occInLedger hst]
      exact hWmOk
    | repairIntroducedDefect occ =>
      dsimp only
      rw [validateOccurrenceInLedgerAuthors_of_occInLedger hst]
      exact hWmOk
    | chronicChurnBreach _ _ => exact hWmOk
  | eliminationFalsified _ focc =>
    rw [hstate] at hst
    dsimp only
    rw [validateOccurrenceInLedgerAuthors_of_occInLedger hst]
    exact hWmOk
  | eliminatedUpstream _ _ _ =>
    rw [hstate] at hst
    dsimp only
    erw [hst]
    exact hWmOk
  | deferredActive _ _ oocc =>
    rw [hstate] at hst
    obtain ⟨hseenEq, hrep0, hchF, hauth⟩ := hst
    dsimp only
    have hb1 : (r.seenOccurrences.toList != [oocc]) = false := by simp [hseenEq]
    have hb2 : decide (r.repairIntroducedCount > 0) = false := by simp [hrep0]
    simp only [hb1, hb2, hchF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    erw [hauth]
    exact hWmOk
  | ownerAcceptedRisk _ _ =>
    rw [hstate] at hst
    dsimp only
    erw [hst]
    exact hWmOk
  | reopenedByOwner _ _ _ =>
    rw [hstate] at hst
    dsimp only
    erw [hst.1]
    dsimp only
    erw [hst.2]
    exact hWmOk

theorem validateSnapshotBranchRun_of_valid {s : KernelState} {br : BranchRunState}
    (hbr : branchRunValid s br)
    (hchNd : ((br.changes ++ br.ejectedChanges).map (·.changeId)).Nodup)
    (hsetLe : ∀ k ∈ br.settledEffects, k.seqNo ≤ s.seqNo)
    (hpendM : ∀ p tgt, br.phase = .awaitingEffect p tgt → pendingMetaFor s br p tgt)
    (hcust : validateSnapshotCustody br.custody = .ok ()) :
    validateSnapshotBranchRun (takeSnapshot s) s.ledger br = .ok () := by
  obtain ⟨hChNe, _, hpol, hch, hdefs, hset, hpend, hstg, hov, hclosed, hphc⟩ := hbr
  unfold validateSnapshotBranchRun
  have hChEmp : br.changes.isEmpty = false := by
    cases h : br.changes with
    | nil => exact absurd h hChNe
    | cons _ _ => rfl
  simp only [hChEmp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i he
    cases hp : br.policy with
    | none => simp [hp] at he
    | some pol =>
      obtain ⟨h1, h2⟩ := hpol pol hp
      simp [hp, h1, h2] at he
  have hChNdB : (((br.changes ++ br.ejectedChanges).map (·.changeId)).eraseDups.length !=
      ((br.changes ++ br.ejectedChanges).map (·.changeId)).length) = false := by
    rw [(eraseDups_length_eq_iff_nodup _).mpr hchNd]; simp
  simp only [hChNdB, Bool.false_eq_true, ↓reduceIte]
  have hChOk : allExcept (validateSnapshotChangeRecord s.ledger) (br.changes ++ br.ejectedChanges) = .ok () := by
    apply allExcept_ok_of_forall
    intro c hc
    obtain ⟨hcr, rec, hfind, hmem⟩ := hch c hc
    unfold validateSnapshotChangeRecord
    have h1 : (c.repo != s.ledger.repo) = false := by simp [hcr]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, hfind]
    apply allExcept_ok_of_forall
    intro a ha
    simp only [hmem a ha, ↓reduceIte]
  rw [hChOk]; dsimp only
  have hDefOk : allExcept (validateSnapshotBranchDefect s.ledger br (br.changes ++ br.ejectedChanges)) br.defects = .ok () := by
    apply allExcept_ok_of_forall
    intro d hd
    obtain ⟨hsw, hdv⟩ := hdefs d hd
    unfold validateSnapshotBranchDefect
    have hSwOk : allExcept (fun cid => if br.sweptChanges.contains cid then Except.ok () else
        Except.error (RehydrationError.invalidSnapshotState
          s!"defect {d.defectId.value} attributed to unswept change {cid.value} in snapshot"))
        d.attributedChanges.changes.toList = .ok () :=
      allExcept_ok_of_forall (fun cid hcid => by simp only [hsw cid hcid, ↓reduceIte])
    rw [hSwOk]
    exact validateSnapshotDefect_of_valid hdv
  rw [hDefOk]; dsimp only
  have hSetOk : allExcept (fun k => if k.repo != s.ledger.repo then
      Except.error (RehydrationError.crossRepoEntry s.ledger.repo k.repo)
      else if k.runId != br.runId then
        Except.error (RehydrationError.invalidSnapshotState "settledEffect runId mismatch in snapshot")
      else if k.seqNo > (takeSnapshot s).state.seqNo then
        Except.error (RehydrationError.nonMonotonicSequence (takeSnapshot s).state.seqNo k.seqNo)
      else Except.ok ()) br.settledEffects = .ok () := by
    apply allExcept_ok_of_forall
    intro k hk
    obtain ⟨hkr, hki⟩ := hset k hk
    have hkle : ¬ (k.seqNo > s.seqNo) := Nat.not_lt.mpr (hsetLe k hk)
    have h1 : (k.repo != s.ledger.repo) = false := by simp [hkr]
    have h2 : (k.runId != br.runId) = false := by simp [hki]
    simp only [takeSnapshot, h1, h2, hkle, Bool.false_eq_true, ↓reduceIte]
  rw [hSetOk]; dsimp only
  split
  · rename_i he
    cases hph : br.phase with
    | awaitingEffect p tgt =>
      obtain ⟨hpr, hpi, hvu⟩ := hpend p tgt hph
      obtain ⟨hple, hpNotSet, hpCmd, hpCompat, hpVuMeta⟩ := hpendM p tgt hph
      have h1 : (p.idempotencyKey.repo != s.ledger.repo) = false := by simp [hpr]
      have h2 : (p.idempotencyKey.runId != br.runId) = false := by simp [hpi]
      have h3 : ¬ (p.idempotencyKey.seqNo > s.seqNo) := Nat.not_lt.mpr hple
      simp only [hph, takeSnapshot, h1, h2, h3, hpNotSet, hpCmd, hpCompat, Bool.false_eq_true, ↓reduceIte] at he
      cases tgt with
      | afterVerifyUpstreamCommit src forms landedSha certRec churnAck hSha rem =>
        obtain ⟨hsRepo, hsSm1⟩ := hpVuMeta src forms landedSha certRec churnAck hSha rem rfl
        have hsr : (src.repo != s.ledger.repo) = false := by simp [hsRepo]
        have hv := hvu src forms landedSha certRec churnAck hSha rem rfl
        simp only [hsr, hsSm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
        erw [hv] at he; cases he
      | _ => cases he
    | _ => simp [hph] at he
  split
  · rename_i he
    cases hst : br.stagedClosures with
    | nil => simp [hst] at he
    | cons p0 rest =>
      have hne : br.stagedClosures ≠ [] := by rw [hst]; simp
      obtain ⟨hallow, hnd, hall⟩ := hstg hne
      have he1 : br.stagedClosures.isEmpty = false := by rw [hst]; rfl
      have he2 : (!allowStagedClosuresInPhase br.phase) = false := by simp [hallow]
      have he3 : ((br.stagedClosures.map (·.defectId)).eraseDups.length != (br.stagedClosures.map (·.defectId)).length) = false := by
        simp [(eraseDups_length_eq_iff_nodup _).mpr hnd]
      have hallOk : allExcept (validateSnapshotStagedProposal (takeSnapshot s) s.ledger br (br.changes ++ br.ejectedChanges))
          br.stagedClosures = .ok () := by
        apply allExcept_ok_of_forall
        intro p hp
        obtain ⟨d, hfind, hauth⟩ := hall p hp
        unfold validateSnapshotStagedProposal
        rw [hfind]
        exact hauth
      simp only [he1, he2, he3, Bool.false_eq_true, ↓reduceIte, hallOk] at he
      cases he
  have hOvB : (br.passedWithOverride != hasBranchRunOverride br) = false := by simp [hov]
  simp only [hOvB, Bool.false_eq_true, ↓reduceIte, hcust]
  unfold validateSnapshotPhaseConsistency
  dsimp only
  split
  · rename_i he
    by_cases hreq : requiresClosedDefectsForPhase br.phase = true
    · obtain ⟨hstNil, hallD⟩ := hclosed hreq
      have hallOk : allExcept (fun d => if !d.isClosed then
          Except.error (RehydrationError.invalidSnapshotState s!"unclosed defect {d.defectId.value} forbidden in publish/CI/terminal phase")
        else
          match s.ledger.sm1.find? (fun r => r.source == d.source) with
          | none => Except.error (RehydrationError.invalidSnapshotState s!"missing SM1 record for {d.source.render} in publish/CI/terminal phase")
          | some sm1Rec =>
            if sm1Rec.state == .defectDetected then
              Except.error (RehydrationError.invalidSnapshotState
                s!"closed defect {d.defectId.value} incompatible with SM1 defectDetected state in publish/CI/terminal phase")
            else Except.ok ()) br.defects = .ok () := by
        apply allExcept_ok_of_forall
        intro d hd
        obtain ⟨hcl, hsm⟩ := hallD d hd
        simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hfind : s.ledger.sm1.find? (fun r => r.source == d.source) with
        | none =>
          obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp hsm
          exact absurd hsr (List.find?_eq_none.mp hfind r hr)
        | some sm1Rec =>
          have hndet : sm1Rec.state ≠ .defectDetected := by
            unfold ChangeDefect.isClosed at hcl
            cases hsc : d.systemicClosure with
            | none => simp [hsc] at hcl
            | some sc => exact ((hdefs d hd).2.2.2.2.2 sc hsc).2.1 sm1Rec hfind
          have hb : (sm1Rec.state == .defectDetected) = false := by
            cases hst : sm1Rec.state <;> simp [hst] at hndet ⊢
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simp only [hreq, hstNil, Bool.not_true, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at he
      erw [hallOk] at he; cases he
    · simp only [hreq, Bool.not_false, ↓reduceIte] at he; cases he
  obtain ⟨hNoSurf, hTerm⟩ := hphc
  cases hph : br.phase with
  | parkedForOwner rs tgt =>
    cases tgt with
    | clearVerifyNoSurface h rem =>
      have hl := hNoSurf rs h rem hph
      simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    | resumeCleanup termPh =>
      rw [hph] at hTerm
      cases termPh with
      | cleanPass _ _ =>
        obtain ⟨hdn, hovf⟩ := hTerm
        simp only [hdn, hovf, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      | passedWithClosure _ _ pOv =>
        obtain ⟨hne, heq⟩ := hTerm
        have hb : (br.defects.isEmpty && !hasBranchRunOverride br) = false := by
          rcases hne with hdn | hovt
          · cases hdl : br.defects with
            | nil => exact absurd hdl hdn
            | cons _ _ => rfl
          · simp [hovt]
        have heqB : (pOv != hasBranchRunOverride br) = false := by simp [heq]
        simp only [hb, heqB, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      | _ => rfl
    | _ => rfl
  | cleanPass _ _ =>
    rw [hph] at hTerm
    obtain ⟨hdn, hovf⟩ := hTerm
    simp only [hdn, hovf, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  | awaitingEffect _ tgt =>
    cases tgt with
    | afterCleanup termPh =>
      rw [hph] at hTerm
      cases termPh with
      | cleanPass _ _ =>
        obtain ⟨hdn, hovf⟩ := hTerm
        simp only [hdn, hovf, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      | passedWithClosure _ _ pOv =>
        obtain ⟨hne, heq⟩ := hTerm
        have hb : (br.defects.isEmpty && !hasBranchRunOverride br) = false := by
          rcases hne with hdn | hovt
          · cases hdl : br.defects with
            | nil => exact absurd hdl hdn
            | cons _ _ => rfl
          · simp [hovt]
        have heqB : (pOv != hasBranchRunOverride br) = false := by simp [heq]
        simp only [hb, heqB, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      | _ => rfl
    | _ => rfl
  | passedWithClosure _ _ pOv =>
    rw [hph] at hTerm
    obtain ⟨hne, heq⟩ := hTerm
    have hb : (br.defects.isEmpty && !hasBranchRunOverride br) = false := by
      rcases hne with hdn | hovt
      · cases hdl : br.defects with
        | nil => exact absurd hdl hdn
        | cons _ _ => rfl
      · simp [hovt]
    have heqB : (pOv != hasBranchRunOverride br) = false := by simp [heq]
    simp only [hb, heqB, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

theorem validatePersistedSnapshot_of_coreInv {ownership : RepoOwnership} {s : KernelState}
    (h : CoreInv ownership s) :
    validatePersistedSnapshot ownership (takeSnapshot s) = .ok (takeSnapshot s) := by
  unfold validatePersistedSnapshot
  have h1 : ((takeSnapshot s).schemaVersion != currentSchemaVersion) = false := by
    simp [takeSnapshot]
  have h2 : ((takeSnapshot s).repo != ownership.repo) = false := by
    simp [takeSnapshot, h.repoEq]
  have h3 : (s.ledger.repo != ownership.repo) = false := by simp [h.repoEq]
  have h4 : (s.ledger.ownership != ownership) = false := by simp [h.ownershipEq]
  have h5 : (s.seqNo != (takeSnapshot s).snapshotSeq) = false := by simp [takeSnapshot]
  have h6 : ((s.branchRuns.map (·.branch.branch)).eraseDups.length != (s.branchRuns.map (·.branch.branch)).length) = false := by
    simp [(eraseDups_length_eq_iff_nodup _).mpr h.branchNamesNodup]
  have h7 : ((s.branchRuns.map (·.runId)).eraseDups.length != (s.branchRuns.map (·.runId)).length) = false := by
    simp [(eraseDups_length_eq_iff_nodup _).mpr h.runIdsNodup]
  have h8 : (((s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap fun br => br.changes.map (·.changeId)).eraseDups.length !=
      ((s.branchRuns.filter fun br => !br.phase.isTerminal).flatMap fun br => br.changes.map (·.changeId)).length) = false := by
    simp [(eraseDups_length_eq_iff_nodup _).mpr h.nonTerminalChangesNodup]
  have h9 : ((s.ledger.changeAuthors.map (·.1)).eraseDups.length != (s.ledger.changeAuthors.map (·.1)).length) = false := by
    simp [(eraseDups_length_eq_iff_nodup _).mpr h.changeAuthorKeysNodup]
  have h10 : ((s.ledger.sm1.map (·.source)).eraseDups.length != (s.ledger.sm1.map (·.source)).length) = false := by
    simp [(eraseDups_length_eq_iff_nodup _).mpr h.sm1SourcesNodup]
  have h11 : (((s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)).map (·.defectId)).eraseDups.length !=
      ((s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects)).map (·.defectId)).length) = false := by
    rw [(eraseDups_length_eq_iff_nodup _).mpr h.defectIdsNodup]; simp
  have hSM1Ok : allExcept (validateSnapshotSM1Record (takeSnapshot s) s.ledger) s.ledger.sm1 = .ok () :=
    allExcept_ok_of_forall (fun r hr => validateSnapshotSM1Record_of_valid (h.sm1Valid r hr) (h.sm1SeenNodup r hr))
  have hEjOk : allExcept (validateSnapshotDefect s.ledger []) s.ledger.ejectedDefects = .ok () :=
    allExcept_ok_of_forall (fun d hd => validateSnapshotDefect_of_valid (h.ejectedDefectsValid d hd))
  have hBrOk : allExcept (validateSnapshotBranchRun (takeSnapshot s) s.ledger) s.branchRuns = .ok () :=
    allExcept_ok_of_forall (fun br hbr => validateSnapshotBranchRun_of_valid
      (h.branchRunsValid br hbr) (h.branchChangesNodup br hbr) (h.settledSeqLe br hbr)
      (h.pendingMetaValid br hbr) (h.custodyValid br hbr))
  have hEscOk : allExcept (validateSnapshotGateEscape s.ledger) s.ledger.gateEscapes = .ok () := by
    apply allExcept_ok_of_forall
    intro esc hesc
    obtain ⟨he1, he2, he3⟩ := h.escapesValid esc hesc
    unfold validateSnapshotGateEscape
    have hb1 : (esc.repo != s.ledger.repo) = false := by simp [he1]
    have hb2 : (esc.source.repo != s.ledger.repo) = false := by simp [he2]
    have hb3 : (!s.ledger.passedChangeSets.contains esc.originChangeSetId) = false := by rw [he3]; rfl
    simp only [hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
    exact validateOccurrenceInLedgerAuthors_of_occInLedger (h.escapesOccInLedger esc hesc)
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  dsimp only [takeSnapshot] at h3 h4 h5 h6 h7 h8 h9 h10 h11 hSM1Ok hEjOk hBrOk hEscOk ⊢
  simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, Bool.false_eq_true, ↓reduceIte,
    hSM1Ok, hEjOk, hBrOk, hEscOk]

theorem occInLedger_mono {l1 l2 : RepoLedger} {occ : OccurrenceKey}
    (hsub : ∀ cid, l1.changeAuthors.any (fun p => p.1 == cid) = true →
      l2.changeAuthors.any (fun p => p.1 == cid) = true)
    (h : occInLedger l1 occ) : occInLedger l2 occ :=
  fun cid hcid => hsub cid (h cid hcid)

def unresolvedStep (sm1s : List SM1Record) (acc : List ParkingReason) (d : ChangeDefect) :
    List ParkingReason :=
  let acc1 := if !d.isClosed then acc ++ [.missingTwoPartClosure d.defectId] else acc
  match findSM1? sm1s d.source with
  | none => acc1 ++ [.missingTwoPartClosure d.defectId]
  | some sm =>
    match sm.state with
    | .defectDetected => acc1 ++ [.missingTwoPartClosure d.defectId]
    | .deferredExpired _ _ => acc1 ++ [.deferredExpired d.source]
    | .eliminationFalsified _ _ => acc1 ++ [.eliminationFalsified d.source]
    | .reopenedByOwner _ _ _ => acc1 ++ [.reopenedByOwner d.source]
    | _ => if sm.isChronicChurnActive then acc1 ++ [.chronicChurn d.source] else acc1

theorem collectUnresolvedParkingReasons_eq_nil_iff (sm1s : List SM1Record) (defects : List ChangeDefect) :
    collectUnresolvedParkingReasons sm1s defects = [] ↔
    ∀ d ∈ defects,
      d.isClosed = true ∧
      ∃ r, findSM1? sm1s d.source = some r ∧
        r.state.isStandingValidForLanding = true ∧
        r.isChronicChurnActive = false := by
  have hfold : ∀ (ds : List ChangeDefect) (acc : List ParkingReason),
      ds.foldl (unresolvedStep sm1s) acc = [] ↔
      acc = [] ∧
      ∀ d ∈ ds,
        d.isClosed = true ∧
        ∃ r, findSM1? sm1s d.source = some r ∧
          r.state.isStandingValidForLanding = true ∧
          r.isChronicChurnActive = false := by
    intro ds
    induction ds with
    | nil => intro acc; simp
    | cons d rest ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      constructor
      · intro ⟨hstep, hrest⟩
        have hstep' : acc = [] ∧ d.isClosed = true ∧
            ∃ r, findSM1? sm1s d.source = some r ∧
              r.state.isStandingValidForLanding = true ∧
              r.isChronicChurnActive = false := by
          unfold unresolvedStep at hstep
          cases hcl : d.isClosed <;> simp only [hcl, Bool.not_false, Bool.not_true, ↓reduceIte] at hstep
          · cases hf : findSM1? sm1s d.source with
            | none => simp [hf] at hstep
            | some sm =>
              simp only [hf] at hstep
              cases hst : sm.state <;> simp [hst] at hstep
              all_goals (split at hstep <;> simp at hstep)
          · cases hf : findSM1? sm1s d.source with
            | none => simp [hf] at hstep
            | some sm =>
              simp only [hf] at hstep
              cases hst : sm.state <;> simp only [hst] at hstep
              · simp at hstep
              · split at hstep
                · simp at hstep
                · rename_i hch
                  exact ⟨hstep, rfl, sm, rfl, by simp [hst, SM1State.isStandingValidForLanding], by simpa using hch⟩
              · simp at hstep
              · split at hstep
                · simp at hstep
                · rename_i hch
                  exact ⟨hstep, rfl, sm, rfl, by simp [hst, SM1State.isStandingValidForLanding], by simpa using hch⟩
              · simp at hstep
              · split at hstep
                · simp at hstep
                · rename_i hch
                  exact ⟨hstep, rfl, sm, rfl, by simp [hst, SM1State.isStandingValidForLanding], by simpa using hch⟩
              · simp at hstep
        refine ⟨hstep'.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hstep'.2
        · exact hrest x hx'
      · intro ⟨hacc, hall⟩
        obtain ⟨hcl, r, hf, hval, hch⟩ := hall d List.mem_cons_self
        refine ⟨?_, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
        subst hacc
        unfold unresolvedStep
        simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf]
        cases hst : r.state with
        | defectDetected | eliminationFalsified _ _ | deferredExpired _ _ | reopenedByOwner _ _ _ =>
          simp [hst, SM1State.isStandingValidForLanding] at hval
        | eliminatedUpstream _ _ _ | deferredActive _ _ _ | ownerAcceptedRisk _ _ =>
          simp only [hch, Bool.false_eq_true, ↓reduceIte]
  change (defects.foldl (unresolvedStep sm1s) []).eraseDups = [] ↔ _
  constructor
  · intro h
    have hnil : defects.foldl (unresolvedStep sm1s) [] = [] := by
      cases hl : defects.foldl (unresolvedStep sm1s) [] with
      | nil => rfl
      | cons x xs =>
        have hmem : x ∈ (x :: xs).eraseDups := (mem_eraseDups_iff _ _).mpr List.mem_cons_self
        rw [← hl, h] at hmem
        cases hmem
    exact ((hfold defects []).mp hnil).2
  · intro hall
    have hnil := (hfold defects []).mpr ⟨rfl, hall⟩
    rw [hnil]
    rfl

theorem nonEmptyList_ofList?_eq_none_iff {α : Type} (xs : List α) :
    NonEmptyList.ofList? xs = none ↔ xs = [] := by
  cases xs <;> simp [NonEmptyList.ofList?]

theorem checkStepCommands_safe (br : BranchRunState) (st : CheckStep) (h : CommitSha)
    (cmds : List EffectCommand) (hcmd : checkStepCommands br st h = .ok cmds) :
    (∀ spec, .invokeNeutralizedAgent spec ∈ cmds →
      spec.runId = br.runId ∧ ∀ s fx, spec.turnKind ≠ .fixerRepair s fx) ∧
    (∀ rid, cmds.any (isPublishCmdFor rid) = false) ∧
    (∀ rid w, .pushWithSafety rid w ∉ cmds) := by
  unfold checkStepCommands at hcmd
  cases hpol : br.policy with
  | none => simp [hpol] at hcmd
  | some pol =>
    simp only [hpol] at hcmd
    cases st with
    | rebase =>
      simp only [Except.ok.injEq] at hcmd; subst hcmd
      exact ⟨fun _ hs => by simp at hs, fun _ => rfl, fun _ _ hm => by simp at hm⟩
    | review =>
      cases hwt : requireActiveWorktreeId br with
      | error _ => simp [hwt] at hcmd
      | ok wtId =>
        simp only [hwt] at hcmd
        cases hres : resolveStepNeutralization pol .readOnlyReview wtId with
        | error _ => simp [hres] at hcmd
        | ok neut =>
          simp only [hres, Except.ok.injEq] at hcmd; subst hcmd
          refine ⟨fun spec hs => ?_, fun _ => rfl, fun _ _ hm => by simp at hm⟩
          simp only [List.mem_singleton, EffectCommand.invokeNeutralizedAgent.injEq] at hs
          subst hs; exact ⟨rfl, fun _ _ htk => by cases htk⟩
    | document =>
      cases hwt : requireActiveWorktreeId br with
      | error _ => simp [hwt] at hcmd
      | ok wtId =>
        simp only [hwt] at hcmd
        cases hres : resolveStepNeutralization pol .readOnlyDocument wtId with
        | error _ => simp [hres] at hcmd
        | ok neut =>
          simp only [hres, Except.ok.injEq] at hcmd; subst hcmd
          refine ⟨fun spec hs => ?_, fun _ => rfl, fun _ _ hm => by simp at hm⟩
          simp only [List.mem_singleton, EffectCommand.invokeNeutralizedAgent.injEq] at hs
          subst hs; exact ⟨rfl, fun _ _ htk => by cases htk⟩
    | verify =>
      cases hwt : requireActiveWorktreeId br with
      | error _ => simp [hwt] at hcmd
      | ok wtId =>
        simp only [hwt] at hcmd
        cases hres : resolveStepNeutralization pol .readOnlyVerify wtId with
        | error _ => simp [hres] at hcmd
        | ok neut =>
          simp only [hres, Except.ok.injEq] at hcmd; subst hcmd
          have hlc : ∀ c ∈ (match pol.testsAsEvidence with
              | .forbid (some listCmd) _ => [EffectCommand.runTrustedCommand br.runId .verify listCmd]
              | _ => []),
              (∀ spec, c ≠ .invokeNeutralizedAgent spec) ∧ (∀ rid, isPublishCmdFor rid c = false) ∧
              (∀ rid w, c ≠ .pushWithSafety rid w) := by
            cases pol.testsAsEvidence with
            | allow => intro c hc; simp at hc
            | forbid l? _ =>
              cases l? with
              | none => intro c hc; simp at hc
              | some lc =>
                intro c hc; simp only [List.mem_singleton] at hc; subst hc
                exact ⟨fun _ h => (by cases h), fun _ => rfl, fun _ _ h => (by cases h)⟩
          have hvc : ∀ c ∈ (match pol.commands.verify with
              | some cmd => [EffectCommand.runTrustedCommand br.runId .verify cmd]
              | none => []),
              (∀ spec, c ≠ .invokeNeutralizedAgent spec) ∧ (∀ rid, isPublishCmdFor rid c = false) ∧
              (∀ rid w, c ≠ .pushWithSafety rid w) := by
            cases pol.commands.verify with
            | none => intro c hc; simp at hc
            | some vc =>
              intro c hc; simp only [List.mem_singleton] at hc; subst hc
              exact ⟨fun _ h => (by cases h), fun _ => rfl, fun _ _ h => (by cases h)⟩
          refine ⟨fun spec hs => ?_, fun rid => ?_, fun rid w hm => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hs
            rcases hs with (h1 | h2) | h3
            · exact absurd rfl ((hlc _ h1).1 spec)
            · exact absurd rfl ((hvc _ h2).1 spec)
            · cases h3; exact ⟨rfl, fun _ _ htk => by cases htk⟩
          · rw [Bool.eq_false_iff]
            intro hany
            obtain ⟨c, hc, hpub⟩ := List.any_eq_true.mp hany
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with (h1 | h2) | h3
            · exact absurd hpub (by simp [(hlc _ h1).2.1 rid])
            · exact absurd hpub (by simp [(hvc _ h2).2.1 rid])
            · subst h3; cases hpub
          · simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with (h1 | h2) | h3
            · exact (hlc _ h1).2.2 rid w rfl
            · exact (hvc _ h2).2.2 rid w rfl
            · cases h3
    | lint =>
      cases hl1 : pol.commands.lint with
      | some lc =>
        simp only [hl1, Except.ok.injEq] at hcmd; subst hcmd
        exact ⟨fun _ hs => by simp at hs, fun _ => rfl, fun _ _ hm => by simp at hm⟩
      | none =>
        simp only [hl1] at hcmd
        cases hl2 : pol.commands.format with
        | some fc =>
          simp only [hl2, Except.ok.injEq] at hcmd; subst hcmd
          exact ⟨fun _ hs => by simp at hs, fun _ => rfl, fun _ _ hm => by simp at hm⟩
        | none =>
          simp only [hl2] at hcmd
          cases hwt : requireActiveWorktreeId br with
          | error _ => simp [hwt] at hcmd
          | ok wtId =>
            simp only [hwt] at hcmd
            cases hres : resolveStepNeutralization pol .readOnlyLint wtId with
            | error _ => simp [hres] at hcmd
            | ok neut =>
              simp only [hres, Except.ok.injEq] at hcmd; subst hcmd
              refine ⟨fun spec hs => ?_, fun _ => rfl, fun _ _ hm => by simp at hm⟩
              simp only [List.mem_singleton, EffectCommand.invokeNeutralizedAgent.injEq] at hs
              subst hs; exact ⟨rfl, fun _ _ htk => by cases htk⟩

theorem eliminationAuthors_eq_of_same_state {s1 s2 : KernelState} {src : DefectSource}
    (h1 : s1.ledger = s2.ledger) (h2 : s1.branchRuns = s2.branchRuns) (sm1? : Option SM1Record) :
    eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src sm1? =
    eliminationAuthorsForSourceInSnapshot (takeSnapshot s2) s2.ledger src sm1? := by
  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot
  rw [h1, h2]

theorem defectsAuthors_eq_of_same_state {s1 s2 : KernelState} {src : DefectSource}
    {pred : ChangeDefect → Bool}
    (h1 : s1.ledger = s2.ledger) (h2 : s1.branchRuns = s2.branchRuns) :
    defectsAuthorsForSource (takeSnapshot s1) s1.ledger src pred =
    defectsAuthorsForSource (takeSnapshot s2) s2.ledger src pred := by
  unfold defectsAuthorsForSource takeSnapshot
  rw [h1, h2]

theorem activeAuthorsForSourceInSnapshot_subset_of_upsertBr
    {s : KernelState} {br br' : BranchRunState} {src : DefectSource} {a : ActorId}
    (hbr : br ∈ s.branchRuns)
    (hbn : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch)
    (hTerm : br'.phase.isTerminal = false → br.phase.isTerminal = false)
    (hch : br'.changes = br.changes) (hej : br'.ejectedChanges = br.ejectedChanges)
    (hdef : ∀ d' ∈ br'.defects, ∃ d ∈ br.defects, d'.source = d.source ∧ d'.attributedChanges = d.attributedChanges)
    (ha : a ∈ activeAuthorsForSourceInSnapshot
      (takeSnapshot { s with branchRuns := upsertBranchRun s.branchRuns br' }) s.ledger src) :
    a ∈ activeAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
  unfold activeAuthorsForSourceInSnapshot takeSnapshot at ha ⊢
  rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
  rcases ha with hAct | hEj
  · left
    rw [List.mem_flatMap] at hAct ⊢
    obtain ⟨b, hb, hd⟩ := hAct
    rw [List.mem_filter] at hb
    obtain ⟨hbIn, hbNT⟩ := hb
    rcases (mem_upsertBranchRun_replace_iff hbr hbn hbb b).mp hbIn with rfl | ⟨hbOld, _⟩
    · rw [List.mem_flatMap] at hd
      obtain ⟨d', hd', haIn⟩ := hd
      rw [List.mem_filter] at hd'
      obtain ⟨d, hdOld, hds, hda⟩ := hdef d' hd'.1
      have hnt : (!br.phase.isTerminal) = true := by
        simp only [Bool.not_eq_true'] at hbNT ⊢
        exact hTerm hbNT
      refine ⟨br, List.mem_filter.mpr ⟨hbr, hnt⟩, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdOld, ?_⟩, ?_⟩⟩
      · simpa [hds] using hd'.2
      · simpa [hch, hej, hda] using haIn
    · exact ⟨b, List.mem_filter.mpr ⟨hbOld, hbNT⟩, hd⟩
  · exact .inr hEj

theorem defectsAuthorsForSource_subset_of_upsertBr
    {s : KernelState} {br br' : BranchRunState} {src : DefectSource} {pred : ChangeDefect → Bool} {a : ActorId}
    (hbr : br ∈ s.branchRuns) (hbn : (s.branchRuns.map (·.branch.branch)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch)
    (hch : br'.changes = br.changes) (hej : br'.ejectedChanges = br.ejectedChanges)
    (hdef : ∀ d' ∈ br'.defects, ∃ d ∈ br.defects,
      d'.source = d.source ∧ d'.attributedChanges = d.attributedChanges ∧ pred d' = pred d)
    (ha : a ∈ defectsAuthorsForSource
      (takeSnapshot { s with branchRuns := upsertBranchRun s.branchRuns br' }) s.ledger src pred) :
    a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred := by
  unfold defectsAuthorsForSource takeSnapshot at ha ⊢
  rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
  rcases ha with hEj | hBr
  · exact .inl hEj
  · right
    rw [List.mem_flatMap] at hBr ⊢
    obtain ⟨b, hb, hd⟩ := hBr
    rcases (mem_upsertBranchRun_replace_iff hbr hbn hbb b).mp hb with rfl | ⟨hbOld, _⟩
    · rw [List.mem_flatMap] at hd
      obtain ⟨d', hd', haIn⟩ := hd
      rw [List.mem_filter] at hd'
      obtain ⟨d, hdOld, hds, hda, hdp⟩ := hdef d' hd'.1
      refine ⟨br, hbr, List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hdOld, ?_⟩, ?_⟩⟩
      · simpa [hds, hdp] using hd'.2
      · simpa [hch, hej, hda] using haIn
    · exact ⟨b, hbOld, hd⟩

theorem activeAuthors_subset_activeAuthorsForSourceAcrossRuns
    {s : KernelState} {br : BranchRunState} {src : DefectSource} {a : ActorId}
    (hbr : br ∈ s.branchRuns)
    (hrunNd : (s.branchRuns.map (·.runId)).Nodup)
    (ha : a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) :
    a ∈ activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger br br.defects src := by
  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
  unfold activeAuthorsForSourceAcrossRuns
  rw [mem_eraseDups_iff, List.mem_append] at ha
  rw [mem_eraseDups_iff]
  simp only [List.mem_append]
  rcases ha with hActEj | hSeen
  · rw [mem_eraseDups_iff, List.mem_append] at hActEj
    rcases hActEj with hAct | hEj
    · rw [List.mem_flatMap] at hAct
      obtain ⟨b, hb, hd⟩ := hAct
      rw [List.mem_filter] at hb
      by_cases hrid : b.runId = br.runId
      · left; left; left
        have hBeq : b = br := mem_eq_of_map_nodup hrunNd hb.1 hbr hrid
        subst hBeq
        exact hd
      · left; left; right
        exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb.1, by simp [hb.2, hrid]⟩, hd⟩
    · left; right; exact hEj
  · right
    cases hfind : s.ledger.sm1.find? (fun r => r.source == src) with
    | none => simp [hfind] at hSeen
    | some r =>
      simp only [hfind] at hSeen
      have hrMem := List.mem_of_find?_eq_some hfind
      have hrSrc : (r.source == src) = true := List.find?_some (p := fun r : SM1Record => r.source == src) hfind
      exact List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hrMem, hrSrc⟩, hSeen⟩

theorem upsertBranchRun_replace_map {runs : List BranchRunState} {br br' : BranchRunState}
    (hbr : br ∈ runs) (hbb : br'.branch.branch = br.branch.branch) :
    upsertBranchRun runs br' =
    runs.map (fun b => if b.branch.branch == br.branch.branch then br' else b) := by
  unfold upsertBranchRun
  have hAny : runs.any (fun b => b.branch.branch == br'.branch.branch) = true :=
    List.any_eq_true.mpr ⟨br, hbr, by simp [hbb]⟩
  rw [hAny]
  simp only [↓reduceIte, hbb]

theorem nodup_of_mem_flatMap {α β : Type} {f : α → List β} {xs : List α} {x : α}
    (hnd : (xs.flatMap f).Nodup) (hx : x ∈ xs) : (f x).Nodup := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.flatMap_cons] at hnd
    have ha := List.nodup_append.mp hnd
    rcases List.mem_cons.mp hx with rfl | hInR
    · exact ha.1
    · exact ih ha.2.1 hInR

theorem nodup_map_runId_upsertBranchRun {runs : List BranchRunState} {br br' : BranchRunState}
    (hbr : br ∈ runs) (hbn : (runs.map (·.branch.branch)).Nodup)
    (hrn : (runs.map (·.runId)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch) (hrid : br'.runId = br.runId) :
    ((upsertBranchRun runs br').map (·.runId)).Nodup :=
  upsertBranchRun_runIds_nodup_replace hbr hbn hrn hbb hrid

theorem nonTerminalChanges_nodup_upsertBranchRun
    {runs : List BranchRunState} {br br' : BranchRunState}
    (hbr : br ∈ runs) (hbn : (runs.map (·.branch.branch)).Nodup)
    (hnt : ((runs.filter fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch)
    (hTerm : br'.phase.isTerminal = false → br.phase.isTerminal = false)
    (hchSub : ∀ cid, cid ∈ br'.changes.map (·.changeId) → cid ∈ br.changes.map (·.changeId))
    (hchNd : br'.phase.isTerminal = false → (br'.changes.map (·.changeId)).Nodup) :
    (((upsertBranchRun runs br').filter fun b => !b.phase.isTerminal).flatMap
      fun b => b.changes.map (·.changeId)).Nodup := by
  rw [upsertBranchRun_replace_map hbr hbb]
  have hgo : ∀ (xs : List BranchRunState),
      (∀ x ∈ xs, (x.branch.branch == br.branch.branch) = true → x = br) →
      ((xs.filter fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId)).Nodup →
      (((xs.map fun b => if b.branch.branch == br.branch.branch then br' else b).filter
        fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId)).Nodup := by
    intro xs
    induction xs with
    | nil => intro _ _; exact List.nodup_nil
    | cons x rest ih =>
      intro huniq hnd
      simp only [List.map_cons, List.filter_cons]
      have huniqR : ∀ y ∈ rest, (y.branch.branch == br.branch.branch) = true → y = br :=
        fun y hy => huniq y (List.mem_cons_of_mem _ hy)
      by_cases hxb : (x.branch.branch == br.branch.branch) = true
      · have hxbr : x = br := huniq x List.mem_cons_self hxb
        subst hxbr
        simp only [hxb, ↓reduceIte]
        by_cases hnt' : (!br'.phase.isTerminal) = true
        · have hntOld : (!x.phase.isTerminal) = true := by
            simp only [Bool.not_eq_true'] at hnt' ⊢
            exact hTerm hnt'
          simp only [List.filter_cons, hntOld, ↓reduceIte, List.flatMap_cons] at hnd
          simp only [hnt', ↓reduceIte, List.flatMap_cons]
          have hndA := List.nodup_append.mp hnd
          refine List.nodup_append.mpr ⟨hchNd (by simpa using hnt'), ih huniqR hndA.2.1, ?_⟩
          intro cid1 hcid1 cid2 hcid2 heqc
          subst heqc
          rw [List.mem_flatMap] at hcid2
          obtain ⟨b, hbIn, hbCid⟩ := hcid2
          rw [List.mem_filter] at hbIn
          obtain ⟨y, hyIn, rfl⟩ := List.mem_map.mp hbIn.1
          by_cases hyb : (y.branch.branch == x.branch.branch) = true
          · have hybr : y = x := huniqR y hyIn hyb
            subst hybr
            simp only [hyb, ↓reduceIte] at hbCid
            have hdup : cid1 ∈ (rest.filter fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId) :=
              List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨hyIn, hntOld⟩, hchSub cid1 hbCid⟩
            exact hndA.2.2 cid1 (hchSub cid1 hcid1) cid1 hdup rfl
          · simp only [hyb, Bool.false_eq_true, ↓reduceIte] at hbIn hbCid
            have hdup : cid1 ∈ (rest.filter fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId) :=
              List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨hyIn, hbIn.2⟩, hbCid⟩
            exact hndA.2.2 cid1 (hchSub cid1 hcid1) cid1 hdup rfl
        · simp only [hnt', Bool.false_eq_true, ↓reduceIte]
          apply ih huniqR
          simp only [List.filter_cons] at hnd
          by_cases hntOld : (!x.phase.isTerminal) = true
          · simp only [hntOld, ↓reduceIte, List.flatMap_cons] at hnd
            exact (List.nodup_append.mp hnd).2.1
          · simp only [hntOld, Bool.false_eq_true, ↓reduceIte] at hnd
            exact hnd
      · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
        simp only [List.filter_cons] at hnd
        by_cases hntx : (!x.phase.isTerminal) = true
        · simp only [hntx, ↓reduceIte, List.flatMap_cons] at hnd ⊢
          have hndA := List.nodup_append.mp hnd
          refine List.nodup_append.mpr ⟨hndA.1, ih huniqR hndA.2.1, ?_⟩
          intro cid1 hcid1 cid2 hcid2 heqc
          subst heqc
          rw [List.mem_flatMap] at hcid2
          obtain ⟨b, hbIn, hbCid⟩ := hcid2
          rw [List.mem_filter] at hbIn
          obtain ⟨y, hyIn, rfl⟩ := List.mem_map.mp hbIn.1
          by_cases hyb : (y.branch.branch == br.branch.branch) = true
          · have hybr : y = br := huniqR y hyIn hyb
            subst hybr
            simp only [hyb, ↓reduceIte] at hbIn hbCid
            have hntOld : (!y.phase.isTerminal) = true := by
              have := hbIn.2
              simp only [Bool.not_eq_true'] at this ⊢
              exact hTerm this
            have hdup : cid1 ∈ (rest.filter fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId) :=
              List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨hyIn, hntOld⟩, hchSub cid1 hbCid⟩
            exact hndA.2.2 cid1 hcid1 cid1 hdup rfl
          · simp only [hyb, Bool.false_eq_true, ↓reduceIte] at hbIn hbCid
            have hdup : cid1 ∈ (rest.filter fun b => !b.phase.isTerminal).flatMap fun b => b.changes.map (·.changeId) :=
              List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨hyIn, hbIn.2⟩, hbCid⟩
            exact hndA.2.2 cid1 hcid1 cid1 hdup rfl
        · simp only [hntx, Bool.false_eq_true, ↓reduceIte] at hnd ⊢
          exact ih huniqR hnd
  exact hgo runs (fun x hx hxb => mem_eq_of_map_nodup hbn hx hbr (beq_iff_eq.mp hxb)) hnt

theorem defectIds_nodup_upsertBranchRun_same_defects
    {ej : List ChangeDefect} {runs : List BranchRunState} {br br' : BranchRunState}
    (hbr : br ∈ runs) (hbn : (runs.map (·.branch.branch)).Nodup)
    (hnd : ((ej ++ runs.flatMap (·.defects)).map (·.defectId)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch)
    (hdefIds : br'.defects.map (·.defectId) = br.defects.map (·.defectId)) :
    ((ej ++ (upsertBranchRun runs br').flatMap (·.defects)).map (·.defectId)).Nodup := by
  rw [upsertBranchRun_replace_map hbr hbb]
  have hfm : ((runs.map fun b => if b.branch.branch == br.branch.branch then br' else b).flatMap
      (·.defects)).map (·.defectId) = (runs.flatMap (·.defects)).map (·.defectId) := by
    rw [List.map_flatMap, List.map_flatMap, List.flatMap_map]
    have hgo : ∀ (xs : List BranchRunState),
        (∀ x ∈ xs, (x.branch.branch == br.branch.branch) = true → x = br) →
        xs.flatMap (fun x => (if x.branch.branch == br.branch.branch then br' else x).defects.map (·.defectId)) =
        xs.flatMap (fun x => x.defects.map (·.defectId)) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x rest ih =>
        intro huniq
        simp only [List.flatMap_cons]
        rw [ih (fun y hy => huniq y (List.mem_cons_of_mem _ hy))]
        by_cases hxb : (x.branch.branch == br.branch.branch) = true
        · have hxbr := huniq x List.mem_cons_self hxb
          subst hxbr
          simp only [hxb, ↓reduceIte, hdefIds]
        · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
    exact hgo runs (fun x hx hxb => mem_eq_of_map_nodup hbn hx hbr (beq_iff_eq.mp hxb))
  rw [List.map_append] at hnd ⊢
  rw [hfm]
  exact hnd

theorem vsa_sub {ownership : RepoOwnership} {rec : PersistedAuthorityRecord}
    {requireOwner : Bool} {authors1 authors2 : List ActorId} {forElim : Bool} {ctx : String}
    (hsub : ∀ a, a ∈ authors2 → a ∈ authors1)
    (hok : validateSnapshotAuthority ownership rec requireOwner authors1 forElim ctx = .ok ()) :
    validateSnapshotAuthority ownership rec requireOwner authors2 forElim ctx = .ok () :=
  validateSnapshotAuthority_subset ownership rec requireOwner authors1 authors2 forElim ctx hsub hok

theorem coreInv_finalize_sameBranch_meta
    {ownership : RepoOwnership} {s : KernelState} {br br' : BranchRunState}
    {nowMs : Nat} {cmds : List EffectCommand}
    (hInv : CoreInv ownership s)
    (hbr : br ∈ s.branchRuns)
    (hbb : br'.branch.branch = br.branch.branch)
    (hrid : br'.runId = br.runId)
    (hch : br'.changes = br.changes)
    (hej : br'.ejectedChanges = br.ejectedChanges)
    (hsw : br'.sweptChanges = br.sweptChanges)
    (hdef : br'.defects = br.defects)
    (hTerm : br'.phase.isTerminal = false → br.phase.isTerminal = false)
    (hpol : ∀ pol, br'.policy = some pol →
      pol.repo = s.ledger.repo ∧ pol.trustedDefaultBranch = br'.branch.defaultBranch)
    (hset : ∀ k ∈ br'.settledEffects, k.repo = s.ledger.repo ∧ k.runId = br'.runId)
    (hpend : ∀ p tgt, br'.phase = .awaitingEffect p tgt →
      p.idempotencyKey.repo = s.ledger.repo ∧
      p.idempotencyKey.runId = br'.runId ∧
      (∀ src forms landedSha certRec churnAck hSha rem,
        tgt = .afterVerifyUpstreamCommit src forms landedSha certRec churnAck hSha rem →
        validateSnapshotAuthority s.ledger.ownership certRec churnAck.isSome
          (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src) true
          "afterVerifyUpstreamCommit.certRec" = .ok ()))
    (hstg : br'.stagedClosures ≠ [] →
      allowStagedClosuresInPhase br'.phase = true ∧
      (br'.stagedClosures.map (·.defectId)).Nodup ∧
      ∀ p ∈ br'.stagedClosures,
        ∃ d, br'.defects.find? (fun x => x.defectId == p.defectId) = some d ∧
          validateSnapshotAuthority s.ledger.ownership p.certifierRecord (stagedProposalReqOwner p)
            (stagedProposalAuthors s br' d p) (stagedProposalForElim p)
            "stagedClosures.certifierRecord" = .ok ())
    (hov : br'.passedWithOverride = hasBranchRunOverride br')
    (hclosed : requiresClosedDefectsForPhase br'.phase = true →
      br'.stagedClosures = [] ∧
      ∀ d ∈ br'.defects, d.isClosed = true ∧ s.ledger.sm1.any (fun r => r.source == d.source) = true)
    (hphc : branchRunPhaseConsistency br')
    (hsafe : isSafePhase br')
    (hpre : prePushPhaseInv s.ledger.repo br')
    (hrwf : sweepRecheckWF br'.phase)
    (hsetLe : ∀ k ∈ br'.settledEffects, k.seqNo ≤ s.seqNo + 1)
    (hpendM : ∀ p tgt, br'.phase = .awaitingEffect p tgt →
      pendingMetaFor { s with seqNo := s.seqNo + 1 } br' p tgt)
    (hcust : validateSnapshotCustody br'.custody = .ok ()) :
    CoreInv ownership (match finalizeTransition s s.ledger br' nowMs cmds with
      | .appended s' _ => s' | .idempotentNoOp s' => s') := by
  dsimp only [finalizeTransition]
  let br1 : BranchRunState := { br' with lastActivityAtMs := nowMs }
  have hbb1 : br1.branch.branch = br.branch.branch := hbb
  have hrid1 : br1.runId = br.runId := hrid
  have hTerm1 : br1.phase.isTerminal = false → br.phase.isTerminal = false := hTerm
  have hch1 : br1.changes = br.changes := hch
  have hej1 : br1.ejectedChanges = br.ejectedChanges := hej
  let s1 : KernelState :=
    { ledger := s.ledger
      seqNo := s.seqNo + 1
      lastTimestampMs := nowMs
      branchRuns := upsertBranchRun s.branchRuns br1 }
  have hElimSub : ∀ src sm1? a,
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src sm1? →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1? := by
    intro src sm1? a ha
    unfold eliminationAuthorsForSourceInSnapshot at ha ⊢
    rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
    rcases ha with hAct | hSeen
    · left
      have hEq : activeAuthorsForSourceInSnapshot (takeSnapshot s1) s1.ledger src =
          activeAuthorsForSourceInSnapshot (takeSnapshot { s with branchRuns := upsertBranchRun s.branchRuns br1 }) s.ledger src := rfl
      rw [hEq] at hAct
      exact activeAuthorsForSourceInSnapshot_subset_of_upsertBr hbr hInv.branchNamesNodup hbb1 hTerm1 hch1 hej1
        (fun d' hd' => ⟨d', hdef ▸ hd', rfl, rfl⟩) hAct
    · exact .inr hSeen
  have hDefSub : ∀ src pred a,
      a ∈ defectsAuthorsForSource (takeSnapshot s1) s1.ledger src pred →
      a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred := by
    intro src pred a ha
    have hEq : defectsAuthorsForSource (takeSnapshot s1) s1.ledger src pred =
        defectsAuthorsForSource (takeSnapshot { s with branchRuns := upsertBranchRun s.branchRuns br1 }) s.ledger src pred := rfl
    rw [hEq] at ha
    exact defectsAuthorsForSource_subset_of_upsertBr hbr hInv.branchNamesNodup hbb1 hch1 hej1
      (fun d' hd' => ⟨d', hdef ▸ hd', rfl, rfl, rfl⟩) ha
  have hbrOld := hInv.branchRunsValid br hbr
  exact
    { repoEq := hInv.repoEq
      ownershipEq := hInv.ownershipEq
      branchNamesNodup := by
        rw [upsertBranchRun_map_branch_replace hbr hbb1]
        exact hInv.branchNamesNodup
      runIdsNodup := nodup_map_runId_upsertBranchRun hbr hInv.branchNamesNodup hInv.runIdsNodup hbb1 hrid1
      nonTerminalChangesNodup := by
        apply nonTerminalChanges_nodup_upsertBranchRun hbr hInv.branchNamesNodup hInv.nonTerminalChangesNodup hbb1 hTerm1
        · intro cid hcid; simpa [br1, hch] using hcid
        · intro hnt'
          have hntOld : (!br.phase.isTerminal) = true := by simp [hTerm1 hnt']
          have hmem : br ∈ s.branchRuns.filter fun b => !b.phase.isTerminal :=
            List.mem_filter.mpr ⟨hbr, hntOld⟩
          simpa [br1, hch] using nodup_of_mem_flatMap hInv.nonTerminalChangesNodup hmem
      changeAuthorKeysNodup := hInv.changeAuthorKeysNodup
      sm1SourcesNodup := hInv.sm1SourcesNodup
      defectIdsNodup := defectIds_nodup_upsertBranchRun_same_defects hbr hInv.branchNamesNodup
        hInv.defectIdsNodup hbb1 (by simp [hdef])
      sm1Valid := by
        intro r hr
        obtain ⟨hr1, hr2, hr3, hr4⟩ := hInv.sm1Valid r hr
        refine ⟨hr1, hr2, ?_, ?_⟩
        · cases hst : r.state with
          | defectDetected => trivial
          | deferredExpired _ _ => rw [hst] at hr3; exact hr3
          | eliminationFalsified _ _ => rw [hst] at hr3; exact hr3
          | deferredActive _ _ _ =>
            rw [hst] at hr3
            exact ⟨hr3.1, hr3.2.1, hr3.2.2.1, vsa_sub (hElimSub r.source (some r)) hr3.2.2.2⟩
          | eliminatedUpstream _ cert _ =>
            rw [hst] at hr3
            exact vsa_sub (hElimSub r.source (some r)) hr3
          | ownerAcceptedRisk acc _ =>
            rw [hst] at hr3
            exact vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) hr3
          | reopenedByOwner priorAcc reop _ =>
            rw [hst] at hr3
            exact ⟨vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) hr3.1,
                   vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) hr3.2⟩
        · intro wm hwm
          obtain ⟨hws, hwc, hwa⟩ := hr4 wm hwm
          exact ⟨hws, hwc, vsa_sub (eraseDups_append_sub (hElimSub r.source (some r)) (hDefSub r.source _)) hwa⟩
      ejectedDefectsValid := hInv.ejectedDefectsValid
      branchRunsValid := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hb with rfl | ⟨hbOld, _⟩
        · refine ⟨by simpa [br1, hch] using hbrOld.1,
                  by simpa [br1, hsw] using hbrOld.2.1,
                  hpol,
                  by simpa [br1, hch, hej] using hbrOld.2.2.2.1,
                  by simpa [br1, hsw, hdef, hch, hej] using hbrOld.2.2.2.2.1,
                  hset, ?_, ?_, hov, hclosed, hphc⟩
          · intro p tgt hph
            obtain ⟨h1, h2, h3⟩ := hpend p tgt hph
            exact ⟨h1, h2, fun src forms ls cert ca hs rem ht =>
              vsa_sub (hElimSub src _) (h3 src forms ls cert ca hs rem ht)⟩
          · intro hne
            obtain ⟨h1, h2, h3⟩ := hstg hne
            refine ⟨h1, h2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := h3 p hp
            refine ⟨d, hfd, ?_⟩
            exact vsa_sub (stagedProposalAuthors_sub (hElimSub d.source _) (fun _ ha => ha)) hauth
        · obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩ := hInv.branchRunsValid b hbOld
          refine ⟨hb1, hb2, hb3, hb4, hb5, hb6, ?_, ?_, hb9, hb10, hb11⟩
          · intro p tgt hph
            obtain ⟨h1, h2, h3⟩ := hb7 p tgt hph
            exact ⟨h1, h2, fun src forms ls cert ca hs rem ht =>
              vsa_sub (hElimSub src _) (h3 src forms ls cert ca hs rem ht)⟩
          · intro hne
            obtain ⟨h1, h2, h3⟩ := hb8 hne
            refine ⟨h1, h2, fun p hp => ?_⟩
            obtain ⟨d, hfd, hauth⟩ := h3 p hp
            refine ⟨d, hfd, ?_⟩
            exact vsa_sub (stagedProposalAuthors_sub (hElimSub d.source _) (fun _ ha => ha)) hauth
      escapesValid := hInv.escapesValid
      pendingAgentSafe := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hsafe
        · exact hInv.pendingAgentSafe b hbOld
      prePushSafe := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hpre
        · exact hInv.prePushSafe b hbOld
      recheckWF := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hrwf
        · exact hInv.recheckWF b hbOld
      defectChangesInSeen := by
        intro d hd
        rcases List.mem_append.mp hd with hEj | hBr
        · exact hInv.defectChangesInSeen d (List.mem_append_left _ hEj)
        · obtain ⟨b, hbIn, hdIn⟩ := List.mem_flatMap.mp hBr
          rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hbIn with rfl | ⟨hbOld, _⟩
          · exact hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨br, hbr, hdef ▸ hdIn⟩))
          · exact hInv.defectChangesInSeen d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbOld, hdIn⟩))
      sm1SeenNodup := hInv.sm1SeenNodup
      branchChangesNodup := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hb with rfl | ⟨hbOld, _⟩
        · simpa [br1, hch, hej] using hInv.branchChangesNodup br hbr
        · exact hInv.branchChangesNodup b hbOld
      settledSeqLe := by
        intro b hb k hk
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hsetLe k hk
        · exact Nat.le_succ_of_le (hInv.settledSeqLe b hbOld k hk)
      pendingMetaValid := by
        intro b hb p tgt hph
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hpendM p tgt hph
        · obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid b hbOld p tgt hph
          exact ⟨Nat.le_succ_of_le pm1, pm2, pm3, pm4, pm5⟩
      custodyValid := by
        intro b hb
        rcases (mem_upsertBranchRun_replace_iff hbr hInv.branchNamesNodup hbb1 b).mp hb with rfl | ⟨hbOld, _⟩
        · exact hcust
        · exact hInv.custodyValid b hbOld
      escapesOccInLedger := hInv.escapesOccInLedger }

theorem coreInv_of_sm1_exp {ownership : RepoOwnership} {s : KernelState} {sm1s' : List SM1Record}
    (hInv : CoreInv ownership s) (hexp : sm1ExpStep s.ledger s.ledger.sm1 sm1s') :
    CoreInv ownership { s with ledger := { s.ledger with sm1 := sm1s' } } := by
  let l' : RepoLedger := { s.ledger with sm1 := sm1s' }
  let s' : KernelState := { s with ledger := l' }
  have hAnySrc : ∀ src, s.ledger.sm1.any (fun r => r.source == src) = true →
      l'.sm1.any (fun r => r.source == src) = true := by
    intro src h
    obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp h
    obtain ⟨r', hr', hsr'⟩ := hexp.2.1 r hr
    exact List.any_eq_true.mpr ⟨r', hr', by simpa [hsr'] using hsr⟩
  have hElimEq : ∀ src a,
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s') l' src →
      a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
    intro src a ha
    unfold eliminationAuthorsForSourceInSnapshot at ha ⊢
    rw [mem_eraseDups_iff, List.mem_append] at ha ⊢
    rcases ha with hAct | hSeen
    · exact .inl hAct
    · right
      cases hf' : l'.sm1.find? (fun r => r.source == src) with
      | none => simp [hf'] at hSeen
      | some r' =>
        simp only [hf'] at hSeen
        have hr'Mem := List.mem_of_find?_eq_some hf'
        have hr'Src : r'.source = src := beq_iff_eq.mp (List.find?_some (p := fun r : SM1Record => r.source == src) hf')
        rcases hexp.2.2 r' hr'Mem with hInOld | ⟨r, hrOld, hsr, hso, _, _, _, _⟩
        · have hfOld : s.ledger.sm1.find? (fun x => x.source == src) = some r' := by
            rw [← hr'Src]; exact find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hInOld
          rw [hfOld]
          exact hSeen
        · have hfOld : s.ledger.sm1.find? (fun x => x.source == src) = some r := by
            have heq : r.source = src := hsr.symm.trans hr'Src
            rw [← heq]; exact find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hrOld
          rw [hfOld]
          rw [hso] at hSeen
          exact hSeen
  have hDefValid : ∀ extra d, defectValid s.ledger extra d → defectValid l' extra d := by
    intro extra d ⟨hd1, hd2, hd3, hd4, hd5⟩
    refine ⟨hd1, hAnySrc d.source hd2, hd3, hd4, fun sc hsc => ?_⟩
    obtain ⟨hs1, hs2, hs3⟩ := hd5 sc hsc
    refine ⟨hs1, fun sm1Rec hfind' => ?_, hs3⟩
    have hr'Mem := List.mem_of_find?_eq_some hfind'
    have hr'Src : sm1Rec.source = d.source :=
      beq_iff_eq.mp (List.find?_some (p := fun x : SM1Record => x.source == d.source) hfind')
    rcases hexp.2.2 sm1Rec hr'Mem with hInOld | ⟨_, _, _, _, _, _, _, (⟨_, _, hst, _⟩ | ⟨_, _, hst, _⟩)⟩
    · have hfindOld : s.ledger.sm1.find? (fun x => x.source == d.source) = some sm1Rec := by
        rw [← hr'Src]; exact find?_eq_some_of_mem_nodup hInv.sm1SourcesNodup hInOld
      exact hs2 sm1Rec hfindOld
    · rw [hst]; intro hc; cases hc
    · rw [hst]; intro hc; cases hc
  exact
    { repoEq := hInv.repoEq
      ownershipEq := hInv.ownershipEq
      branchNamesNodup := hInv.branchNamesNodup
      runIdsNodup := hInv.runIdsNodup
      nonTerminalChangesNodup := hInv.nonTerminalChangesNodup
      changeAuthorKeysNodup := hInv.changeAuthorKeysNodup
      sm1SourcesNodup := hexp.1
      defectIdsNodup := hInv.defectIdsNodup
      sm1Valid := by
        intro r' hr'
        rcases hexp.2.2 r' hr' with hInOld | ⟨r, hrOld, hsr, hso, hrc, hwm, _, hst⟩
        · exact hInv.sm1Valid r' hInOld
        · obtain ⟨h1, h2, _, h4⟩ := hInv.sm1Valid r hrOld
          refine ⟨by rw [hsr]; exact h1, by rw [hso]; exact h2, ?_, ?_⟩
          · rcases hst with ⟨bounds, trig, hstEq, htrig⟩ | ⟨forms, occ, hstEq, hocc⟩
            · rw [hstEq]; exact htrig
            · rw [hstEq]; exact hocc
          · intro wm hwmEq
            rw [hwm] at hwmEq
            obtain ⟨hws, hwc, hwa⟩ := h4 wm hwmEq
            refine ⟨by rw [hsr]; exact hws, ?_, ?_⟩
            · have htc : r'.totalDistinctOccurrences = r.totalDistinctOccurrences := by
                unfold SM1Record.totalDistinctOccurrences; rw [hso, hrc]
              rw [htc]; exact hwc
            · have hda : (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') l' r'.source (some r') ++
                  defectsAuthorsForSource (takeSnapshot s') l' r'.source
                  (fun d => match d.systemicClosure with
                    | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
                    | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
                    | _ => false)).eraseDups =
                (eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger r.source (some r) ++
                  defectsAuthorsForSource (takeSnapshot s) s.ledger r.source
                  (fun d => match d.systemicClosure with
                    | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
                    | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
                    | _ => false)).eraseDups := by
                unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot
                  defectsAuthorsForSource lookupLedgerAuthors takeSnapshot
                simp only [l', s', hsr, hso]
              change validateSnapshotAuthority l'.ownership wm.acknowledgedBy true
                (eliminationAuthorsForSourceInSnapshot (takeSnapshot s') l' r'.source (some r') ++
                  defectsAuthorsForSource (takeSnapshot s') l' r'.source _).eraseDups false _ = .ok ()
              erw [hda]; exact hwa
      ejectedDefectsValid := fun d hd => hDefValid [] d (hInv.ejectedDefectsValid d hd)
      branchRunsValid := by
        intro b hb
        obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩ := hInv.branchRunsValid b hb
        refine ⟨hb1, hb2, hb3, hb4, fun d hd => ⟨(hb5 d hd).1, hDefValid _ d (hb5 d hd).2⟩, hb6, ?_, ?_, hb9, ?_, hb11⟩
        · intro p tgt hph
          obtain ⟨h1, h2, h3⟩ := hb7 p tgt hph
          exact ⟨h1, h2, fun src forms ls cert ca hs rem ht =>
            vsa_sub (hElimEq src) (h3 src forms ls cert ca hs rem ht)⟩
        · intro hne
          obtain ⟨h1, h2, h3⟩ := hb8 hne
          refine ⟨h1, h2, fun p hp => ?_⟩
          obtain ⟨d, hfd, hauth⟩ := h3 p hp
          refine ⟨d, hfd, ?_⟩
          exact vsa_sub (stagedProposalAuthors_sub (hElimEq d.source) (fun _ ha => ha)) hauth
        · intro hreq
          obtain ⟨hstNil, hall⟩ := hb10 hreq
          exact ⟨hstNil, fun d hd => ⟨(hall d hd).1, hAnySrc d.source (hall d hd).2⟩⟩
      escapesValid := hInv.escapesValid
      pendingAgentSafe := hInv.pendingAgentSafe
      prePushSafe := hInv.prePushSafe
      recheckWF := hInv.recheckWF
      defectChangesInSeen := by
        intro d hd
        obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d hd
        obtain ⟨r', hr', hsr'⟩ := hexp.2.1 r hr
        rcases hexp.2.2 r' hr' with hInOld | ⟨r0, hr0, hsr0, hso0, _, _, _, _⟩
        · have heq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hInOld hr hsr'
          subst heq
          exact ⟨r', hr', hsr, hcov⟩
        · have heq := mem_eq_of_map_nodup hInv.sm1SourcesNodup hr0 hr (hsr0.symm.trans hsr')
          subst heq
          exact ⟨r', hr', hsr'.trans hsr, fun cid hcid => by rw [hso0]; exact hcov cid hcid⟩
      sm1SeenNodup := by
        intro r' hr'
        rcases hexp.2.2 r' hr' with hInOld | ⟨r, hrOld, _, hso, _, _, _, _⟩
        · exact hInv.sm1SeenNodup r' hInOld
        · rw [hso]; exact hInv.sm1SeenNodup r hrOld
      branchChangesNodup := hInv.branchChangesNodup
      settledSeqLe := hInv.settledSeqLe
      pendingMetaValid := by
        intro b hb p tgt hph
        obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid b hb p tgt hph
        exact ⟨pm1, pm2, pm3, pm4, fun src forms ls cert ca hs rem ht =>
          ⟨(pm5 src forms ls cert ca hs rem ht).1, hAnySrc src (pm5 src forms ls cert ca hs rem ht).2⟩⟩
      custodyValid := hInv.custodyValid
      escapesOccInLedger := hInv.escapesOccInLedger }

theorem recordNonDefectFindings_fields (ledger : RepoLedger) (findings : List GateFinding) :
    (recordNonDefectFindings ledger findings).repo = ledger.repo ∧
    (recordNonDefectFindings ledger findings).ownership = ledger.ownership ∧
    (recordNonDefectFindings ledger findings).sm1 = ledger.sm1 ∧
    (recordNonDefectFindings ledger findings).changeAuthors = ledger.changeAuthors ∧
    (recordNonDefectFindings ledger findings).ejectedDefects = ledger.ejectedDefects ∧
    (recordNonDefectFindings ledger findings).passedChangeSets = ledger.passedChangeSets ∧
    (recordNonDefectFindings ledger findings).gateEscapes = ledger.gateEscapes := by
  unfold recordNonDefectFindings
  induction findings generalizing ledger with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons f rest ih =>
    cases f <;> exact ih _

theorem coreInv_of_recordNonDefectFindings {ownership : RepoOwnership} {s : KernelState}
    (hInv : CoreInv ownership s) (findings : List GateFinding) :
    CoreInv ownership { s with ledger := recordNonDefectFindings s.ledger findings } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := recordNonDefectFindings_fields s.ledger findings
  let l' := recordNonDefectFindings s.ledger findings
  have hLla : ∀ occ extra, lookupLedgerAuthors l' occ extra = lookupLedgerAuthors s.ledger occ extra := by
    intro occ extra; unfold lookupLedgerAuthors; rw [h4]
  have hAct : ∀ src, activeAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := l' }) l' src =
      activeAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
    intro src
    unfold activeAuthorsForSourceInSnapshot takeSnapshot
    dsimp only
    rw [h5]
    congr 1; congr 1
    · congr 1; funext br; congr 1; funext d; exact hLla _ _
    · congr 1; funext d; exact hLla _ _
  have hElim : ∀ src sm1?, eliminationAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := l' }) l' src sm1? =
      eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1? := by
    intro src sm1?
    unfold eliminationAuthorsForSourceInSnapshot
    rw [hAct]
    cases sm1? with
    | none => rfl
    | some r =>
      dsimp only
      congr 1; congr 1; congr 1; funext occ; exact hLla _ _
  have hElimDef : ∀ src, eliminationAuthorsForSourceInSnapshot (takeSnapshot { s with ledger := l' }) l' src =
      eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src := by
    intro src
    have : l'.sm1.find? (fun r => r.source == src) = s.ledger.sm1.find? (fun r => r.source == src) := by rw [h3]
    unfold eliminationAuthorsForSourceInSnapshot
    rw [this]
    exact hElim src _
  have hDefA : ∀ src pred, defectsAuthorsForSource (takeSnapshot { s with ledger := l' }) l' src pred =
      defectsAuthorsForSource (takeSnapshot s) s.ledger src pred := by
    intro src pred
    unfold defectsAuthorsForSource takeSnapshot
    dsimp only
    rw [h5]
    congr 1; congr 1
    · congr 1; funext d; exact hLla _ _
    · congr 1; funext br; congr 1; funext d; exact hLla _ _
  have hDefV : ∀ extra d, defectValid s.ledger extra d → defectValid l' extra d := by
    intro extra d ⟨hd1, hd2, hd3, hd4, hd5⟩
    refine ⟨by rw [h1]; exact hd1, by rw [h3]; exact hd2, by unfold occInLedger; rw [h4]; exact hd3, ?_, ?_⟩
    · intro r app rat attr hic
      obtain ⟨ha, hb, hc, hd⟩ := hd4 r app rat attr hic
      exact ⟨by rw [h1]; exact ha, hb, by unfold occInLedger; rw [h4]; exact hc, by rw [h2, hLla, hLla]; exact hd⟩
    · intro sc hsc
      obtain ⟨ha, hb, hc⟩ := hd5 sc hsc
      refine ⟨ha, fun sm1Rec hfind => by rw [h3] at hfind; exact hb sm1Rec hfind, ?_⟩
      cases sc with
      | eliminatedUpstream _ _ _ _ => rw [h2, hLla]; exact hc
      | deferredWithinBounds _ _ _ => rw [h2, hLla]; exact hc
      | ownerAcceptedRisk _ _ _ => rw [h2, hLla]; exact hc
  exact
    { repoEq := h1.trans hInv.repoEq
      ownershipEq := h2.trans hInv.ownershipEq
      branchNamesNodup := hInv.branchNamesNodup
      runIdsNodup := hInv.runIdsNodup
      nonTerminalChangesNodup := hInv.nonTerminalChangesNodup
      changeAuthorKeysNodup := by rw [h4]; exact hInv.changeAuthorKeysNodup
      sm1SourcesNodup := by rw [h3]; exact hInv.sm1SourcesNodup
      defectIdsNodup := by rw [h5]; exact hInv.defectIdsNodup
      sm1Valid := by
        intro r hr
        rw [h3] at hr
        obtain ⟨r1, r2, r3, r4⟩ := hInv.sm1Valid r hr
        refine ⟨by rw [h1]; exact r1, fun occ hocc => by unfold occInLedger; rw [h4]; exact r2 occ hocc, ?_, ?_⟩
        · cases hst : r.state with
          | defectDetected => trivial
          | deferredExpired _ trig =>
            rw [hst] at r3
            exact triggerOccInLedger_mono (fun cid hc => by rw [h4]; exact hc) r3
          | eliminationFalsified _ _ =>
            rw [hst] at r3; unfold occInLedger; rw [h4]; exact r3
          | eliminatedUpstream _ _ _ =>
            rw [hst] at r3; dsimp only; rw [h2, hElim]; exact r3
          | deferredActive _ _ _ =>
            rw [hst] at r3
            exact ⟨r3.1, r3.2.1, r3.2.2.1, by dsimp only; rw [h2, hElim]; exact r3.2.2.2⟩
          | ownerAcceptedRisk _ _ =>
            rw [hst] at r3; dsimp only; rw [h2, hElim, hDefA]; exact r3
          | reopenedByOwner _ _ _ =>
            rw [hst] at r3; dsimp only; rw [h2, hElim, hDefA, hDefA]; exact r3
        · intro wm hwm
          obtain ⟨w1, w2, w3⟩ := r4 wm hwm
          exact ⟨w1, w2, by dsimp only; rw [h2, hElim, hDefA]; exact w3⟩
      ejectedDefectsValid := fun d hd => by rw [h5] at hd; exact hDefV [] d (hInv.ejectedDefectsValid d hd)
      branchRunsValid := by
        intro b hb
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hInv.branchRunsValid b hb
        refine ⟨b1, by intro cid hc; rw [h4]; exact b2 cid hc,
                fun pol hp => by rw [h1]; exact b3 pol hp,
                fun c hc => by rw [h1, h4]; exact b4 c hc,
                fun d hd => ⟨(b5 d hd).1, hDefV _ d (b5 d hd).2⟩,
                fun k hk => by rw [h1]; exact b6 k hk, ?_, ?_, b9, ?_, b11⟩
        · intro p tgt hph
          obtain ⟨p1, p2, p3⟩ := b7 p tgt hph
          exact ⟨by rw [h1]; exact p1, p2, fun src forms ls cert ca hs rem ht => by
            dsimp only; rw [h2, hElimDef]; exact p3 src forms ls cert ca hs rem ht⟩
        · intro hne
          obtain ⟨s1, s2, s3⟩ := b8 hne
          refine ⟨s1, s2, fun p hp => ?_⟩
          obtain ⟨d, hfd, hauth⟩ := s3 p hp
          refine ⟨d, hfd, ?_⟩
          have hStgEq : stagedProposalAuthors { s with ledger := l' } b d p =
              stagedProposalAuthors s b d p := by
            unfold stagedProposalAuthors
            simp only [hElimDef, hLla]
          rw [h2, hStgEq]; exact hauth
        · intro hreq
          obtain ⟨sn, ha⟩ := b10 hreq
          exact ⟨sn, fun d hd => ⟨(ha d hd).1, by rw [h3]; exact (ha d hd).2⟩⟩
      escapesValid := fun esc hesc => by
        rw [h7] at hesc
        obtain ⟨e1, e2, e3⟩ := hInv.escapesValid esc hesc
        exact ⟨by rw [h1]; exact e1, by rw [h1]; exact e2, by rw [h6]; exact e3⟩
      pendingAgentSafe := hInv.pendingAgentSafe
      prePushSafe := by rw [h1]; exact hInv.prePushSafe
      recheckWF := hInv.recheckWF
      defectChangesInSeen := by
        intro d hd
        rw [h5] at hd
        obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d hd
        exact ⟨r, by rw [h3]; exact hr, hsr, hcov⟩
      sm1SeenNodup := by intro r hr; rw [h3] at hr; exact hInv.sm1SeenNodup r hr
      branchChangesNodup := hInv.branchChangesNodup
      settledSeqLe := hInv.settledSeqLe
      pendingMetaValid := by
        intro b hb p tgt hph
        obtain ⟨pm1, pm2, pm3, pm4, pm5⟩ := hInv.pendingMetaValid b hb p tgt hph
        refine ⟨pm1, pm2, ?_, pm4, fun src forms ls cert ca hs rem ht =>
          ⟨by rw [h1]; exact (pm5 src forms ls cert ca hs rem ht).1,
           by rw [h3]; exact (pm5 src forms ls cert ca hs rem ht).2⟩⟩
        generalize p.command = cmd at pm3 ⊢
        cases cmd <;> simp only [validatePendingEffectCommand, h1] at pm3 ⊢ <;> exact pm3
      custodyValid := hInv.custodyValid
      escapesOccInLedger := by
        intro esc hesc
        rw [h7] at hesc
        unfold occInLedger
        intro cid hcid
        rw [h4]
        exact hInv.escapesOccInLedger esc hesc cid hcid }

theorem lookupLedgerAuthors_extra_sub_empty
    {ownership : RepoOwnership} {s : KernelState} {b : BranchRunState} {occ : OccurrenceKey}
    (hInv : CoreInv ownership s) (hb : b ∈ s.branchRuns) :
    ∀ a ∈ lookupLedgerAuthors s.ledger occ (b.changes ++ b.ejectedChanges),
      a ∈ lookupLedgerAuthors s.ledger occ [] := by
  intro a ha
  rw [mem_lookupLedgerAuthors_iff] at ha ⊢
  rcases ha with hL | ⟨c, hcIn, hcOcc, haIn⟩
  · exact .inl hL
  · obtain ⟨_, rec, hfind, hmem⟩ := (hInv.branchRunsValid b hb).2.2.2.1 c hcIn
    exact .inl ⟨(c.changeId, rec), List.mem_of_find?_eq_some hfind, hcOcc, (nel_contains_iff_mem _ _).mp (hmem a haIn)⟩

theorem defectsAuthorsForSource_sub_activeAuthorsForSourceAcrossRuns
    {ownership : RepoOwnership} {s : KernelState}
    (hInv : CoreInv ownership s)
    (curBr : BranchRunState) (curDefs : List ChangeDefect)
    (src : DefectSource) (pred : ChangeDefect → Bool) :
    ∀ a ∈ defectsAuthorsForSource (takeSnapshot s) s.ledger src pred,
      a ∈ activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger curBr curDefs src := by
  intro a ha
  unfold defectsAuthorsForSource takeSnapshot at ha
  rw [mem_eraseDups_iff, List.mem_append] at ha
  have hFromDef : ∀ d ∈ s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects),
      d.source = src → a ∈ lookupLedgerAuthors s.ledger d.attributedChanges [] →
      a ∈ activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger curBr curDefs src := by
    intro d hd hsrc haL
    obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d hd
    rw [mem_lookupLedgerAuthors_iff] at haL
    rcases haL with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
    · have hcidIn : p.1 ∈ d.attributedChanges.changes.toList := (nel_contains_iff_mem _ _).mp hpOcc
      obtain ⟨occ, hoccIn, hoccHas⟩ := hcov p.1 hcidIn
      unfold activeAuthorsForSourceAcrossRuns
      rw [mem_eraseDups_iff]
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr (hsr.trans hsrc)⟩,
        List.mem_flatMap.mpr ⟨occ, hoccIn, ?_⟩⟩
      rw [mem_lookupLedgerAuthors_iff]
      exact .inl ⟨p, hpIn, hoccHas, haP⟩
    · cases h
  rcases ha with hEj | hBr
  · obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hEj
    rw [List.mem_filter] at hdF
    have h12 := (Bool.and_eq_true _ _).mp hdF.2
    exact hFromDef d (List.mem_append_left _ hdF.1) (beq_iff_eq.mp h12.1) haD
  · obtain ⟨b, hbIn, hdB⟩ := List.mem_flatMap.mp hBr
    obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hdB
    rw [List.mem_filter] at hdF
    have h12 := (Bool.and_eq_true _ _).mp hdF.2
    exact hFromDef d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbIn, hdF.1⟩))
      (beq_iff_eq.mp h12.1) (lookupLedgerAuthors_extra_sub_empty hInv hbIn a haD)

theorem eliminationAuthors_sub_activeAuthorsForSourceAcrossRuns
    {ownership : RepoOwnership} {s : KernelState}
    (hInv : CoreInv ownership s)
    (curBr : BranchRunState) (curDefs : List ChangeDefect)
    (src : DefectSource) (sm1? : Option SM1Record)
    (hsm1 : ∀ r, sm1? = some r → r ∈ s.ledger.sm1 ∧ r.source = src) :
    ∀ a ∈ eliminationAuthorsForSourceInSnapshot (takeSnapshot s) s.ledger src sm1?,
      a ∈ activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger curBr curDefs src := by
  intro a ha
  unfold eliminationAuthorsForSourceInSnapshot activeAuthorsForSourceInSnapshot takeSnapshot at ha
  rw [mem_eraseDups_iff, List.mem_append] at ha
  rcases ha with hActEj | hSeen
  · rw [mem_eraseDups_iff, List.mem_append] at hActEj
    have hFromDef : ∀ d ∈ s.ledger.ejectedDefects ++ s.branchRuns.flatMap (·.defects),
        d.source = src → a ∈ lookupLedgerAuthors s.ledger d.attributedChanges [] →
        a ∈ activeAuthorsForSourceAcrossRuns s.branchRuns s.ledger curBr curDefs src := by
      intro d hd hsrc haL
      obtain ⟨r, hr, hsr, hcov⟩ := hInv.defectChangesInSeen d hd
      rw [mem_lookupLedgerAuthors_iff] at haL
      rcases haL with ⟨p, hpIn, hpOcc, haP⟩ | ⟨_, h, _, _⟩
      · obtain ⟨occ, hoccIn, hoccHas⟩ := hcov p.1 ((nel_contains_iff_mem _ _).mp hpOcc)
        unfold activeAuthorsForSourceAcrossRuns
        rw [mem_eraseDups_iff]
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr (hsr.trans hsrc)⟩,
          List.mem_flatMap.mpr ⟨occ, hoccIn, ?_⟩⟩
        rw [mem_lookupLedgerAuthors_iff]
        exact .inl ⟨p, hpIn, hoccHas, haP⟩
      · cases h
    rcases hActEj with hAct | hEj
    · obtain ⟨b, hbF, hdB⟩ := List.mem_flatMap.mp hAct
      rw [List.mem_filter] at hbF
      obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hdB
      rw [List.mem_filter] at hdF
      exact hFromDef d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbF.1, hdF.1⟩))
        (beq_iff_eq.mp hdF.2) (lookupLedgerAuthors_extra_sub_empty hInv hbF.1 a haD)
    · obtain ⟨d, hdF, haD⟩ := List.mem_flatMap.mp hEj
      rw [List.mem_filter] at hdF
      exact hFromDef d (List.mem_append_left _ hdF.1) (beq_iff_eq.mp hdF.2) haD
  · cases hsm : sm1? with
    | none => rw [hsm] at hSeen; cases hSeen
    | some r =>
      rw [hsm] at hSeen
      obtain ⟨hr, hsr⟩ := hsm1 r hsm
      unfold activeAuthorsForSourceAcrossRuns
      rw [mem_eraseDups_iff]
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hsr⟩, hSeen⟩

end

end VandVCore.Proofs
