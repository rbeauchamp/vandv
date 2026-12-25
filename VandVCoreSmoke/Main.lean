module

import VandVCore

open VandVCore

def expectOk {ε α : Type} [Repr ε] (label : String) : Except ε α → Except String α
  | .ok a => .ok a
  | .error e => .error s!"[{label}] expected ok, got error: {reprStr e}"

def expectErr {ε α : Type} (label : String) : Except ε α → Except String ε
  | .error e => .ok e
  | .ok _ => .error s!"[{label}] expected error, got ok"

def assertTrue (label : String) (cond : Bool) : Except String Unit :=
  if cond then .ok () else .error s!"[{label}] assertion failed"

def stepAppended (label : String) (s : KernelState) (t : Nat) (ev : InputEvent) :
    Except String (KernelState × List EffectCommand) := do
  match ← expectOk label (step s t ev) with
  | .appended s' cmds => pure (s', cmds)
  | .idempotentNoOp _ => throw s!"[{label}] expected .appended, got .idempotentNoOp"

def stepRecorded
    (label : String)
    (s : KernelState)
    (log : List JournalEntry)
    (t : Nat)
    (ev : InputEvent) : Except String (KernelState × List JournalEntry × List EffectCommand) := do
  let (s', cmds) ← stepAppended label s t ev
  let entry : JournalEntry :=
    { seqNo := s'.seqNo
      repo := s'.ledger.repo
      timestampMs := t
      event := eraseToPersistedEvent ev }
  pure (s', log ++ [entry], cmds)

def getBr (label : String) (s : KernelState) (rid : RunId) : Except String BranchRunState :=
  match findBranchRunByRunId? s rid with
  | some br => .ok br
  | none => .error s!"[{label}] missing BranchRunState for {reprStr rid}"

def getPendingKey (label : String) (s : KernelState) (rid : RunId) : Except String IdempotencyKey := do
  let br ← getBr label s rid
  match br.phase with
  | .awaitingEffect p _ => pure p.idempotencyKey
  | other => throw s!"[{label}] expected awaitingEffect, got {reprStr other}"

def shaA : String := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def shaB : String := "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
def shaC : String := "cccccccccccccccccccccccccccccccccccccccc"
def shaD : String := "dddddddddddddddddddddddddddddddddddddddd"
def shaE : String := "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"

def cleanGitRaw : RawGitStatusPayload :=
  ⟨true, false, [], false, false, false⟩

def mkPolicy
    (label : String)
    (noSurface : String := "park")
    (noCi : Bool := true)
    (disableProj : Bool := false)
    (churnThreshold : Nat := 3) : Except String TrustedPolicySnapshot := do
  let repo ← expectOk s!"{label}-repo" (RepoId.parse "owner/vandv-smoke")
  let trustedSha ← expectOk s!"{label}-sha" (CommitSha.parse shaA)
  let digest ← expectOk s!"{label}-dig" (PolicyDigest.parse "sha256:0123456789abcdef")
  let ctx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo := repo
      trustedDefaultBranch := "main"
      trustedCommitSha := trustedSha
      configDigest := digest
      prTemplateRegularBlob := false }
  let yamlStr :=
    String.intercalate "\n"
      [ "allow_repo_commands: true"
      , s!"disable_project_settings: {if disableProj then "true" else "false"}"
      , s!"no_ci: {if noCi then "true" else "false"}"
      , "ignore_patterns:"
      , "  - \"*.lock\""
      , "commands:"
      , "  verify: \"lake build --wfail\""
      , "  lint: \"make lint\""
      , "review:"
      , "  max_fix_rounds: 3"
      , "verify:"
      , "  max_fix_rounds: 3"
      , s!"  no_surface: {noSurface}"
      , "  open_claims: park"
      , "  tests_as_evidence:"
      , "    policy: forbid"
      , "lint:"
      , "  covered_by_verify: false"
      , "rebase:"
      , "  strategy: rebase"
      , "auto_fix:"
      , "  review: 3"
      , "  verify: 3"
      , "  lint: 3"
      , "  document: 3"
      , "  ci: 3"
      , s!"chronic_churn_threshold: {churnThreshold}" ]
  let decoded ← expectOk label (decodeRepoConfigYaml ctx (.content yamlStr))
  pure decoded.policy

def mkEntryRaw
    (runId : String)
    (csId : String)
    (branch : String)
    (headSha : String)
    (changes : List RawChangeEntry)
    (owners : List String := ["alice", "coord-1"])
    (humanOnly : Bool := false) : RawGateEntryRequest :=
  { repoId := "owner/vandv-smoke"
    changeSetId := csId
    runId := runId
    branch := branch
    defaultBranch := "main"
    submittedHeadSha := headSha
    repoOwners := owners
    humanOnlyGovernance := humanOnly
    changes := changes
    nestedGateContext := false
    closingRefs := [] }

def mkConfirmedFindingRaw
    (fid rid : String)
    (cids : List String)
    (cls : Option String)
    (fileScope : String)
    (ckey : String)
    (repair : Bool := false) : RawGateFinding :=
  { findingId := fid
    runId := rid
    category := "confirmed-defect"
    description := "Unvalidated boundary token accepted without verification"
    defectClass := cls
    scope := some ⟨"repo-file", fileScope, true⟩
    attributedChanges := cids
    rootCauses := [⟨"design", "Missing opaque boundary constructor"⟩]
    contentKey := ckey
    repairIntroduced := repair
    ruleFixTargetRepo := none
    flakeSource := ""
    carriesRiskAccept := false
    carriesClosure := false }

def enterToReviewRecorded
    (label : String)
    (s0 : KernelState)
    (log0 : List JournalEntry)
    (entry : GateEntryRequest)
    (pol : TrustedPolicySnapshot)
    (t0 : Nat) : Except String (KernelState × List JournalEntry) := do
  let (s1, log1, _) ← stepRecorded s!"{label}-enter" s0 log0 t0 (.enterChangeSet entry)
  let k1 ← getPendingKey s!"{label}-k1" s1 entry.runId
  let (s2, log2, _) ← stepRecorded s!"{label}-pol" s1 log1 (t0 + 1) (.effectCompleted k1 (.policyLoaded pol))
  let k2 ← getPendingKey s!"{label}-k2" s2 entry.runId
  let (s3, log3, _) ← stepRecorded s!"{label}-wt" s2 log2 (t0 + 2)
    (.effectCompleted k2 (.worktreePrepared "wt-1" entry.submittedHead .clean))
  let k3 ← getPendingKey s!"{label}-k3" s3 entry.runId
  let (s4, log4, _) ← stepRecorded s!"{label}-reb" s3 log3 (t0 + 3)
    (.effectCompleted k3 (.rebaseCompleted entry.submittedHead .clean true true []))
  pure (s4, log4)

def completeCleanSweepRecorded
    (label : String)
    (s0 : KernelState)
    (log0 : List JournalEntry)
    (pol : TrustedPolicySnapshot)
    (rid : RunId)
    (head : CommitSha)
    (t0 : Nat) : Except String (KernelState × List JournalEntry) := do
  let revRep ← expectOk s!"{label}-rev-rep"
    (ReviewStepReport.construct pol head ["src/Auth.lean"] ["src/Auth.lean"] [])
  let (s1, log1, _) ← stepRecorded s!"{label}-rev" s0 log0 t0 (.reviewStepReported rid revRep)
  let (s2, log2, _) ← stepRecorded s!"{label}-doc" s1 log1 (t0 + 1) (.cleanStepCompleted rid .document head)
  let verRep ← expectOk s!"{label}-ver-rep"
    (decodeVerifyOutput pol ⟨true, head.value, "go", none, [⟨"machine-checked", false, "lake build passed", none, false⟩], [], false⟩)
  let (s3, log3, _) ← stepRecorded s!"{label}-ver" s2 log2 (t0 + 2) (.verifyStepReported rid verRep)
  let (s4, log4, _) ← stepRecorded s!"{label}-lint" s3 log3 (t0 + 3) (.cleanStepCompleted rid .lint head)
  pure (s4, log4)

def publishNoCiRecorded
    (label : String)
    (s0 : KernelState)
    (log0 : List JournalEntry)
    (rid : RunId)
    (head : CommitSha)
    (prRefStr : String)
    (t0 : Nat) : Except String (KernelState × List JournalEntry) := do
  let prRef ← expectOk s!"{label}-prref" (PullRequestRef.parse prRefStr)
  let plan ← expectOk s!"{label}-plan" <|
    decodePrePushSafetyPlan
      { proposedHeadSha := head.value
        expectedRemoteHeadSha := some shaA
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := s!"refs/vandv/archive/{label}"
        gitStatus := cleanGitRaw }
  let kFacts ← getPendingKey s!"{label}-kfacts" s0 rid
  let (s1, log1, _) ← stepRecorded s!"{label}-facts" s0 log0 t0 (.effectCompleted kFacts (.publishFactsReady plan none))
  let kPush ← getPendingKey s!"{label}-kpush" s1 rid
  let (s2, log2, _) ← stepRecorded s!"{label}-push" s1 log1 (t0 + 1) (.effectCompleted kPush (.pushSucceeded head))
  let kPr ← getPendingKey s!"{label}-kpr" s2 rid
  let (s3, log3, _) ← stepRecorded s!"{label}-pr" s2 log2 (t0 + 2)
    (.effectCompleted kPr (.pullRequestPublished prRef "main" head true true))
  let kClean ← getPendingKey s!"{label}-kclean" s3 rid
  let (s4, log4, _) ← stepRecorded s!"{label}-clean" s3 log3 (t0 + 3)
    (.reconcilePendingEffect kClean .worktreeMissing)
  pure (s4, log4)

def checkCleanPassAndProjections : Except String Unit := do
  let pol ← mkPolicy "clean-pol" "park" true false
  let entry1 ← expectOk "clean-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-clean-1" "cs-clean-1" "feat/clean-1" shaB
      [⟨"chg-clean-1", "Implement boundary token parser with formal proof", ["author-1"]⟩])
  let s0 := init entry1.ownership
  let (s1, log1) ← enterToReviewRecorded "clean" s0 [] entry1 pol 1000
  let stWorking := projectBranchStatus s1 "feat/clean-1"
  assertTrue "clean-liveness-working" (stWorking.liveness == .working)
  assertTrue "clean-has-gate" stWorking.hasGate
  assertTrue "clean-awaiting-agent" stWorking.awaitingAgent
  assertTrue "clean-active-review" (stWorking.activeStep == some .review)
  assertTrue "clean-recovery-worktree" (projectPendingRecovery s1 entry1.runId == .probeWorktreeAndResume)
  assertTrue "clean-obligations-nonempty" (!(projectPendingObligations s1 entry1.runId).isEmpty)
  let jsonStr := renderJson (stWorking.toJson 6000)
  let _ ← expectOk "clean-status-json-roundtrip" (parseJson jsonStr)
  let dupEntry ← expectOk "clean-dup-branch" <|
    decodeGateEntryRequest (mkEntryRaw "run-clean-dup" "cs-clean-dup" "feat/clean-1" shaB
      [⟨"chg-clean-dup", "Contending changeset on same active branch", ["author-2"]⟩])
  let rejDup ← expectErr "clean-failfast-same-branch" (step s1 1010 (.enterChangeSet dupEntry))
  match rejDup with
  | .branchHasNonTerminalRun _ _ => pure ()
  | other => throw s!"[clean-failfast] expected branchHasNonTerminalRun, got {reprStr other}"
  let parEntry ← expectOk "clean-par-branch" <|
    decodeGateEntryRequest (mkEntryRaw "run-par-1" "cs-par-1" "feat/parallel-1" shaB
      [⟨"chg-par-1", "Independent parallel branch runs concurrently", ["author-2"]⟩])
  let (sPar, _) ← stepAppended "clean-par-enter" s1 1010 (.enterChangeSet parEntry)
  assertTrue "clean-par-recovery-pending" <|
    match projectPendingRecovery sPar parEntry.runId with
    | .probePendingEffect _ => true
    | _ => false
  let (sSwept, log2) ← completeCleanSweepRecorded "clean" s1 log1 pol entry1.runId entry1.submittedHead 2000
  let (sDone, log3) ← publishNoCiRecorded "clean" sSwept log2 entry1.runId entry1.submittedHead "pr#101" 3000
  let brDone ← getBr "clean-br-done" sDone entry1.runId
  assertTrue "clean-phase-cleanPass" <|
    match brDone.phase with
    | .cleanPass _ (some _) => true
    | _ => false
  let receipt := projectAuditReceipt sDone entry1.runId
  assertTrue "clean-receipt-passed" (receipt.passed && !receipt.passedWithOverride && receipt.validatedHead == some entry1.submittedHead)
  assertTrue "clean-recovery-none" (projectPendingRecovery sDone entry1.runId == .noneRequired)
  let settledKey ← match brDone.settledEffects.head? with
    | some k => pure k
    | none => throw "[clean] missing settled key"
  let dupDisp ← expectOk "clean-idempotent-effect" (step sDone 3100 (.effectCompleted settledKey .worktreeCleaned))
  assertTrue "clean-idempotent-noop" (!dupDisp.shouldAppendJournal && dupDisp.state == sDone)
  let dupRec ← expectOk "clean-idempotent-reconcile" (step sDone 3101 (.reconcilePendingEffect settledKey .worktreeMissing))
  assertTrue "clean-idempotent-reconcile-noop" (!dupRec.shouldAppendJournal && dupRec.state == sDone)
  let fv := projectFVMetrics sDone
  assertTrue "clean-fv-pass1" (fv.totalPassedChangeSets == 1 && fv.pass1CleanChangeSets == 1 && fv.totalChangesObserved == 1)
  let rolling := projectRollingFVMetrics sDone log3 (3000 + 2 * millisPerDay)
  assertTrue "clean-rolling-7d" (rolling.window7d.changesEntered == 1 && rolling.window7d.confirmedDefectsObserved == 0)
  let rollingOld := projectRollingFVMetrics sDone log3 (3000 + 20 * millisPerDay)
  assertTrue "clean-rolling-7d-vs-30d" (rollingOld.window7d.changesEntered == 0 && rollingOld.window30d.changesEntered == 1)

def check408SiblingVsDistinctExpiry : Except String Unit := do
  let pol ← mkPolicy "408-pol" "park" true false
  let headB ← expectOk "408-hb" (CommitSha.parse shaB)
  let headC ← expectOk "408-hc" (CommitSha.parse shaC)
  let headD ← expectOk "408-hd" (CommitSha.parse shaD)
  let author1 ← expectOk "408-a1" (ActorId.parse "author-1")
  let checker1 ← expectOk "408-c1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "408-f1" (ActorId.parse "fixer-1")
  let entry1 ← expectOk "408-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-408-1" "cs-408-1" "feat/408-a" shaB
      [⟨"chg-408-1", "Harden parser boundary checks across tokens", ["author-1"]⟩])
  let s0 := init entry1.ownership
  let (sRev, _) ← enterToReviewRecorded "408-a" s0 [] entry1 pol 100
  let f1 ← expectOk "408-f1" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-408-1" "run-408-1" ["chg-408-1"]
      (some "unvalidated-boundary-input") "src/parser.lean" "tok-1" false)
  let rep1 ← expectOk "408-rep1" (ReviewStepReport.construct pol headB ["src/parser.lean"] ["src/parser.lean"] [f1])
  let (sRca, _) ← stepAppended "408-rev1" sRev 110 (.reviewStepReported entry1.runId rep1)
  let brRca ← getBr "408-br-rca" sRca entry1.runId
  let defId1 ← match brRca.defects.head? with | some d => pure d.defectId | none => throw "[408] missing defect 1"
  let checkerProof ← expectOk "408-cp" (AuthorityProof.mintIndependentChecker entry1.repo checker1 .independentChecker .unattendedAutomation [author1])
  let prop1 : ClosureProposal :=
    { defectId := defId1
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .independentChecker checkerProof
      fixerActor := some fixer1 }
  let (sRepairWait, _) ← stepAppended "408-prop1" sRca 120 (.submitClosureProposals entry1.runId (NonEmptyList.singleton prop1))
  let sm1PreCommit ← match sRepairWait.ledger.sm1.head? with | some r => pure r | none => throw "[408] missing sm1"
  assertTrue "408-no-premature-sm1-mutation" (sm1PreCommit.state == .defectDetected)
  let kRep ← getPendingKey "408-krep" sRepairWait entry1.runId
  let (sAfterRep, _) ← stepAppended "408-rep-land" sRepairWait 130
    (.effectCompleted kRep (.repairCommitLanded headC .clean fixer1 ["src/parser.lean"]))
  let brAfterRep ← getBr "408-br-after-rep" sAfterRep entry1.runId
  assertTrue "408-monotonic-fixer-recorded" (brAfterRep.changes.all fun c => c.authorsAndFixers.contains fixer1)
  let kReb2 ← getPendingKey "408-kreb2" sAfterRep entry1.runId
  let (sRev2, _) ← stepAppended "408-reb2" sAfterRep 140 (.effectCompleted kReb2 (.rebaseCompleted headC .clean true true []))
  let (sClean1, _) ← completeCleanSweepRecorded "408-resweep1" sRev2 [] pol entry1.runId headC 150
  let sm1PostCommit ← match sClean1.ledger.sm1.head? with | some r => pure r | none => throw "[408] missing sm1 post"
  assertTrue "408-committed-deferredActive" <|
    match sm1PostCommit.state with
    | .deferredActive _ _ _ => true
    | _ => false
  let (sDone1, _) ← publishNoCiRecorded "408-pub1" sClean1 [] entry1.runId headC "pr#408-1" 160
  let entrySib ← expectOk "408-e-sib" <|
    decodeGateEntryRequest (mkEntryRaw "run-408-sib" "cs-408-sib" "feat/408-sib" shaC
      [⟨"chg-408-1", "Second pass sibling defect on same change identity", ["author-1"]⟩])
  let (sRevSib, _) ← enterToReviewRecorded "408-sib" sDone1 [] entrySib pol 200
  let fSib ← expectOk "408-fsib" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-408-sib" "run-408-sib" ["chg-408-1"]
      (some "unvalidated-boundary-input") "src/parser.lean" "tok-sib-2" false)
  let repSib ← expectOk "408-repsib" (ReviewStepReport.construct pol headC ["src/parser.lean"] ["src/parser.lean"] [fSib])
  let (sRcaSib, _) ← stepAppended "408-rev-sib" sRevSib 210 (.reviewStepReported entrySib.runId repSib)
  let sm1AfterSib ← match sRcaSib.ledger.sm1.head? with | some r => pure r | none => throw "[408] missing sm1 sib"
  assertTrue "408-same-change-sibling-stays-deferredActive" <|
    match sm1AfterSib.state with
    | .deferredActive _ _ _ => true
    | _ => false
  let brSib ← getBr "408-br-sib" sRcaSib entrySib.runId
  let defIdSib ← match brSib.defects.head? with | some d => pure d.defectId | none => throw "[408] missing sib defect"
  let propSib : ClosureProposal :=
    { defectId := defIdSib
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .independentChecker checkerProof
      fixerActor := some fixer1 }
  let (sSibRepair, _) ← stepAppended "408-sib-attaches" sRcaSib 220
    (.submitClosureProposals entrySib.runId (NonEmptyList.singleton propSib))
  let brSibRepair ← getBr "408-br-sib-rep" sSibRepair entrySib.runId
  assertTrue "408-sib-dispatched-repair" <|
    match brSibRepair.phase with
    | .awaitingEffect _ (.afterRepairCommit _ _ _) => true
    | _ => false
  let entry2 ← expectOk "408-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-408-2" "cs-408-2" "feat/408-b" shaD
      [⟨"chg-408-2", "Distinct change triggering recurrence expiry on same source", ["author-2"]⟩])
  let (sRevDistinct, _) ← enterToReviewRecorded "408-b" sDone1 [] entry2 pol 300
  let f2 ← expectOk "408-f2" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-408-2" "run-408-2" ["chg-408-2"]
      (some "unvalidated-boundary-input") "src/parser.lean" "tok-distinct" false)
  let rep2 ← expectOk "408-rep2" (ReviewStepReport.construct pol headD ["src/parser.lean"] ["src/parser.lean"] [f2])
  let (sRca2, _) ← stepAppended "408-rev-distinct" sRevDistinct 310 (.reviewStepReported entry2.runId rep2)
  let sm1Expired ← match sRca2.ledger.sm1.head? with | some r => pure r | none => throw "[408] missing sm1 exp"
  assertTrue "408-distinct-change-expires-deferral" <|
    match sm1Expired.state with
    | .deferredExpired _ (.recurrenceOnDistinctChange _) => true
    | _ => false
  let _ ← expectErr "408-irreversible-deferral" <|
    sm1ApplyDeferredWithinBounds sm1Expired (OccurrenceKey.singleton (← expectOk "408-cid2" (ChangeId.parse "chg-408-2"))) false
      (NonEmptyList.singleton .proportionality) checkerProof.toAuditRecord

def check409VerifyNoGoZeroFindingIsolation : Except String Unit := do
  let pol ← mkPolicy "409-pol" "park" true false
  let headB ← expectOk "409-hb" (CommitSha.parse shaB)
  let entry ← expectOk "409-e" <|
    decodeGateEntryRequest (mkEntryRaw "run-409" "cs-409" "feat/409" shaB
      [⟨"chg-409", "Verify zero-finding no-go does not pollute SM1 ledger", ["author-1"]⟩])
  let (sRev, _) ← enterToReviewRecorded "409" (init entry.ownership) [] entry pol 100
  let revRep ← expectOk "409-rev" (ReviewStepReport.construct pol headB ["src/Main.lean"] ["src/Main.lean"] [])
  let (sDoc, _) ← stepAppended "409-step-rev" sRev 110 (.reviewStepReported entry.runId revRep)
  let (sVer, _) ← stepAppended "409-step-doc" sDoc 120 (.cleanStepCompleted entry.runId .document headB)
  let noGoRep : VerifyStepReport :=
    { headSha := headB
      verdict := .noGo [.fail "command exited 1 without structured defect"]
      findings := []
      unexpectedTestsDetected := false }
  let (sParked, _) ← stepAppended "409-ver-nogo" sVer 130 (.verifyStepReported entry.runId noGoRep)
  assertTrue "409-sm1-unchanged" (sParked.ledger.sm1 == sVer.ledger.sm1 && sParked.ledger.sm1.isEmpty)
  let brParked ← getBr "409-br" sParked entry.runId
  assertTrue "409-parked-protocol-violation" <|
    match brParked.phase with
    | .parkedForOwner rs (.resumeSweepStep .verify _ _) =>
      rs.toList.any fun | .checkerProtocolViolation .verify _ => true | _ => false
    | _ => false

def check420VerifyNoSurfaceOwnerClear : Except String Unit := do
  let pol ← mkPolicy "420-pol" "park" true false
  let headB ← expectOk "420-hb" (CommitSha.parse shaB)
  let alice ← expectOk "420-alice" (ActorId.parse "alice")
  let author1 ← expectOk "420-a1" (ActorId.parse "author-1")
  let entry ← expectOk "420-e" <|
    decodeGateEntryRequest (mkEntryRaw "run-420" "cs-420" "feat/420" shaB
      [⟨"chg-420", "Verify owner approval clears verify no-surface recheck step", ["author-1"]⟩])
  let (sRev, _) ← enterToReviewRecorded "420" (init entry.ownership) [] entry pol 100
  let revRep ← expectOk "420-rev" (ReviewStepReport.construct pol headB ["README.md"] ["README.md"] [])
  let (sDoc, _) ← stepAppended "420-step-rev" sRev 110 (.reviewStepReported entry.runId revRep)
  let (sVer, _) ← stepAppended "420-step-doc" sDoc 120 (.cleanStepCompleted entry.runId .document headB)
  let noSurfRep ← expectOk "420-nosurf" (decodeVerifyOutput pol ⟨true, shaB, "no-surface", none, [], [], false⟩)
  let (sParked, _) ← stepAppended "420-step-ver" sVer 130 (.verifyStepReported entry.runId noSurfRep)
  let brParked ← getBr "420-br-parked" sParked entry.runId
  assertTrue "420-parked-clearVerifyNoSurface" <|
    match brParked.phase with
    | .parkedForOwner _ (.clearVerifyNoSurface _ rem) => rem.contains .verify && rem.contains .lint
    | _ => false
  let ownerProof ← expectOk "420-owner" (AuthorityProof.mintOwner entry.ownership alice .humanOwner .explicitInteractive [author1])
  let (sCleared, _) ← stepAppended "420-approve" sParked 140
    (.ownerDecided (some entry.runId) (.approveCleanNoSurface ownerProof))
  let brCleared ← getBr "420-br-cleared" sCleared entry.runId
  assertTrue "420-verify-cleared-to-lint" <|
    match brCleared.phase with
    | .sweeping .lint rem _ => !rem.contains .verify && rem == [.lint]
    | _ => false
  let (sAfterLint, _) ← stepAppended "420-lint-done" sCleared 150 (.cleanStepCompleted entry.runId .lint headB)
  let brFacts ← getBr "420-br-facts" sAfterLint entry.runId
  assertTrue "420-reaches-publish-facts" <|
    match brFacts.phase with
    | .awaitingEffect _ (.afterPublishFacts _) => true
    | _ => false

def checkO1CrossBranchPrincipalSwitching : Except String Unit := do
  let pol ← mkPolicy "o1-pol" "park" true false 2
  let headB ← expectOk "o1-hb" (CommitSha.parse shaB)
  let headC ← expectOk "o1-hc" (CommitSha.parse shaC)
  let alice ← expectOk "o1-alice" (ActorId.parse "alice")
  let bob ← expectOk "o1-bob" (ActorId.parse "bob")
  let fixer1 ← expectOk "o1-fx" (ActorId.parse "fixer-1")
  let rat ← expectOk "o1-rat" (NonVacuousRationale.parse "Accepting bounded legacy risk while replacement lands")
  let entry1 ← expectOk "o1-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-o1-b1" "cs-o1-b1" "feat/o1-b1" shaB
      [⟨"chg-o1-1", "Branch one authored by alice hitting shared source", ["alice"]⟩]
      ["alice", "coord-1"] false)
  let (sRev1, _) ← enterToReviewRecorded "o1-b1" (init entry1.ownership) [] entry1 pol 100
  let f1 ← expectOk "o1-f1" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-o1-1" "run-o1-b1" ["chg-o1-1"]
      (some "unvalidated-boundary-input") "src/edge.lean" "edge-1" false)
  let rep1 ← expectOk "o1-rep1" (ReviewStepReport.construct pol headB ["src/edge.lean"] ["src/edge.lean"] [f1])
  let (sRca1, _) ← stepAppended "o1-rev1" sRev1 110 (.reviewStepReported entry1.runId rep1)
  let br1 ← getBr "o1-br1" sRca1 entry1.runId
  let def1 ← match br1.defects.head? with | some d => pure d | none => throw "[o1] missing def1"
  let aliceHuman ← expectOk "o1-alice-human"
    (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [alice])
  let p1 : ClosureProposal :=
    { defectId := def1.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner aliceHuman }
  let (sAcc1, _) ← stepAppended "o1-acc1" sRca1 120 (.submitClosureProposals entry1.runId (NonEmptyList.singleton p1))
  let (sSwept1, _) ← completeCleanSweepRecorded "o1-sw1" sAcc1 [] pol entry1.runId headB 130
  let (sDone1, _) ← publishNoCiRecorded "o1-pub1" sSwept1 [] entry1.runId headB "pr#o1-1" 140
  let (sReopened, _) ← stepAppended "o1-reopen" sDone1 150
    (.ownerDecided none (.reopenAcceptedRisk aliceHuman def1.source rat))
  let entry2 ← expectOk "o1-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-o1-b2" "cs-o1-b2" "feat/o1-b2" shaB
      [⟨"chg-o1-2", "Branch two authored by bob hitting reopened source", ["bob"]⟩,
       ⟨"chg-o1-3", "Branch two sibling change triggering chronic churn", ["bob"]⟩]
      ["alice", "coord-1"] false)
  let (sRev2, _) ← enterToReviewRecorded "o1-b2" sReopened [] entry2 pol 200
  let f2a ← expectOk "o1-f2a" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-o1-2a" "run-o1-b2" ["chg-o1-2"]
      (some "unvalidated-boundary-input") "src/edge.lean" "edge-2a" false)
  let f2b ← expectOk "o1-f2b" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-o1-2b" "run-o1-b2" ["chg-o1-3"]
      (some "unvalidated-boundary-input") "src/edge.lean" "edge-2b" false)
  let rep2 ← expectOk "o1-rep2" (ReviewStepReport.construct pol headB ["src/edge.lean"] ["src/edge.lean"] [f2a, f2b])
  let (sRca2, _) ← stepAppended "o1-rev2" sRev2 210 (.reviewStepReported entry2.runId rep2)
  let br2 ← getBr "o1-br2" sRca2 entry2.runId
  let def2a ← match br2.defects.head? with | some d => pure d | none => throw "[o1] missing def2a"
  let aliceCoord ← expectOk "o1-alice-coord"
    (AuthorityProof.mintOwner entry1.ownership alice .authorizedOwnerCoordinator .explicitInteractive [bob])
  let badRiskProp : ClosureProposal :=
    { defectId := def2a.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner aliceCoord }
  let rejProp ← expectErr "o1-findingA-proposal" (step sRca2 220 (.submitClosureProposals entry2.runId (NonEmptyList.singleton badRiskProp)))
  assertTrue "o1-findingA-proposal-conflict" (rejProp == .authorityRejected (.authorFixerConflict "alice"))
  let checker1 ← expectOk "o1-ch1" (ActorId.parse "checker-1")
  let checkerProof ← expectOk "o1-cp" (AuthorityProof.mintIndependentChecker entry1.repo checker1 .independentChecker .unattendedAutomation [bob])
  let parkProp : ClosureProposal :=
    { defectId := def2a.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .keepStanding
      certifier := .independentChecker checkerProof }
  let (sParked2, _) ← stepAppended "o1-park2" sRca2 225 (.submitClosureProposals entry2.runId (NonEmptyList.singleton parkProp))
  let rejAccept ← expectErr "o1-findingA-ownerDec"
    (step sParked2 230 (.ownerDecided (some entry2.runId) (.acceptSystemicRisk aliceCoord def1.source rat)))
  assertTrue "o1-findingA-ownerDec-conflict" (rejAccept == .authorityRejected (.authorFixerConflict "alice"))
  let rejDir ← expectErr "o1-findingB-directRepair"
    (step sParked2 235 (.ownerDecided (some entry2.runId) (.directRepair aliceCoord .review fixer1 (some rat))))
  assertTrue "o1-findingB-directRepair-conflict" (rejDir == .authorityRejected (.authorFixerConflict "alice"))
  let rejExt ← expectErr "o1-findingB-resumeExternal"
    (step sParked2 240 (.ownerDecided (some entry2.runId) (.resumeAfterExternalFix aliceCoord headC .clean fixer1 ["src/edge.lean"] (some rat))))
  assertTrue "o1-findingB-resumeExternal-conflict" (rejExt == .authorityRejected (.authorFixerConflict "alice"))
  let _ ← expectOk "o1-valid-snapshot" (validatePersistedSnapshot entry1.ownership (takeSnapshot sParked2))

def checkCase80AcceptedRiskStandsOnChronicChurn : Except String Unit := do
  let pol ← mkPolicy "c80-pol" "park" true false 2
  let headB ← expectOk "c80-hb" (CommitSha.parse shaB)
  let headC ← expectOk "c80-hc" (CommitSha.parse shaC)
  let alice ← expectOk "c80-alice" (ActorId.parse "alice")
  let author1 ← expectOk "c80-a1" (ActorId.parse "author-1")
  let checker1 ← expectOk "c80-c1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "c80-f1" (ActorId.parse "fixer-1")
  let rat ← expectOk "c80-rat" (NonVacuousRationale.parse "Accepting recurring manual check for legacy boundary")
  let entry1 ← expectOk "c80-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-c80-1" "cs-c80-1" "feat/c80-1" shaB
      [⟨"chg-c80-1", "Initial defect accepted by human owner", ["author-1"]⟩])
  let (sRev1, _) ← enterToReviewRecorded "c80-1" (init entry1.ownership) [] entry1 pol 100
  let f1 ← expectOk "c80-f1" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-c80-1" "run-c80-1" ["chg-c80-1"]
      (some "unvalidated-boundary-input") "src/legacy.lean" "leg-1" false)
  let rep1 ← expectOk "c80-rep1" (ReviewStepReport.construct pol headB ["src/legacy.lean"] ["src/legacy.lean"] [f1])
  let (sRca1, _) ← stepAppended "c80-rev1" sRev1 110 (.reviewStepReported entry1.runId rep1)
  let br1 ← getBr "c80-br1" sRca1 entry1.runId
  let def1 ← match br1.defects.head? with | some d => pure d | none => throw "[c80] missing def1"
  let ownerProof ← expectOk "c80-owner" (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [author1])
  let p1 : ClosureProposal :=
    { defectId := def1.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner ownerProof }
  let (sAcc, _) ← stepAppended "c80-acc" sRca1 120 (.submitClosureProposals entry1.runId (NonEmptyList.singleton p1))
  let (sSw1, _) ← completeCleanSweepRecorded "c80-sw1" sAcc [] pol entry1.runId headB 130
  let (sDone1, _) ← publishNoCiRecorded "c80-pub1" sSw1 [] entry1.runId headB "pr#c80-1" 140
  let entry2 ← expectOk "c80-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-c80-2" "cs-c80-2" "feat/c80-2" shaB
      [⟨"chg-c80-2", "Second change hitting accepted risk source", ["author-2"]⟩,
       ⟨"chg-c80-3", "Third change exceeding churn threshold on accepted risk", ["author-2"]⟩])
  let (sRev2, _) ← enterToReviewRecorded "c80-2" sDone1 [] entry2 pol 200
  let f2 ← expectOk "c80-f2" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-c80-2" "run-c80-2" ["chg-c80-2"]
      (some "unvalidated-boundary-input") "src/legacy.lean" "leg-2" false)
  let f3 ← expectOk "c80-f3" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-c80-3" "run-c80-2" ["chg-c80-3"]
      (some "unvalidated-boundary-input") "src/legacy.lean" "leg-3" false)
  let rep2 ← expectOk "c80-rep2" (ReviewStepReport.construct pol headB ["src/legacy.lean"] ["src/legacy.lean"] [f2, f3])
  let (sRca2, _) ← stepAppended "c80-rev2" sRev2 210 (.reviewStepReported entry2.runId rep2)
  let sm1Standing ← match sRca2.ledger.sm1.head? with | some r => pure r | none => throw "[c80] missing sm1"
  assertTrue "c80-remains-ownerAcceptedRisk" <|
    match sm1Standing.state with
    | .ownerAcceptedRisk _ _ => true
    | _ => false
  assertTrue "c80-not-chronic-while-accepted" (!sm1Standing.isChronicChurnActive && sm1Standing.totalDistinctOccurrences == 3)
  let br2 ← getBr "c80-br2" sRca2 entry2.runId
  let checkerProof ← expectOk "c80-cp" (AuthorityProof.mintIndependentChecker entry1.repo checker1 .independentChecker .unattendedAutomation [author1])
  let keepProps ← match NonEmptyList.ofList? (br2.defects.map fun d =>
      { defectId := d.defectId
        instanceAction := .fixedBeforeLanding
        systemicAction := .keepStanding
        certifier := .independentChecker checkerProof
        fixerActor := some fixer1 : ClosureProposal }) with
    | some nel => pure nel
    | none => throw "[c80] missing br2 defects"
  let (sRepWait, _) ← stepAppended "c80-keep-standing" sRca2 220 (.submitClosureProposals entry2.runId keepProps)
  let kRep ← getPendingKey "c80-krep" sRepWait entry2.runId
  let (sAfterRep, _) ← stepAppended "c80-rep-done" sRepWait 230
    (.effectCompleted kRep (.repairCommitLanded headC .clean fixer1 ["src/legacy.lean"]))
  let kReb ← getPendingKey "c80-kreb" sAfterRep entry2.runId
  let (sRev2b, _) ← stepAppended "c80-reb2" sAfterRep 240 (.effectCompleted kReb (.rebaseCompleted headC .clean true true []))
  let (sClean2, _) ← completeCleanSweepRecorded "c80-sw2" sRev2b [] pol entry2.runId headC 250
  let (sDone2, _) ← publishNoCiRecorded "c80-pub2" sClean2 [] entry2.runId headC "pr#c80-2" 260
  let reopenRat ← expectOk "c80-reopen-rat" (NonVacuousRationale.parse "Scoped harm materially worsened so risk is reopened")
  let (sReopened, _) ← stepAppended "c80-explicit-reopen" sDone2 270
    (.ownerDecided none (.reopenAcceptedRisk ownerProof def1.source reopenRat))
  let sm1Reopened ← match sReopened.ledger.sm1.head? with | some r => pure r | none => throw "[c80] missing sm1 reopened"
  assertTrue "c80-reopened-explicitly" <|
    match sm1Reopened.state with
    | .reopenedByOwner _ _ _ => true
    | _ => false

def checkCase108InteractionDefectSplitOnEjection : Except String Unit := do
  let pol ← mkPolicy "c108-pol" "park" true false
  let headB ← expectOk "c108-hb" (CommitSha.parse shaB)
  let entry ← expectOk "c108-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-c108-1" "cs-c108-1" "feat/train-108" shaB
      [⟨"chg-a", "First change in two-change merge train", ["author-1"]⟩,
       ⟨"chg-b", "Second change interacting on shared flag parser", ["author-2"]⟩])
  let (sRev, _) ← enterToReviewRecorded "c108" (init entry.ownership) [] entry pol 100
  let fShared ← expectOk "c108-fshared" <|
    decodeGateFinding entry.repo (mkConfirmedFindingRaw "f-shared" "run-c108-1" ["chg-a", "chg-b"]
      none "src/flags.lean" "flag-collision" false)
  let rep ← expectOk "c108-rep" (ReviewStepReport.construct pol headB ["src/flags.lean"] ["src/flags.lean"] [fShared])
  let (sRca, _) ← stepAppended "c108-rev" sRev 110 (.reviewStepReported entry.runId rep)
  let cidA ← expectOk "c108-cidA" (ChangeId.parse "chg-a")
  let cidB ← expectOk "c108-cidB" (ChangeId.parse "chg-b")
  let dstCs ← expectOk "c108-dst" (ChangeSetId.parse "cs-c108-split-b")
  let (sEjected, _) ← stepAppended "c108-eject" sRca 120 (.ejectChange entry.runId cidB dstCs)
  let brAfterEject ← getBr "c108-br-after" sEjected entry.runId
  assertTrue "c108-kept-half-exists" (brAfterEject.changes.length == 1 && brAfterEject.defects.length == 1)
  let keptDef ← match brAfterEject.defects.head? with | some d => pure d | none => throw "[c108] missing kept def"
  assertTrue "c108-kept-only-chg-a" (keptDef.attributedChanges == OccurrenceKey.singleton cidA)
  assertTrue "c108-ejected-half-exists" (sEjected.ledger.ejectedDefects.length == 1)
  let ejDef ← match sEjected.ledger.ejectedDefects.head? with | some d => pure d | none => throw "[c108] missing ejected def"
  assertTrue "c108-ejected-only-chg-b" (ejDef.attributedChanges == OccurrenceKey.singleton cidB)
  assertTrue "c108-split-id-fresh" (ejDef.defectId != keptDef.defectId && (ejDef.defectId.value.splitOn "-split").length > 1)
  let entryB ← expectOk "c108-eB" <|
    decodeGateEntryRequest (mkEntryRaw "run-c108-b" "cs-c108-split-b" "feat/solo-b" shaB
      [⟨"chg-b", "Second change interacting on shared flag parser", ["author-2"]⟩])
  let (sBEntered, _) ← stepAppended "c108-enter-b" sEjected 130 (.enterChangeSet entryB)
  let brB ← getBr "c108-brB" sBEntered entryB.runId
  assertTrue "c108-split-transferred" (brB.defects.length == 1 && sBEntered.ledger.ejectedDefects.isEmpty)
  let transferredDef ← match brB.defects.head? with | some d => pure d | none => throw "[c108] missing transferred def"
  assertTrue "c108-transferred-matches" (transferredDef.defectId == ejDef.defectId && transferredDef.attributedChanges == OccurrenceKey.singleton cidB)
  let _ ← expectOk "c108-valid-snapshot" (validatePersistedSnapshot entry.ownership (takeSnapshot sBEntered))

def verifyAllPrefixReplaySplits
    (ownership : RepoOwnership)
    (fullState : KernelState)
    (log : List JournalEntry) : Except String Unit :=
  let rec go : Nat → Except String Unit
    | 0 => do
      let mid ← expectOk "replay-split-0-mid" (replayFull ownership [])
      let replayed ← expectOk "replay-split-0-tail" (replaySnapshot ownership (takeSnapshot mid) log)
      assertTrue "replay-split-0-eq" (replayed == fullState)
    | k + 1 => do
      let mid ← expectOk s!"replay-split-{k + 1}-mid" (replayFull ownership (log.take (k + 1)))
      let replayed ← expectOk s!"replay-split-{k + 1}-tail" (replaySnapshot ownership (takeSnapshot mid) (log.drop (k + 1)))
      assertTrue s!"replay-split-{k + 1}-eq" (replayed == fullState)
      go k
  go log.length

def checkReplayEquivalenceAndUpstreamVerify : Except String Unit := do
  let pol ← mkPolicy "rep-pol" "park" true false
  let headB ← expectOk "rep-hb" (CommitSha.parse shaB)
  let headC ← expectOk "rep-hc" (CommitSha.parse shaC)
  let headE ← expectOk "rep-he" (CommitSha.parse shaE)
  let author1 ← expectOk "rep-a1" (ActorId.parse "author-1")
  let checker1 ← expectOk "rep-c1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "rep-f1" (ActorId.parse "fixer-1")
  let entry1 ← expectOk "rep-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-rep-1" "cs-rep-1" "feat/rep-clean" shaB
      [⟨"chg-rep-1", "Clean change creating passed changeset for escape tracking", ["author-1"]⟩])
  let s0 := init entry1.ownership
  let (s1, log1) ← enterToReviewRecorded "rep-1" s0 [] entry1 pol 1000
  let (s2, log2) ← completeCleanSweepRecorded "rep-1" s1 log1 pol entry1.runId headB 2000
  let (s3, log3) ← publishNoCiRecorded "rep-1" s2 log2 entry1.runId headB "pr#rep-1" 3000
  let escId ← expectOk "rep-esc-id" (DefectId.parse "esc-rep-1")
  let escScope ← expectOk "rep-esc-sc" (SpecificScope.parseRepoFile "src/edge.lean" true)
  let escSrc ← expectOk "rep-esc-src" (DefectSource.construct entry1.repo (some .unvalidatedBoundaryInput) (some escScope))
  let escCid ← expectOk "rep-esc-cid" (ChangeId.parse "chg-rep-1")
  let escape : GateEscape :=
    { escapeId := escId
      repo := entry1.repo
      originChangeSetId := entry1.changeSetId
      attributedChanges := OccurrenceKey.singleton escCid
      source := escSrc
      description := "Post-landing edge escape traced strictly to chg-rep-1" }
  let (s4, log4, _) ← stepRecorded "rep-escape" s3 log3 4000 (.recordGateEscape escape)
  let entry2 ← expectOk "rep-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-rep-2" "cs-rep-2" "feat/rep-elim" shaB
      [⟨"chg-rep-2", "Eliminate boundary defect upstream with verified commit", ["author-1"]⟩])
  let (s5, log5) ← enterToReviewRecorded "rep-2" s4 log4 entry2 pol 5000
  let f2 ← expectOk "rep-f2" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-rep-2" "run-rep-2" ["chg-rep-2"]
      (some "unvalidated-boundary-input") "src/edge.lean" "elim-1" false)
  let rep2 ← expectOk "rep-rev2" (ReviewStepReport.construct pol headB ["src/edge.lean"] ["src/edge.lean"] [f2])
  let (s6, log6, _) ← stepRecorded "rep-rev2-step" s5 log5 5100 (.reviewStepReported entry2.runId rep2)
  let br6 ← getBr "rep-br6" s6 entry2.runId
  let def2 ← match br6.defects.head? with | some d => pure d | none => throw "[rep] missing def2"
  let checkerProof ← expectOk "rep-cp" (AuthorityProof.mintIndependentChecker entry1.repo checker1 .independentChecker .unattendedAutomation [author1])
  let propElim : ClosureProposal :=
    { defectId := def2.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeEliminatedUpstream (NonEmptyList.singleton .unrepresentableType) headE
      certifier := .independentChecker checkerProof
      fixerActor := some fixer1 }
  let (s7, log7, _) ← stepRecorded "rep-submit-elim" s6 log6 5200
    (.submitClosureProposals entry2.runId (NonEmptyList.singleton propElim))
  let kVerUp ← getPendingKey "rep-kverup" s7 entry2.runId
  let (s8, log8, _) ← stepRecorded "rep-verify-up" s7 log7 5300
    (.effectCompleted kVerUp (.upstreamCommitVerified headE true true))
  let kRep ← getPendingKey "rep-krep" s8 entry2.runId
  let (s9, log9, _) ← stepRecorded "rep-fix-land" s8 log8 5400
    (.effectCompleted kRep (.repairCommitLanded headC .clean fixer1 ["src/edge.lean"]))
  let kReb ← getPendingKey "rep-kreb" s9 entry2.runId
  let (s10, log10, _) ← stepRecorded "rep-reb2" s9 log9 5500
    (.effectCompleted kReb (.rebaseCompleted headC .clean true true []))
  let (s11, log11) ← completeCleanSweepRecorded "rep-resweep" s10 log10 pol entry2.runId headC 5600
  let kVerUp2 ← getPendingKey "rep-kverup2" s11 entry2.runId
  let (s12, log12, _) ← stepRecorded "rep-verify-up2" s11 log11 5700
    (.effectCompleted kVerUp2 (.upstreamCommitVerified headE true true))
  let (s13, log13) ← publishNoCiRecorded "rep-pub2" s12 log12 entry2.runId headC "pr#rep-2" 5800
  let br13 ← getBr "rep-br13" s13 entry2.runId
  assertTrue "rep-passed-with-closure" <|
    match br13.phase with
    | .passedWithClosure _ (some _) false => true
    | _ => false
  let fullReplayed ← expectOk "rep-full" (replayFull entry1.ownership log13)
  assertTrue "rep-full-matches-live" (fullReplayed == s13)
  verifyAllPrefixReplaySplits entry1.ownership s13 log13
  let otherActor ← expectOk "rep-other-owner" (ActorId.parse "mallory")
  let badOwnership : RepoOwnership :=
    { repo := entry1.repo, owners := NonEmptyList.singleton otherActor, humanOnlyGovernance := true }
  let _ ← expectErr "rep-wrong-ownership-rejected" (replaySnapshot badOwnership (takeSnapshot s13) [])
  let rolling := projectRollingFVMetrics s13 log13 10000
  assertTrue "rep-rolling-metrics"
    (rolling.lifetime.gateEscapeCount == 1 &&
     rolling.lifetime.standingEliminatedCount == 1 &&
     rolling.window7d.changesEntered == 2 &&
     rolling.window7d.confirmedDefectsObserved == 1 &&
     rolling.window7d.fixReworkRounds == 1 &&
     rolling.window7d.gateEscapes == 1)

def runAllChecks : Except String Unit := do
  checkCleanPassAndProjections
  check408SiblingVsDistinctExpiry
  check409VerifyNoGoZeroFindingIsolation
  check420VerifyNoSurfaceOwnerClear
  checkO1CrossBranchPrincipalSwitching
  checkCase80AcceptedRiskStandsOnChronicChurn
  checkCase108InteractionDefectSplitOnEjection
  checkReplayEquivalenceAndUpstreamVerify

public def main : IO UInt32 := do
  match runAllChecks with
  | .ok () =>
    IO.println "vandv-core-smoke: all 8 end-to-end kernel, replay, and projection suites passed"
    return 0
  | .error msg =>
    IO.eprintln s!"vandv-core-smoke FAILED: {msg}"
    return 1
