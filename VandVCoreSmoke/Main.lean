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
    (churnThreshold : Nat := 3)
    (protectedPaths : List String := []) : Except String TrustedPolicySnapshot := do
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
  let protLines : List String :=
    if protectedPaths.isEmpty then []
    else "protected_paths:" :: protectedPaths.map (fun p => s!"  - \"{p}\"")
  let yamlStr :=
    String.intercalate "\n"
      ([ "allow_repo_commands: true"
       , s!"disable_project_settings: {if disableProj then "true" else "false"}"
       , s!"no_ci: {if noCi then "true" else "false"}"
       , "ignore_patterns:"
       , "  - \"*.lock\"" ] ++ protLines ++
       [ "commands:"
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
       , s!"chronic_churn_threshold: {churnThreshold}" ])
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

def checkReg1ShippedExceptionStagedSystemic : Except String Unit := do
  let pol ← mkPolicy "reg1-pol" "park" true false
  let headB ← expectOk "reg1-hb" (CommitSha.parse shaB)
  let headE ← expectOk "reg1-he" (CommitSha.parse shaE)
  let alice ← expectOk "reg1-alice" (ActorId.parse "alice")
  let author1 ← expectOk "reg1-a1" (ActorId.parse "author-1")
  let rat ← expectOk "reg1-rat" (NonVacuousRationale.parse "Scoped exception while systemic fix lands cleanly")
  let entry1 ← expectOk "reg1-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg1-def" "cs-reg1-def" "feat/reg1-def" shaB
      [⟨"chg-reg1-1", "Exercise scoped exception paired with staged deferral", ["author-1"]⟩])
  let (sRev1, log1) ← enterToReviewRecorded "reg1-def" (init entry1.ownership) [] entry1 pol 100
  let f1 ← expectOk "reg1-f1" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-reg1-1" "run-reg1-def" ["chg-reg1-1"]
      (some "unvalidated-boundary-input") "src/exc1.lean" "exc-def-1" false)
  let rep1 ← expectOk "reg1-rep1" (ReviewStepReport.construct pol headB ["src/exc1.lean"] ["src/exc1.lean"] [f1])
  let (sRca1, log2, _) ← stepRecorded "reg1-rev1" sRev1 log1 110 (.reviewStepReported entry1.runId rep1)
  let brRca1 ← getBr "reg1-br1" sRca1 entry1.runId
  let def1 ← match brRca1.defects.head? with | some d => pure d | none => throw "[reg1] missing def1"
  let aliceHuman ← expectOk "reg1-owner" (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [author1])
  let pDef : ClosureProposal :=
    { defectId := def1.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .owner aliceHuman }
  let (sStaged1, log3, _) ← stepRecorded "reg1-sub-def" sRca1 log2 120
    (.submitClosureProposals entry1.runId (NonEmptyList.singleton pDef))
  let brStaged1 ← getBr "reg1-br-st1" sStaged1 entry1.runId
  assertTrue "reg1-staged-not-committed" (!brStaged1.stagedClosures.isEmpty && (sStaged1.ledger.sm1.all fun r => r.state == .defectDetected))
  let _ ← expectOk "reg1-snap-staged" (validatePersistedSnapshot entry1.ownership (takeSnapshot sStaged1))
  let (sReobs1, log4, _) ← stepRecorded "reg1-reobs-rev" sStaged1 log3 130 (.reviewStepReported entry1.runId rep1)
  let brReobs1 ← getBr "reg1-br-reobs1" sReobs1 entry1.runId
  assertTrue "reg1-reobs-excused-to-doc" <|
    match brReobs1.phase with
    | .sweeping .document _ _ => !brReobs1.stagedClosures.isEmpty
    | _ => false
  let (sDoc1, log5, _) ← stepRecorded "reg1-doc1" sReobs1 log4 140 (.cleanStepCompleted entry1.runId .document headB)
  let verRep1 ← expectOk "reg1-ver1"
    (decodeVerifyOutput pol ⟨true, shaB, "go", none, [⟨"machine-checked", false, "lake build passed", none, false⟩], [], false⟩)
  let (sVer1, log6, _) ← stepRecorded "reg1-ver1-step" sDoc1 log5 150 (.verifyStepReported entry1.runId verRep1)
  let (sLint1, log7, _) ← stepRecorded "reg1-lint1" sVer1 log6 160 (.cleanStepCompleted entry1.runId .lint headB)
  let brPub1 ← getBr "reg1-br-pub1" sLint1 entry1.runId
  assertTrue "reg1-def-committed-override" (brPub1.stagedClosures.isEmpty && brPub1.passedWithOverride)
  let (sDone1, log8) ← publishNoCiRecorded "reg1-pub1" sLint1 log7 entry1.runId headB "pr#reg1-1" 170
  let replayed1 ← expectOk "reg1-replay1" (replayFull entry1.ownership log8)
  assertTrue "reg1-replay1-eq" (replayed1 == sDone1)
  let entry2 ← expectOk "reg1-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg1-elim" "cs-reg1-elim" "feat/reg1-elim" shaB
      [⟨"chg-reg1-2", "Exercise approveScopedShippedException plus certifyOwnerElimination", ["author-1"]⟩])
  let (sRev2, _) ← enterToReviewRecorded "reg1-elim" (init entry2.ownership) [] entry2 pol 200
  let f2 ← expectOk "reg1-f2" <|
    decodeGateFinding entry2.repo (mkConfirmedFindingRaw "f-reg1-2" "run-reg1-elim" ["chg-reg1-2"]
      (some "unvalidated-boundary-input") "src/exc2.lean" "exc-elim-2" false)
  let rep2 ← expectOk "reg1-rep2" (ReviewStepReport.construct pol headB ["src/exc2.lean"] ["src/exc2.lean"] [f2])
  let (sRca2, _) ← stepAppended "reg1-rev2" sRev2 210 (.reviewStepReported entry2.runId rep2)
  let brRca2 ← getBr "reg1-br2" sRca2 entry2.runId
  let def2 ← match brRca2.defects.head? with | some d => pure d | none => throw "[reg1] missing def2"
  let checker1 ← expectOk "reg1-ch1" (ActorId.parse "checker-1")
  let checkerProof ← expectOk "reg1-cp" (AuthorityProof.mintIndependentChecker entry2.repo checker1 .independentChecker .unattendedAutomation [author1])
  let parkProp : ClosureProposal :=
    { defectId := def2.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .keepStanding
      certifier := .independentChecker checkerProof }
  let (sParked2, _) ← stepAppended "reg1-park2" sRca2 220 (.submitClosureProposals entry2.runId (NonEmptyList.singleton parkProp))
  let (sExc2, _) ← stepAppended "reg1-app-exc" sParked2 230
    (.ownerDecided (some entry2.runId) (.approveScopedShippedException aliceHuman def2.defectId rat))
  let (sCert2, _) ← stepAppended "reg1-cert-elim" sExc2 240
    (.ownerDecided (some entry2.runId) (.certifyOwnerElimination aliceHuman def2.source (NonEmptyList.singleton .formalProof) headE none))
  let kVerUp ← getPendingKey "reg1-kverup" sCert2 entry2.runId
  let (sReb2, _) ← stepAppended "reg1-verup" sCert2 250 (.effectCompleted kVerUp (.upstreamCommitVerified headE true true))
  let kReb2 ← getPendingKey "reg1-kreb2" sReb2 entry2.runId
  let (sSw2, _) ← stepAppended "reg1-reb2" sReb2 260 (.effectCompleted kReb2 (.rebaseCompleted headB .clean true true []))
  let (sReobs2, _) ← stepAppended "reg1-reobs2" sSw2 270 (.reviewStepReported entry2.runId rep2)
  let (sDoc2, _) ← stepAppended "reg1-doc2" sReobs2 280 (.cleanStepCompleted entry2.runId .document headB)
  let (sVer2, _) ← stepAppended "reg1-ver2" sDoc2 290 (.verifyStepReported entry2.runId verRep1)
  let (sLint2, _) ← stepAppended "reg1-lint2" sVer2 300 (.cleanStepCompleted entry2.runId .lint headB)
  let brPub2 ← getBr "reg1-br-pub2" sLint2 entry2.runId
  assertTrue "reg1-elim-committed" <|
    match brPub2.phase with
    | .awaitingEffect _ (.afterPublishFacts _) => brPub2.stagedClosures.isEmpty && brPub2.passedWithOverride
    | _ => false
  let _ ← expectOk "reg1-snap2" (validatePersistedSnapshot entry2.ownership (takeSnapshot sLint2))

def checkReg2Pass1FactualProtectedPath : Except String Unit := do
  let pol ← mkPolicy "reg2-pol" "park" true false 3 ["docs/POLICY.md"]
  let headB ← expectOk "reg2-hb" (CommitSha.parse shaB)
  let headC ← expectOk "reg2-hc" (CommitSha.parse shaC)
  let alice ← expectOk "reg2-alice" (ActorId.parse "alice")
  let author1 ← expectOk "reg2-a1" (ActorId.parse "author-1")
  let editor1 ← expectOk "reg2-ed1" (ActorId.parse "editor-1")
  let rat ← expectOk "reg2-rat" (NonVacuousRationale.parse "Approve protected policy doc update after review")
  let entry ← expectOk "reg2-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg2" "cs-reg2" "feat/reg2-prot" shaB
      [⟨"chg-reg2-1", "Pass-1 factual doc edit touching protected path", ["author-1"]⟩])
  let (sRev, _) ← enterToReviewRecorded "reg2" (init entry.ownership) [] entry pol 100
  let revRep ← expectOk "reg2-rev" (ReviewStepReport.construct pol headB ["docs/POLICY.md"] ["docs/POLICY.md"] [])
  let (sDoc, _) ← stepAppended "reg2-step-rev" sRev 110 (.reviewStepReported entry.runId revRep)
  let fRaw ← expectOk "reg2-f" <|
    decodeGateFinding entry.repo (mkConfirmedFindingRaw "f-reg2-1" "run-reg2" ["chg-reg2-1"]
      (some "unvalidated-boundary-input") "docs/POLICY.md" "doc-fact-1" false)
  let cf ← match fRaw with | .confirmedDefect c => pure c | _ => throw "[reg2] expected confirmedDefect"
  let rejMissing ← expectErr "reg2-missing-def"
    (step sDoc 115 (.pass1AutoEditReported entry.runId .document .documentFactualDefect headC ["docs/POLICY.md"] (some editor1) none))
  assertTrue "reg2-missing-def-err" (rejMissing == .factualPass1MissingDefect)
  let (sParked, _) ← stepAppended "reg2-prot-park" sDoc 120
    (.pass1AutoEditReported entry.runId .document .documentFactualDefect headC ["docs/POLICY.md"] (some editor1) (some cf))
  let brParked ← getBr "reg2-br-parked" sParked entry.runId
  assertTrue "reg2-defect-retained" (brParked.defects.length == 1 && sParked.ledger.sm1.length == 1)
  let _ ← expectOk "reg2-snap-parked" (validatePersistedSnapshot entry.ownership (takeSnapshot sParked))
  let aliceHuman ← expectOk "reg2-owner" (AuthorityProof.mintOwner entry.ownership alice .humanOwner .explicitInteractive [author1, editor1])
  let (sReb, _) ← stepAppended "reg2-approve-prot" sParked 130
    (.ownerDecided (some entry.runId) (.approveProtectedPathModification aliceHuman rat))
  let kReb ← getPendingKey "reg2-kreb" sReb entry.runId
  let (sSw2, _) ← stepAppended "reg2-reb2" sReb 140 (.effectCompleted kReb (.rebaseCompleted headC .clean true true []))
  let (sPostSw, _) ← completeCleanSweepRecorded "reg2-clean-resweep" sSw2 [] pol entry.runId headC 150
  let brPost ← getBr "reg2-br-post" sPostSw entry.runId
  assertTrue "reg2-parks-two-part-not-cleanpass" <|
    match brPost.phase with
    | .parkedForOwner rs (.resumeTwoPartClosure _ []) =>
      rs.toList.any fun | .missingTwoPartClosure _ => true | _ => false
    | _ => false

def checkReg3And4ParityAndPostRecurrenceElim : Except String Unit := do
  let pol ← mkPolicy "reg34-pol" "park" true false 3
  let headB ← expectOk "reg34-hb" (CommitSha.parse shaB)
  let headC ← expectOk "reg34-hc" (CommitSha.parse shaC)
  let headE ← expectOk "reg34-he" (CommitSha.parse shaE)
  let alice ← expectOk "reg34-alice" (ActorId.parse "alice")
  let coord1 ← expectOk "reg34-coord1" (ActorId.parse "coord-1")
  let author1 ← expectOk "reg34-a1" (ActorId.parse "author-1")
  let fixer1 ← expectOk "reg34-fx1" (ActorId.parse "fixer-1")
  let checker1 ← expectOk "reg34-ch1" (ActorId.parse "checker-1")
  let rat ← expectOk "reg34-rat" (NonVacuousRationale.parse "Accepting bounded cross-branch legacy risk explicitly")
  let entryB1 ← expectOk "reg3-eb1" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg3-b1" "cs-reg3-b1" "feat/reg3-b1" shaB
      [⟨"chg-reg3-1", "Branch one staging ownerAcceptedRisk certified by coordinator", ["author-1"]⟩])
  let (sRev1, _) ← enterToReviewRecorded "reg3-b1" (init entryB1.ownership) [] entryB1 pol 100
  let fB1 ← expectOk "reg3-fb1" <|
    decodeGateFinding entryB1.repo (mkConfirmedFindingRaw "f-reg3-1" "run-reg3-b1" ["chg-reg3-1"]
      (some "unvalidated-boundary-input") "src/shared.lean" "sh-1" false)
  let repB1 ← expectOk "reg3-repb1" (ReviewStepReport.construct pol headB ["src/shared.lean"] ["src/shared.lean"] [fB1])
  let (sRca1, _) ← stepAppended "reg3-rev1" sRev1 110 (.reviewStepReported entryB1.runId repB1)
  let br1 ← getBr "reg3-br1" sRca1 entryB1.runId
  let def1 ← match br1.defects.head? with | some d => pure d | none => throw "[reg3] missing def1"
  let coordProof ← expectOk "reg3-coord-proof"
    (AuthorityProof.mintOwner entryB1.ownership coord1 .authorizedOwnerCoordinator .explicitInteractive [author1])
  let pRiskB1 : ClosureProposal :=
    { defectId := def1.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner coordProof
      fixerActor := some fixer1 }
  let (sB1Staged, _) ← stepAppended "reg3-b1-stage" sRca1 120
    (.submitClosureProposals entryB1.runId (NonEmptyList.singleton pRiskB1))
  let entryB2 ← expectOk "reg3-eb2" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg3-b2" "cs-reg3-b2" "feat/reg3-b2" shaB
      [⟨"chg-reg3-2", "Branch two authored by coord-1 hitting shared source", ["coord-1"]⟩])
  let (sRev2, _) ← enterToReviewRecorded "reg3-b2" sB1Staged [] entryB2 pol 130
  let fB2 ← expectOk "reg3-fb2" <|
    decodeGateFinding entryB1.repo (mkConfirmedFindingRaw "f-reg3-2" "run-reg3-b2" ["chg-reg3-2"]
      (some "unvalidated-boundary-input") "src/shared.lean" "sh-2" false)
  let repB2 ← expectOk "reg3-repb2" (ReviewStepReport.construct pol headB ["src/shared.lean"] ["src/shared.lean"] [fB2])
  let (sPruned, _) ← stepAppended "reg3-b2-hits" sRev2 140 (.reviewStepReported entryB2.runId repB2)
  let br1After ← getBr "reg3-br1-after" sPruned entryB1.runId
  assertTrue "reg3a-pruned-sibling-risk" br1After.stagedClosures.isEmpty
  let _ ← expectOk "reg3a-snap-valid" (validatePersistedSnapshot entryB1.ownership (takeSnapshot sPruned))
  let entryB3 ← expectOk "reg3-eb3" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg3-b3" "cs-reg3-b3" "feat/reg3-b3" shaB
      [⟨"chg-reg3-3", "Branch three authored by author-1 hitting shared source", ["author-1"]⟩])
  let (sRev3, _) ← enterToReviewRecorded "reg3-b3" sB1Staged [] entryB3 pol 150
  let fB3 ← expectOk "reg3-fb3" <|
    decodeGateFinding entryB1.repo (mkConfirmedFindingRaw "f-reg3-3" "run-reg3-b3" ["chg-reg3-3"]
      (some "unvalidated-boundary-input") "src/shared.lean" "sh-3" false)
  let repB3 ← expectOk "reg3-repb3" (ReviewStepReport.construct pol headB ["src/shared.lean"] ["src/shared.lean"] [fB3])
  let (sRca3, _) ← stepAppended "reg3-b3-hits" sRev3 160 (.reviewStepReported entryB3.runId repB3)
  let br3 ← getBr "reg3-br3" sRca3 entryB3.runId
  let def3 ← match br3.defects.head? with | some d => pure d | none => throw "[reg3] missing def3"
  let pBadFixer : ClosureProposal :=
    { defectId := def3.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .keepStanding
      certifier := .independentChecker (← expectOk "reg3-cp3" (AuthorityProof.mintIndependentChecker entryB1.repo checker1 .independentChecker .unattendedAutomation [author1]))
      fixerActor := some coord1 }
  let rej3b ← expectErr "reg3b-coord-fixer-rejected"
    (step sRca3 170 (.submitClosureProposals entryB3.runId (NonEmptyList.singleton pBadFixer)))
  assertTrue "reg3b-conflict-err" (rej3b == .authorityRejected (.authorFixerConflict "coord-1"))
  let cidA ← expectOk "reg3c-ca" (ChangeId.parse "chg-reg3-a")
  let cidB ← expectOk "reg3c-cb" (ChangeId.parse "chg-reg3-b")
  let occAB := OccurrenceKey.normalize ⟨cidA, [cidB]⟩
  let splitDef : ChangeDefect :=
    { def1 with
      attributedChanges := OccurrenceKey.singleton cidA
      instanceClosure := some (.scopedShippedException entryB1.repo coordProof.toAuditRecord rat occAB) }
  let rej3c ← expectErr "reg3c-attr-changes-check"
    (checkDefectCertifiersCompatibility (fun o => o.contains cidB) [coord1] splitDef)
  assertTrue "reg3c-conflict-err" (rej3c == .authorityRejected (.authorFixerConflict "coord-1"))
  let entry4a ← expectOk "reg4-ea" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg4-1" "cs-reg4-1" "feat/reg4-1" shaB
      [⟨"chg-reg4-1", "First occurrence deferred cleanly on source", ["author-1"]⟩])
  let (s4Rev1, _) ← enterToReviewRecorded "reg4-1" (init entry4a.ownership) [] entry4a pol 200
  let f4a ← expectOk "reg4-f4a" <|
    decodeGateFinding entry4a.repo (mkConfirmedFindingRaw "f-reg4-1" "run-reg4-1" ["chg-reg4-1"]
      (some "unvalidated-boundary-input") "src/recur.lean" "rec-1" false)
  let rep4a ← expectOk "reg4-rep4a" (ReviewStepReport.construct pol headB ["src/recur.lean"] ["src/recur.lean"] [f4a])
  let (s4Rca1, _) ← stepAppended "reg4-rev1" s4Rev1 210 (.reviewStepReported entry4a.runId rep4a)
  let d4a ← match (← getBr "reg4-br1" s4Rca1 entry4a.runId).defects.head? with | some d => pure d | none => throw "[reg4] missing d4a"
  let cp4 ← expectOk "reg4-cp" (AuthorityProof.mintIndependentChecker entry4a.repo checker1 .independentChecker .unattendedAutomation [author1])
  let pDef4 : ClosureProposal :=
    { defectId := d4a.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .independentChecker cp4
      fixerActor := some fixer1 }
  let (s4RepW, _) ← stepAppended "reg4-sub1" s4Rca1 220 (.submitClosureProposals entry4a.runId (NonEmptyList.singleton pDef4))
  let k4Rep ← getPendingKey "reg4-krep" s4RepW entry4a.runId
  let (s4AfterRep, _) ← stepAppended "reg4-fix1" s4RepW 230 (.effectCompleted k4Rep (.repairCommitLanded headC .clean fixer1 ["src/recur.lean"]))
  let k4Reb ← getPendingKey "reg4-kreb" s4AfterRep entry4a.runId
  let (s4Sw1, _) ← stepAppended "reg4-reb1" s4AfterRep 240 (.effectCompleted k4Reb (.rebaseCompleted headC .clean true true []))
  let (s4Cl1, _) ← completeCleanSweepRecorded "reg4-cl1" s4Sw1 [] pol entry4a.runId headC 250
  let (s4Done1, _) ← publishNoCiRecorded "reg4-pub1" s4Cl1 [] entry4a.runId headC "pr#reg4-1" 260
  let entry4b ← expectOk "reg4-eb" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg4-2" "cs-reg4-2" "feat/reg4-2" shaB
      [⟨"chg-reg4-2", "Second change recurring and eliminating post-recurrence", ["author-1"]⟩])
  let (s4Rev2, _) ← enterToReviewRecorded "reg4-2" s4Done1 [] entry4b pol 300
  let f4b1 ← expectOk "reg4-f4b1" <|
    decodeGateFinding entry4a.repo (mkConfirmedFindingRaw "f-reg4-2a" "run-reg4-2" ["chg-reg4-2"]
      (some "unvalidated-boundary-input") "src/recur.lean" "rec-2a" false)
  let f4b2 ← expectOk "reg4-f4b2" <|
    decodeGateFinding entry4a.repo (mkConfirmedFindingRaw "f-reg4-2b" "run-reg4-2" ["chg-reg4-2"]
      (some "unvalidated-boundary-input") "src/recur.lean" "rec-2b" false)
  let rep4b ← expectOk "reg4-rep4b" (ReviewStepReport.construct pol headB ["src/recur.lean"] ["src/recur.lean"] [f4b1, f4b2])
  let (s4Rca2, _) ← stepAppended "reg4-rev2" s4Rev2 310 (.reviewStepReported entry4b.runId rep4b)
  let br4b ← getBr "reg4-br2" s4Rca2 entry4b.runId
  let (d4b1, d4b2) ← match br4b.defects with | [x, y] => pure (x, y) | _ => throw "[reg4] expected 2 defects"
  let aliceHuman4 ← expectOk "reg4-alice-h" (AuthorityProof.mintOwner entry4a.ownership alice .humanOwner .explicitInteractive [author1, fixer1])
  let pElim4 : ClosureProposal :=
    { defectId := d4b1.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeEliminatedUpstream (NonEmptyList.singleton .formalProof) headE
      certifier := .owner aliceHuman4
      fixerActor := some fixer1 }
  let pKeep4 : ClosureProposal :=
    { defectId := d4b2.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .keepStanding
      certifier := .owner aliceHuman4
      fixerActor := some fixer1 }
  let (s4VerUpWait, _) ← stepAppended "reg4-batch-post-recur" s4Rca2 320
    (.submitClosureProposals entry4b.runId ⟨pElim4, [pKeep4]⟩)
  let br4Wait ← getBr "reg4-br-wait" s4VerUpWait entry4b.runId
  assertTrue "reg4-post-recurrence-not-falsified" <|
    match br4Wait.phase with
    | .awaitingEffect _ (.afterVerifyUpstreamCommit _ _ _ _ _ _ _) => true
    | _ => false
  let f4bRep ← expectOk "reg4-f4b-rep" <|
    decodeGateFinding entry4a.repo (mkConfirmedFindingRaw "f-reg4-2r" "run-reg4-2" ["chg-reg4-2"]
      (some "unvalidated-boundary-input") "src/recur.lean" "rec-2r" true)
  let rep4bRep ← expectOk "reg4-rep4b-r" (ReviewStepReport.construct pol headB ["src/recur.lean"] ["src/recur.lean"] [f4b1, f4bRep])
  let (s4RcaRep, _) ← stepAppended "reg4-rev2-rep" s4Rev2 310 (.reviewStepReported entry4b.runId rep4bRep)
  let br4Rep ← getBr "reg4-br2-rep" s4RcaRep entry4b.runId
  let (dr1, dr2) ← match br4Rep.defects with | [x, y] => pure (x, y) | _ => throw "[reg4] expected 2 rep defects"
  let pElimR : ClosureProposal :=
    { defectId := dr1.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeEliminatedUpstream (NonEmptyList.singleton .formalProof) headE
      certifier := .owner aliceHuman4
      fixerActor := some fixer1
      churnAck := some rat }
  let pKeepR : ClosureProposal :=
    { defectId := dr2.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .keepStanding
      certifier := .owner aliceHuman4
      fixerActor := some fixer1 }
  let (s4ParkedUncomm, _) ← stepAppended "reg4-uncommitted-no-corrupt" s4RcaRep 320
    (.submitClosureProposals entry4b.runId ⟨pElimR, [pKeepR]⟩)
  assertTrue "reg4-committed-sm1-stays-deferredExpired" <|
    match findSM1? s4ParkedUncomm.ledger.sm1 dr1.source with
    | some sm =>
      match sm.state with
      | .deferredExpired _ _ => true
      | _ => false
    | none => false

def checkReg5Case108SplitDeferralAndException : Except String Unit := do
  let pol ← mkPolicy "reg5-pol" "park" true false
  let headB ← expectOk "reg5-hb" (CommitSha.parse shaB)
  let headC ← expectOk "reg5-hc" (CommitSha.parse shaC)
  let headD ← expectOk "reg5-hd" (CommitSha.parse shaD)
  let alice ← expectOk "reg5-alice" (ActorId.parse "alice")
  let author1 ← expectOk "reg5-a1" (ActorId.parse "author-1")
  let author2 ← expectOk "reg5-a2" (ActorId.parse "author-2")
  let checker1 ← expectOk "reg5-ch1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "reg5-fx1" (ActorId.parse "fixer-1")
  let rat ← expectOk "reg5-rat" (NonVacuousRationale.parse "Scoped exception on interaction defect before split")
  let entry ← expectOk "reg5-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg5-1" "cs-reg5-1" "feat/reg5-train" shaB
      [⟨"chg-r5-a", "First change in interaction defect train", ["author-1"]⟩,
       ⟨"chg-r5-b", "Second change in interaction defect train", ["author-2"]⟩])
  let (sRev, _) ← enterToReviewRecorded "reg5-1" (init entry.ownership) [] entry pol 100
  let fShared ← expectOk "reg5-fs" <|
    decodeGateFinding entry.repo (mkConfirmedFindingRaw "f-r5-shared" "run-reg5-1" ["chg-r5-a", "chg-r5-b"]
      (some "unvalidated-boundary-input") "src/inter.lean" "inter-1" false)
  let rep ← expectOk "reg5-rep" (ReviewStepReport.construct pol headB ["src/inter.lean"] ["src/inter.lean"] [fShared])
  let (sRca, _) ← stepAppended "reg5-rev" sRev 110 (.reviewStepReported entry.runId rep)
  let cidA ← expectOk "reg5-ca" (ChangeId.parse "chg-r5-a")
  let cidB ← expectOk "reg5-cb" (ChangeId.parse "chg-r5-b")
  let dstCs ← expectOk "reg5-dst" (ChangeSetId.parse "cs-reg5-solo-b")
  let (sEj, _) ← stepAppended "reg5-eject" sRca 120 (.ejectChange entry.runId cidB dstCs)
  let dA ← match (← getBr "reg5-brA" sEj entry.runId).defects.head? with | some d => pure d | none => throw "[reg5] missing dA"
  let cp ← expectOk "reg5-cp" (AuthorityProof.mintIndependentChecker entry.repo checker1 .independentChecker .unattendedAutomation [author1, author2])
  let pDefA : ClosureProposal :=
    { defectId := dA.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .independentChecker cp
      fixerActor := some fixer1 }
  let (sRepW, _) ← stepAppended "reg5-defA-sub" sEj 130 (.submitClosureProposals entry.runId (NonEmptyList.singleton pDefA))
  let kRepA ← getPendingKey "reg5-krepA" sRepW entry.runId
  let (sAfterRepA, _) ← stepAppended "reg5-fixA" sRepW 140 (.effectCompleted kRepA (.repairCommitLanded headC .clean fixer1 ["src/inter.lean"]))
  let kRebA ← getPendingKey "reg5-krebA" sAfterRepA entry.runId
  let (sSwA, _) ← stepAppended "reg5-rebA" sAfterRepA 150 (.effectCompleted kRebA (.rebaseCompleted headC .clean true true []))
  let (sClA, _) ← completeCleanSweepRecorded "reg5-clA" sSwA [] pol entry.runId headC 160
  let sm1AfterA ← match findSM1? sClA.ledger.sm1 dA.source with | some r => pure r | none => throw "[reg5] missing sm1"
  assertTrue "reg5-origin-occ-preserved" <|
    match sm1AfterA.state with
    | .deferredActive _ _ originOcc => originOcc == OccurrenceKey.normalize ⟨cidA, [cidB]⟩
    | _ => false
  let _ ← expectOk "reg5-snap-after-A" (validatePersistedSnapshot entry.ownership (takeSnapshot sClA))
  let (sDoneA, _) ← publishNoCiRecorded "reg5-pubA" sClA [] entry.runId headC "pr#reg5-a" 170
  let entryB ← expectOk "reg5-eB" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg5-b" "cs-reg5-solo-b" "feat/reg5-solo-b" shaB
      [⟨"chg-r5-b", "Second change in interaction defect train", ["author-2"]⟩])
  let (sRevB, _) ← enterToReviewRecorded "reg5-b" sDoneA [] entryB pol 200
  let fSplitB ← expectOk "reg5-fsb" <|
    decodeGateFinding entry.repo (mkConfirmedFindingRaw "f-r5-b" "run-reg5-b" ["chg-r5-b"]
      (some "unvalidated-boundary-input") "src/inter.lean" "inter-1" false)
  let repB ← expectOk "reg5-repB" (ReviewStepReport.construct pol headB ["src/inter.lean"] ["src/inter.lean"] [fSplitB])
  let (sRcaB, _) ← stepAppended "reg5-revB" sRevB 210 (.reviewStepReported entryB.runId repB)
  let dB ← match (← getBr "reg5-brB" sRcaB entryB.runId).defects.head? with | some d => pure d | none => throw "[reg5] missing dB"
  let pKeepB : ClosureProposal :=
    { defectId := dB.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .keepStanding
      certifier := .independentChecker cp
      fixerActor := some fixer1 }
  let (sRepWB, _) ← stepAppended "reg5-keepB-sub" sRcaB 220 (.submitClosureProposals entryB.runId (NonEmptyList.singleton pKeepB))
  let kRepB ← getPendingKey "reg5-krepB" sRepWB entryB.runId
  let (sAfterRepB, _) ← stepAppended "reg5-fixB" sRepWB 230 (.effectCompleted kRepB (.repairCommitLanded headD .clean fixer1 ["src/inter.lean"]))
  let kRebB ← getPendingKey "reg5-krebB" sAfterRepB entryB.runId
  let (sSwB, _) ← stepAppended "reg5-rebB" sAfterRepB 240 (.effectCompleted kRebB (.rebaseCompleted headD .clean true true []))
  let (sClB, _) ← completeCleanSweepRecorded "reg5-clB" sSwB [] pol entryB.runId headD 250
  let _ ← expectOk "reg5-snap-after-B" (validatePersistedSnapshot entry.ownership (takeSnapshot sClB))
  let aliceH ← expectOk "reg5-aliceH" (AuthorityProof.mintOwner entry.ownership alice .humanOwner .explicitInteractive [author1, author2])
  let dShared ← match (← getBr "reg5-br-orig" sRca entry.runId).defects.head? with | some d => pure d | none => throw "[reg5] missing orig"
  let pExc : ClosureProposal :=
    { defectId := dShared.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner aliceH }
  let (sExcSw, _) ← stepAppended "reg5-exc-sub" sRca 125 (.submitClosureProposals entry.runId (NonEmptyList.singleton pExc))
  let (sExcEj, _) ← stepAppended "reg5-exc-eject" sExcSw 130 (.ejectChange entry.runId cidB dstCs)
  let dExcA ← match (← getBr "reg5-br-excA" sExcEj entry.runId).defects.head? with | some d => pure d | none => throw "[reg5] missing dExcA"
  assertTrue "reg5-exc-narrowed" <|
    match dExcA.instanceClosure with
    | some (.scopedShippedException _ _ _ cov) => cov == OccurrenceKey.singleton cidA
    | _ => false
  let fSplitA ← expectOk "reg5-fsa" <|
    decodeGateFinding entry.repo (mkConfirmedFindingRaw "f-r5-a" "run-reg5-1" ["chg-r5-a"]
      (some "unvalidated-boundary-input") "src/inter.lean" "inter-1" false)
  let repA ← expectOk "reg5-repA" (ReviewStepReport.construct pol headB ["src/inter.lean"] ["src/inter.lean"] [fSplitA])
  let (sExcReobs, _) ← stepAppended "reg5-exc-reobs" sExcEj 140 (.reviewStepReported entry.runId repA)
  let brExcReobs ← getBr "reg5-br-exc-reobs" sExcReobs entry.runId
  assertTrue "reg5-exc-still-excused" <|
    match brExcReobs.phase with
    | .sweeping .document _ _ => true
    | _ => false

def checkReg6To9VerifyGuardWorktreeCustodyStranded : Except String Unit := do
  let polProc ← mkPolicy "reg6-pol" "proceed" true false
  let headB ← expectOk "reg6-hb" (CommitSha.parse shaB)
  let alice ← expectOk "reg6-alice" (ActorId.parse "alice")
  let author1 ← expectOk "reg6-a1" (ActorId.parse "author-1")
  let fixer1 ← expectOk "reg6-fx1" (ActorId.parse "fixer-1")
  let entry6 ← expectOk "reg6-e" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg6" "cs-reg6" "feat/reg6" shaB
      [⟨"chg-reg6-1", "Guard no-surface against unexpected tests under forbid", ["author-1"]⟩])
  let (s6Rev, _) ← enterToReviewRecorded "reg6" (init entry6.ownership) [] entry6 polProc 100
  let rev6 ← expectOk "reg6-rev" (ReviewStepReport.construct polProc headB ["README.md"] ["README.md"] [])
  let (s6Doc, _) ← stepAppended "reg6-srev" s6Rev 110 (.reviewStepReported entry6.runId rev6)
  let (s6Ver, _) ← stepAppended "reg6-sdoc" s6Doc 120 (.cleanStepCompleted entry6.runId .document headB)
  let badNoSurf : VerifyStepReport :=
    { headSha := headB, verdict := .noSurface [], findings := [], unexpectedTestsDetected := true }
  let rej6 ← expectErr "reg6-forbid-nosurf" (step s6Ver 130 (.verifyStepReported entry6.runId badNoSurf))
  assertTrue "reg6-err-match" (rej6 == .verifyUnexpectedTestsUnderForbid)
  let entry7 ← expectOk "reg7-e" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg7" "cs-reg7" "feat/reg7" shaB
      [⟨"chg-reg7-1", "Reject empty or control-char worktreeId fail-closed", ["author-1"]⟩])
  let (s7a, _) ← stepAppended "reg7-ent" (init entry7.ownership) 100 (.enterChangeSet entry7)
  let k7pol ← getPendingKey "reg7-kpol" s7a entry7.runId
  let (s7b, _) ← stepAppended "reg7-pol" s7a 101 (.effectCompleted k7pol (.policyLoaded polProc))
  let k7wt ← getPendingKey "reg7-kwt" s7b entry7.runId
  let _ ← expectErr "reg7-empty-wt" (step s7b 102 (.effectCompleted k7wt (.worktreePrepared "" headB .clean)))
  let _ ← expectErr "reg7-ctrl-wt" (step s7b 103 (.effectCompleted k7wt (.worktreePrepared "wt\n1" headB .clean)))
  let _ ← expectErr "reg7-rec-empty-wt" (step s7b 104 (.reconcilePendingEffect k7wt (.worktreeObserved "   " headB .clean)))
  let headC ← expectOk "reg7-hc" (CommitSha.parse shaC)
  let _ ← expectErr "reg7-rec-ctrl-mismatch" (step s7b 105 (.reconcilePendingEffect k7wt (.worktreeObserved "wt\n2" headC .clean)))
  let (s8wt, _) ← stepAppended "reg8-wt" s7b 110 (.effectCompleted k7wt (.worktreePrepared "wt-real-42" headB .clean))
  let k8reb ← getPendingKey "reg8-kreb" s8wt entry7.runId
  let (s8dirty, _) ← stepAppended "reg8-dirty-reb" s8wt 111
    (.effectCompleted k8reb (.rebaseCompleted headB .inProgressGitOp true true []))
  let aliceH ← expectOk "reg8-aliceH" (AuthorityProof.mintOwner entry7.ownership alice .humanOwner .explicitInteractive [author1])
  let rej8 ← expectErr "reg8-direct-repair-unclean"
    (step s8dirty 112 (.ownerDecided (some entry7.runId) (.directRepair aliceH .review fixer1 none)))
  assertTrue "reg8-worktreeNotClean" <|
    match rej8 with
    | .authorityRejected (.worktreeNotClean _) => true
    | _ => false
  let (s9rev, _) ← stepAppended "reg9-reb-clean" s8wt 120
    (.effectCompleted k8reb (.rebaseCompleted headB .clean true true []))
  let (s9sw, _) ← completeCleanSweepRecorded "reg9-sw" s9rev [] polProc entry7.runId headB 130
  let plan9 ← expectOk "reg9-plan" <|
    decodePrePushSafetyPlan
      { proposedHeadSha := headB.value
        expectedRemoteHeadSha := some shaA
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := "refs/vandv/archive/reg9"
        gitStatus := cleanGitRaw }
  let k9facts ← getPendingKey "reg9-kfacts" s9sw entry7.runId
  let (s9push, _) ← stepAppended "reg9-facts" s9sw 140 (.effectCompleted k9facts (.publishFactsReady plan9 none))
  let k9push ← getPendingKey "reg9-kpush" s9push entry7.runId
  let (s9strand, _) ← stepAppended "reg9-cas" s9push 150 (.effectCompleted k9push (.pushCasConflict headC))
  let br9strand ← getBr "reg9-br-strand" s9strand entry7.runId
  assertTrue "reg9-stranded-preserves-wtid" <|
    match br9strand.custody with
    | some (.strandedRecoverable "wt-real-42" _ _ .diverged) => true
    | _ => false
  let _ ← expectOk "reg9-snap-strand" (validatePersistedSnapshot entry7.ownership (takeSnapshot s9strand))
  let (s9retry, _) ← stepAppended "reg9-retry" s9strand 160 (.ownerDecided (some entry7.runId) (.retryParkedStep aliceH))
  let k9facts2 ← getPendingKey "reg9-kfacts2" s9retry entry7.runId
  let (s9push2, _) ← stepAppended "reg9-facts2" s9retry 170 (.effectCompleted k9facts2 (.publishFactsReady plan9 none))
  let k9push2 ← getPendingKey "reg9-kpush2" s9push2 entry7.runId
  let (s9prWait, _) ← stepAppended "reg9-push2" s9push2 180 (.effectCompleted k9push2 (.pushSucceeded headB))
  let k9pr ← getPendingKey "reg9-kpr" s9prWait entry7.runId
  let prRef9 ← expectOk "reg9-prref" (PullRequestRef.parse "pr#909")
  let (_, cmds9) ← stepAppended "reg9-prpub" s9prWait 190
    (.effectCompleted k9pr (.pullRequestPublished prRef9 "main" headB true true))
  assertTrue "reg9-cleanup-uses-real-wtid" (cmds9 == [.cleanupWorktree entry7.runId "wt-real-42"])

def checkReg10And11FVMetricsWindowAndLifetime : Except String Unit := do
  let pol ← mkPolicy "reg10-pol" "park" true false
  let headB ← expectOk "reg10-hb" (CommitSha.parse shaB)
  let headC ← expectOk "reg10-hc" (CommitSha.parse shaC)
  let headD ← expectOk "reg10-hd" (CommitSha.parse shaD)
  let headE ← expectOk "reg10-he" (CommitSha.parse shaE)
  let alice ← expectOk "reg10-alice" (ActorId.parse "alice")
  let author1 ← expectOk "reg10-a1" (ActorId.parse "author-1")
  let fixer1 ← expectOk "reg10-fx1" (ActorId.parse "fixer-1")
  let rat ← expectOk "reg10-rat" (NonVacuousRationale.parse "Accepting bounded legacy defect for rolling metrics test")
  let entry1 ← expectOk "reg10-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg10-1" "cs-reg10-1" "feat/reg10-reuse" shaB
      [⟨"chg-reg10-1", "Exercise defect deduplication and rework counters", ["author-1"]⟩])
  let (s1, log1) ← enterToReviewRecorded "reg10-1" (init entry1.ownership) [] entry1 pol 1000
  let f1 ← expectOk "reg10-f1" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-reg10-1" "run-reg10-1" ["chg-reg10-1"]
      (some "unvalidated-boundary-input") "src/metrics.lean" "met-1" false)
  let rep1 ← expectOk "reg10-rep1" (ReviewStepReport.construct pol headB ["src/metrics.lean"] ["src/metrics.lean"] [f1])
  let (s2, log2, _) ← stepRecorded "reg10-rev1" s1 log1 1010 (.reviewStepReported entry1.runId rep1)
  let d1 ← match (← getBr "reg10-br2" s2 entry1.runId).defects.head? with | some d => pure d | none => throw "[reg10] missing d1"
  let aliceH ← expectOk "reg10-aliceH" (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [author1])
  let pExc : ClosureProposal :=
    { defectId := d1.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner aliceH }
  let (s3, log3, _) ← stepRecorded "reg10-exc" s2 log2 1020 (.submitClosureProposals entry1.runId (NonEmptyList.singleton pExc))
  let (s4, log4, _) ← stepRecorded "reg10-reobs" s3 log3 1030 (.reviewStepReported entry1.runId rep1)
  let rAfterReobs := projectRollingFVMetrics s4 log4 2000
  assertTrue "reg10-dedup-confirmed-defect"
    (rAfterReobs.lifetime.totalConfirmedDefectsObserved == 1 &&
     rAfterReobs.window7d.confirmedDefectsObserved == 1)
  let (s5, log5, _) ← stepRecorded "reg10-doc" s4 log4 1040 (.cleanStepCompleted entry1.runId .document headB)
  let incRep : VerifyStepReport :=
    { headSha := headB, verdict := .inconclusive "need manual fix", findings := [], unexpectedTestsDetected := false }
  let (s6, log6, _) ← stepRecorded "reg10-inc" s5 log5 1050 (.verifyStepReported entry1.runId incRep)
  let (s7, log7, _) ← stepRecorded "reg10-noop-ext" s6 log6 1060
    (.ownerDecided (some entry1.runId) (.resumeAfterExternalFix aliceH headB .clean fixer1 [] none))
  let rAfterNoopExt := projectRollingFVMetrics s7 log7 2000
  assertTrue "reg10-noop-ext-zero-rework"
    (rAfterNoopExt.lifetime.totalFixReworkRounds == 0 && rAfterNoopExt.window7d.fixReworkRounds == 0)
  let kRebNoop ← getPendingKey "reg10-kreb-noop" s7 entry1.runId
  let (s8, log8, _) ← stepRecorded "reg10-reb-noop" s7 log7 1070
    (.effectCompleted kRebNoop (.rebaseCompleted headB .clean true true []))
  let (s9, log9, _) ← stepRecorded "reg10-reobs2" s8 log8 1080 (.reviewStepReported entry1.runId rep1)
  let (s10, log10, _) ← stepRecorded "reg10-doc2" s9 log9 1090 (.cleanStepCompleted entry1.runId .document headB)
  let (s11, log11, _) ← stepRecorded "reg10-inc2" s10 log10 1100 (.verifyStepReported entry1.runId incRep)
  let (s12, log12, _) ← stepRecorded "reg10-dir-rep" s11 log11 1110
    (.ownerDecided (some entry1.runId) (.directRepair aliceH .verify fixer1 none))
  let kRep1 ← getPendingKey "reg10-krep1" s12 entry1.runId
  let (s13, log13, _) ← stepRecorded "reg10-noop-rec" s12 log12 1120
    (.reconcilePendingEffect kRep1 (.repairCommitObserved headB .clean (some fixer1) []))
  let rAfterNoopRec := projectRollingFVMetrics s13 log13 2000
  assertTrue "reg10-noop-reconcile-zero-rework"
    (rAfterNoopRec.lifetime.totalFixReworkRounds == 0 && rAfterNoopRec.window7d.fixReworkRounds == 0)
  let (s14, log14, _) ← stepRecorded "reg10-dirty-land" s13 log13 1130
    (.effectCompleted kRep1 (.repairCommitLanded headC .dirtyUncommitted fixer1 ["src/metrics.lean"]))
  let rAfterDirty := projectRollingFVMetrics s14 log14 2000
  assertTrue "reg10-dirty-repair-zero-rework"
    (rAfterDirty.lifetime.totalFixReworkRounds == 0 && rAfterDirty.window7d.fixReworkRounds == 0)
  let (s15, log15, _) ← stepRecorded "reg10-adv-ext" s14 log14 1140
    (.ownerDecided (some entry1.runId) (.resumeAfterExternalFix aliceH headD .clean fixer1 ["src/metrics.lean"] none))
  let rAfterAdvExt := projectRollingFVMetrics s15 log15 2000
  assertTrue "reg10-adv-ext-one-rework"
    (rAfterAdvExt.lifetime.totalFixReworkRounds == 1 && rAfterAdvExt.window7d.fixReworkRounds == 1)
  let kReb3 ← getPendingKey "reg10-kreb3" s15 entry1.runId
  let (s16, log16, _) ← stepRecorded "reg10-reb3" s15 log15 1150
    (.effectCompleted kReb3 (.rebaseCompleted headD .clean true true []))
  let (s17, log17, _) ← stepRecorded "reg10-rev3" s16 log16 1160 (.reviewStepReported entry1.runId
    (← expectOk "reg10-rep3" (ReviewStepReport.construct pol headD ["src/metrics.lean"] ["src/metrics.lean"] [])))
  let (s18, log18, _) ← stepRecorded "reg10-doc3" s17 log17 1170 (.cleanStepCompleted entry1.runId .document headD)
  let incRepD : VerifyStepReport :=
    { headSha := headD, verdict := .inconclusive "need second direct fix", findings := [], unexpectedTestsDetected := false }
  let (s19, log19, _) ← stepRecorded "reg10-inc3" s18 log18 1180 (.verifyStepReported entry1.runId incRepD)
  let (s20, log20, _) ← stepRecorded "reg10-dir-rep2" s19 log19 1190
    (.ownerDecided (some entry1.runId) (.directRepair aliceH .verify fixer1 none))
  let kRep2 ← getPendingKey "reg10-krep2" s20 entry1.runId
  let (s21, log21, _) ← stepRecorded "reg10-adv-rec" s20 log20 1200
    (.reconcilePendingEffect kRep2 (.repairCommitObserved headE .clean (some fixer1) ["src/metrics.lean"]))
  let rAfterAdvRec := projectRollingFVMetrics s21 log21 2000
  assertTrue "reg10-adv-rec-two-rework"
    (rAfterAdvRec.lifetime.totalFixReworkRounds == 2 && rAfterAdvRec.window7d.fixReworkRounds == 2)
  let kReb4 ← getPendingKey "reg10-kreb4" s21 entry1.runId
  let (s22, log22, _) ← stepRecorded "reg10-reb4" s21 log21 1210
    (.effectCompleted kReb4 (.rebaseCompleted headE .clean true true []))
  let (s23, log23) ← completeCleanSweepRecorded "reg10-cl4" s22 log22 pol entry1.runId headE 1220
  let (s24, log24) ← publishNoCiRecorded "reg10-pub1" s23 log23 entry1.runId headE "pr#reg10-1" 1230
  let entry2 ← expectOk "reg11-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-reg10-2" "cs-reg10-2" "feat/reg10-reuse" shaE
      [⟨"chg-reg10-2", "Second run reusing same branch name preserves lifetime rework", ["author-1"]⟩])
  let (s25, log25, _) ← stepRecorded "reg11-reuse-enter" s24 log24 1300 (.enterChangeSet entry2)
  let rAfterReuse := projectRollingFVMetrics s25 log25 2000
  assertTrue "reg11-lifetime-rework-preserved-on-reuse"
    (rAfterReuse.lifetime.totalFixReworkRounds == 2 &&
     rAfterReuse.window7d.fixReworkRounds == 2 &&
     rAfterReuse.lifetime.totalConfirmedDefectsObserved == 1 &&
     rAfterReuse.window7d.confirmedDefectsObserved == 1)
  let replayed ← expectOk "reg11-replay-full" (replayFull entry1.ownership log25)
  assertTrue "reg11-replay-eq" (replayed == s25)
  let _ ← expectOk "reg11-snap-valid" (validatePersistedSnapshot entry1.ownership (takeSnapshot s25))

def checkRegRound2SplitAuthorityKeepStandingAbort : Except String Unit := do
  let pol ← mkPolicy "r2-pol" "park" true false
  let headB ← expectOk "r2-hb" (CommitSha.parse shaB)
  let headC ← expectOk "r2-hc" (CommitSha.parse shaC)
  let alice ← expectOk "r2-alice" (ActorId.parse "alice")
  let author1 ← expectOk "r2-a1" (ActorId.parse "author-1")
  let author2 ← expectOk "r2-a2" (ActorId.parse "author-2")
  let checker1 ← expectOk "r2-ch1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "r2-fx1" (ActorId.parse "fixer-1")
  let rat ← expectOk "r2-rat" (NonVacuousRationale.parse "Scoped exception paired with sibling staged closure")
  let entryTr ← expectOk "r2-etr" <|
    decodeGateEntryRequest (mkEntryRaw "run-r2-tr" "cs-r2-tr" "feat/r2-train" shaB
      [⟨"chg-r2-a", "First change in split authority parity train", ["author-1"]⟩,
       ⟨"chg-r2-b", "Second change in split authority parity train", ["author-2"]⟩])
  let (sTrRev, _) ← enterToReviewRecorded "r2-tr" (init entryTr.ownership) [] entryTr pol 100
  let fShared ← expectOk "r2-fsh" <|
    decodeGateFinding entryTr.repo (mkConfirmedFindingRaw "f-r2-sh" "run-r2-tr" ["chg-r2-a", "chg-r2-b"]
      (some "unvalidated-boundary-input") "src/r2split.lean" "r2-sh-1" false)
  let repTr ← expectOk "r2-reptr" (ReviewStepReport.construct pol headB ["src/r2split.lean"] ["src/r2split.lean"] [fShared])
  let (sTrRca, _) ← stepAppended "r2-revtr" sTrRev 110 (.reviewStepReported entryTr.runId repTr)
  let cidB ← expectOk "r2-cb" (ChangeId.parse "chg-r2-b")
  let dstCs ← expectOk "r2-dst" (ChangeSetId.parse "cs-r2-solo-b")
  let (sTrEj, _) ← stepAppended "r2-eject" sTrRca 120 (.ejectChange entryTr.runId cidB dstCs)
  let dA ← match (← getBr "r2-brA" sTrEj entryTr.runId).defects.head? with | some d => pure d | none => throw "[r2] missing dA"
  let a2Checker ← expectOk "r2-a2cp" (AuthorityProof.mintIndependentChecker entryTr.repo author2 .independentChecker .unattendedAutomation [author1])
  let badDefProp : ClosureProposal :=
    { defectId := dA.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .independentChecker a2Checker
      fixerActor := some fixer1 }
  let rejA2 ← expectErr "r2-1a-split-author2-rejected"
    (step sTrEj 125 (.submitClosureProposals entryTr.runId (NonEmptyList.singleton badDefProp)))
  assertTrue "r2-1a-conflict-err" (rejA2 == .authorityRejected (.authorFixerConflict "author-2"))
  let cp1 ← expectOk "r2-cp1" (AuthorityProof.mintIndependentChecker entryTr.repo checker1 .independentChecker .unattendedAutomation [author1, author2])
  let okDefProp : ClosureProposal :=
    { defectId := dA.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .independentChecker cp1
      fixerActor := some fixer1 }
  let (sTrStaged, _) ← stepAppended "r2-1b-stage-def" sTrEj 130
    (.submitClosureProposals entryTr.runId (NonEmptyList.singleton okDefProp))
  let entrySoloBad ← expectOk "r2-esolo-bad" <|
    decodeGateEntryRequest (mkEntryRaw "run-r2-sb" "cs-r2-solo-b" "feat/r2-solo-b" shaB
      [⟨"chg-r2-b", "Second change entering with checker-1 as author must fail", ["author-2", "checker-1"]⟩])
  let rejSolo ← expectErr "r2-1b-solo-conflict-rejected" (step sTrStaged 135 (.enterChangeSet entrySoloBad))
  assertTrue "r2-1b-conflict-err" (rejSolo == .authorityRejected (.authorFixerConflict "checker-1"))
  let entryKs ← expectOk "r2-eks" <|
    decodeGateEntryRequest (mkEntryRaw "run-r2-ks" "cs-r2-ks" "feat/r2-ks" shaB
      [⟨"chg-r2-ks", "Two sibling defects closed with staged deferral plus keepStanding", ["author-1"]⟩])
  let (sKsRev, logKs1) ← enterToReviewRecorded "r2-ks" (init entryKs.ownership) [] entryKs pol 200
  let fKs1 ← expectOk "r2-fks1" <|
    decodeGateFinding entryKs.repo (mkConfirmedFindingRaw "f-r2-ks1" "run-r2-ks" ["chg-r2-ks"]
      (some "unvalidated-boundary-input") "src/r2ks.lean" "ks-1" false)
  let fKs2 ← expectOk "r2-fks2" <|
    decodeGateFinding entryKs.repo (mkConfirmedFindingRaw "f-r2-ks2" "run-r2-ks" ["chg-r2-ks"]
      (some "unvalidated-boundary-input") "src/r2ks.lean" "ks-2" false)
  let repKs ← expectOk "r2-repks" (ReviewStepReport.construct pol headB ["src/r2ks.lean"] ["src/r2ks.lean"] [fKs1, fKs2])
  let (sKsRca, logKs2, _) ← stepRecorded "r2-revks" sKsRev logKs1 210 (.reviewStepReported entryKs.runId repKs)
  let brKs ← getBr "r2-brks" sKsRca entryKs.runId
  let (dKs1, dKs2) ← match brKs.defects with | [x, y] => pure (x, y) | _ => throw "[r2] expected 2 ks defects"
  let aliceH ← expectOk "r2-aliceH" (AuthorityProof.mintOwner entryKs.ownership alice .humanOwner .explicitInteractive [author1])
  let pKs1 : ClosureProposal :=
    { defectId := dKs1.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .owner aliceH }
  let pKs2 : ClosureProposal :=
    { defectId := dKs2.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .keepStanding
      certifier := .owner aliceH }
  let (sKsStaged, logKs3, _) ← stepRecorded "r2-2a-sub" sKsRca logKs2 220
    (.submitClosureProposals entryKs.runId ⟨pKs1, [pKs2]⟩)
  let brKsSt ← getBr "r2-2a-brst" sKsStaged entryKs.runId
  assertTrue "r2-2a-both-remain-staged" (brKsSt.stagedClosures.length == 2 && brKsSt.defects.all (fun d => d.instanceClosure.isNone))
  let (sKsReobs, logKs4, _) ← stepRecorded "r2-2a-reobs" sKsStaged logKs3 230 (.reviewStepReported entryKs.runId repKs)
  let brKsReobs ← getBr "r2-2a-brreobs" sKsReobs entryKs.runId
  assertTrue "r2-2a-both-excused-to-doc" <|
    match brKsReobs.phase with
    | .sweeping .document _ _ => brKsReobs.stagedClosures.length == 2
    | _ => false
  let (sKsDoc, logKs5, _) ← stepRecorded "r2-2a-doc" sKsReobs logKs4 240 (.cleanStepCompleted entryKs.runId .document headB)
  let verKs ← expectOk "r2-2a-verrep"
    (decodeVerifyOutput pol ⟨true, shaB, "go", none, [⟨"machine-checked", false, "lake build passed", none, false⟩], [], false⟩)
  let (sKsVer, logKs6, _) ← stepRecorded "r2-2a-ver" sKsDoc logKs5 250 (.verifyStepReported entryKs.runId verKs)
  let (sKsLint, logKs7, _) ← stepRecorded "r2-2a-lint" sKsVer logKs6 260 (.cleanStepCompleted entryKs.runId .lint headB)
  let brKsPub ← getBr "r2-2a-brpub" sKsLint entryKs.runId
  assertTrue "r2-2a-committed-both" (brKsPub.stagedClosures.isEmpty && brKsPub.defects.all ChangeDefect.isClosed)
  let _ ← expectOk "r2-2a-snap" (validatePersistedSnapshot entryKs.ownership (takeSnapshot sKsLint))
  let repKsFull ← expectOk "r2-2a-replay" (replayFull entryKs.ownership logKs7)
  assertTrue "r2-2a-replay-eq" (repKsFull == sKsLint)
  let pFixRisk1 : ClosureProposal :=
    { defectId := dKs1.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner aliceH
      fixerActor := some fixer1 }
  let (sFixW, _) ← stepAppended "r2-2b-sub" sKsRca 220 (.submitClosureProposals entryKs.runId ⟨pFixRisk1, [pKs2]⟩)
  let brFixW ← getBr "r2-2b-brw" sFixW entryKs.runId
  assertTrue "r2-2b-keepstanding-kept-staged" (brFixW.stagedClosures.length == 2)
  let kFix ← getPendingKey "r2-2b-kfix" sFixW entryKs.runId
  let (sFixLand, _) ← stepAppended "r2-2b-fix" sFixW 230 (.effectCompleted kFix (.repairCommitLanded headC .clean fixer1 ["src/r2ks.lean"]))
  let kReb2b ← getPendingKey "r2-2b-kreb" sFixLand entryKs.runId
  let (sSw2b, _) ← stepAppended "r2-2b-reb" sFixLand 240 (.effectCompleted kReb2b (.rebaseCompleted headC .clean true true []))
  let repKs2Only ← expectOk "r2-2b-rep2" (ReviewStepReport.construct pol headC ["src/r2ks.lean"] ["src/r2ks.lean"] [fKs2])
  let (sReobs2b, _) ← stepAppended "r2-2b-reobs2" sSw2b 250 (.reviewStepReported entryKs.runId repKs2Only)
  let (sDoc2b, _) ← stepAppended "r2-2b-doc2" sReobs2b 260 (.cleanStepCompleted entryKs.runId .document headC)
  let verKsC ← expectOk "r2-2b-verC"
    (decodeVerifyOutput pol ⟨true, shaC, "go", none, [⟨"machine-checked", false, "lake build passed", none, false⟩], [], false⟩)
  let (sVer2b, _) ← stepAppended "r2-2b-ver2" sDoc2b 270 (.verifyStepReported entryKs.runId verKsC)
  let (sLint2b, _) ← stepAppended "r2-2b-lint2" sVer2b 280 (.cleanStepCompleted entryKs.runId .lint headC)
  let brPub2b ← getBr "r2-2b-brpub" sLint2b entryKs.runId
  assertTrue "r2-2b-committed-both" (brPub2b.stagedClosures.isEmpty && brPub2b.defects.all ChangeDefect.isClosed)
  let _ ← expectErr "r2-2d-imm-fail-closed"
    (applyImmediateOwnerProposals sKsRca.branchRuns sKsRca.ledger brKs headB [eraseClosureProposal pKs2])
  let entryRep1 ← expectOk "r2-2c-e" <|
    decodeGateEntryRequest (mkEntryRaw "run-r2-2c" "cs-r2-2c" "feat/r2-2c" shaB
      [⟨"chg-r2-2c", "First-occurrence repairIntroduced defect deferred with shipped exception", ["author-1"]⟩])
  let (s2cRev, _) ← enterToReviewRecorded "r2-2c" (init entryRep1.ownership) [] entryRep1 pol 300
  let f2c ← expectOk "r2-2c-f" <|
    decodeGateFinding entryRep1.repo (mkConfirmedFindingRaw "f-r2-2c" "run-r2-2c" ["chg-r2-2c"]
      (some "unvalidated-boundary-input") "src/r2new.lean" "r2-new-1" true)
  let rep2c ← expectOk "r2-2c-rep" (ReviewStepReport.construct pol headB ["src/r2new.lean"] ["src/r2new.lean"] [f2c])
  let (s2cRca, _) ← stepAppended "r2-2c-rev" s2cRev 310 (.reviewStepReported entryRep1.runId rep2c)
  let d2c ← match (← getBr "r2-2c-br" s2cRca entryRep1.runId).defects.head? with | some d => pure d | none => throw "[r2-2c] missing d2c"
  let p2c : ClosureProposal :=
    { defectId := d2c.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .owner aliceH }
  let (s2cSt, _) ← stepAppended "r2-2c-sub" s2cRca 320 (.submitClosureProposals entryRep1.runId (NonEmptyList.singleton p2c))
  let (s2cReobs, _) ← stepAppended "r2-2c-reobs" s2cSt 330 (.reviewStepReported entryRep1.runId rep2c)
  let br2cReobs ← getBr "r2-2c-br-reobs" s2cReobs entryRep1.runId
  assertTrue "r2-2c-repair-intro-n1-excused" <|
    match br2cReobs.phase with
    | .sweeping .document _ _ => true
    | _ => false
  let entryAb ← expectOk "r2-3-e" <|
    decodeGateEntryRequest (mkEntryRaw "run-r2-ab" "cs-r2-ab" "feat/r2-abort" shaB
      [⟨"chg-r2-ab", "Abort from strandedRecoverable emits cleanupWorktree with real id", ["author-1"]⟩])
  let (sAb0, logAb0, _) ← stepRecorded "r2-3-ent" (init entryAb.ownership) [] 400 (.enterChangeSet entryAb)
  let kAbPol ← getPendingKey "r2-3-kpol" sAb0 entryAb.runId
  let (sAb1, logAb1, _) ← stepRecorded "r2-3-pol" sAb0 logAb0 401 (.effectCompleted kAbPol (.policyLoaded pol))
  let kAbWt ← getPendingKey "r2-3-kwt" sAb1 entryAb.runId
  let (sAb2, logAb2, _) ← stepRecorded "r2-3-wt" sAb1 logAb1 402 (.effectCompleted kAbWt (.worktreePrepared "wt-real-42" headB .clean))
  let kAbReb ← getPendingKey "r2-3-kreb" sAb2 entryAb.runId
  let (sAb3, logAb3, _) ← stepRecorded "r2-3-reb" sAb2 logAb2 403 (.effectCompleted kAbReb (.rebaseCompleted headB .clean true true []))
  let (sAbSw, logAbSw) ← completeCleanSweepRecorded "r2-3-sw" sAb3 logAb3 pol entryAb.runId headB 410
  let planAb ← expectOk "r2-3-plan" <|
    decodePrePushSafetyPlan
      { proposedHeadSha := headB.value
        expectedRemoteHeadSha := some shaA
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := "refs/vandv/archive/r2-abort"
        gitStatus := cleanGitRaw }
  let kAbFacts ← getPendingKey "r2-3-kfacts" sAbSw entryAb.runId
  let (sAbPush, logAb4, _) ← stepRecorded "r2-3-facts" sAbSw logAbSw 420 (.effectCompleted kAbFacts (.publishFactsReady planAb none))
  let kAbPush ← getPendingKey "r2-3-kpush" sAbPush entryAb.runId
  let (sAbStr, logAb5, _) ← stepRecorded "r2-3-cas" sAbPush logAb4 430 (.effectCompleted kAbPush (.pushCasConflict headC))
  let (sAbCleanWait, logAb6, cmdsAb) ← stepRecorded "r2-3-abort" sAbStr logAb5 440
    (.ownerDecided (some entryAb.runId) (.abortRun aliceH "owner aborted stranded push"))
  assertTrue "r2-3-abort-emits-cleanup" (cmdsAb == [.cleanupWorktree entryAb.runId "wt-real-42"])
  let kAbCl ← getPendingKey "r2-3-kcl" sAbCleanWait entryAb.runId
  let (sAbDone, logAb7, _) ← stepRecorded "r2-3-cleaned" sAbCleanWait logAb6 450 (.effectCompleted kAbCl .worktreeCleaned)
  let brAbDone ← getBr "r2-3-brdone" sAbDone entryAb.runId
  assertTrue "r2-3-aborted-custody-returned" <|
    match brAbDone.phase, brAbDone.custody with
    | .aborted _ _, some (.custodyReturned _ none) => true
    | _, _ => false
  let _ ← expectOk "r2-3-snap" (validatePersistedSnapshot entryAb.ownership (takeSnapshot sAbDone))
  let repAb ← expectOk "r2-3-replay" (replayFull entryAb.ownership logAb7)
  assertTrue "r2-3-replay-eq" (repAb == sAbDone)

def checkRegRound3UpstreamVerifyPreservesStagedException : Except String Unit := do
  let pol ← mkPolicy "r3-pol" "park" true false
  let headB ← expectOk "r3-hb" (CommitSha.parse shaB)
  let headC ← expectOk "r3-hc" (CommitSha.parse shaC)
  let headE ← expectOk "r3-he" (CommitSha.parse shaE)
  let alice ← expectOk "r3-alice" (ActorId.parse "alice")
  let author1 ← expectOk "r3-a1" (ActorId.parse "author-1")
  let checker1 ← expectOk "r3-ch1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "r3-fx1" (ActorId.parse "fixer-1")
  let rat ← expectOk "r3-rat" (NonVacuousRationale.parse "Scoped exception paired with upstream verified elimination")
  let entry1 ← expectOk "r3-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-r3-1" "cs-r3-1" "feat/r3-1" shaB
      [⟨"chg-r3-1", "Two defects with owner shipped exception plus upstream elimination", ["author-1"]⟩])
  let (sRev1, log1) ← enterToReviewRecorded "r3-1" (init entry1.ownership) [] entry1 pol 100
  let f1a ← expectOk "r3-f1a" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-r3-1a" "run-r3-1" ["chg-r3-1"]
      (some "unvalidated-boundary-input") "src/r3.lean" "r3-1a" false)
  let f1b ← expectOk "r3-f1b" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-r3-1b" "run-r3-1" ["chg-r3-1"]
      (some "unvalidated-boundary-input") "src/r3.lean" "r3-1b" false)
  let rep1 ← expectOk "r3-rep1" (ReviewStepReport.construct pol headB ["src/r3.lean"] ["src/r3.lean"] [f1a, f1b])
  let (sRca1, log2, _) ← stepRecorded "r3-rev1" sRev1 log1 110 (.reviewStepReported entry1.runId rep1)
  let br1 ← getBr "r3-br1" sRca1 entry1.runId
  let (d1a, d1b) ← match br1.defects with | [x, y] => pure (x, y) | _ => throw "[r3] expected 2 defects"
  let aliceH ← expectOk "r3-aliceH" (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [author1])
  let p1a : ClosureProposal :=
    { defectId := d1a.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .proposeEliminatedUpstream (NonEmptyList.singleton .formalProof) headE
      certifier := .owner aliceH }
  let p1b : ClosureProposal :=
    { defectId := d1b.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .keepStanding
      certifier := .owner aliceH }
  let (sVerW1, log3, _) ← stepRecorded "r3-1a-sub" sRca1 log2 120
    (.submitClosureProposals entry1.runId ⟨p1a, [p1b]⟩)
  let kVer1 ← getPendingKey "r3-1a-kver" sVerW1 entry1.runId
  let (sRebW1, log4, _) ← stepRecorded "r3-1a-verup" sVerW1 log3 130
    (.effectCompleted kVer1 (.upstreamCommitVerified headE true true))
  let brAfterVer1 ← getBr "r3-1a-brafter" sRebW1 entry1.runId
  assertTrue "r3-1a-keepstanding-exception-preserved" <|
    brAfterVer1.stagedClosures.any fun p =>
      p.defectId == d1b.defectId &&
      p.instanceAction == .requestScopedShippedException rat &&
      p.systemicAction == .keepStanding
  let kReb1 ← getPendingKey "r3-1a-kreb" sRebW1 entry1.runId
  let (sSw1, log5, _) ← stepRecorded "r3-1a-reb" sRebW1 log4 140
    (.effectCompleted kReb1 (.rebaseCompleted headB .clean true true []))
  let (sReobs1, log6, _) ← stepRecorded "r3-1a-reobs" sSw1 log5 150 (.reviewStepReported entry1.runId rep1)
  let (sDoc1, log7, _) ← stepRecorded "r3-1a-doc" sReobs1 log6 160 (.cleanStepCompleted entry1.runId .document headB)
  let verGoB ← expectOk "r3-vergoB"
    (decodeVerifyOutput pol ⟨true, shaB, "go", none, [⟨"machine-checked", false, "lake build passed", none, false⟩], [], false⟩)
  let (sVer1, log8, _) ← stepRecorded "r3-1a-ver" sDoc1 log7 170 (.verifyStepReported entry1.runId verGoB)
  let (sLint1, log9, _) ← stepRecorded "r3-1a-lint" sVer1 log8 180 (.cleanStepCompleted entry1.runId .lint headB)
  let brPub1 ← getBr "r3-1a-brpub" sLint1 entry1.runId
  assertTrue "r3-1a-committed-publish" <|
    match brPub1.phase with
    | .awaitingEffect _ (.afterPublishFacts _) =>
      brPub1.stagedClosures.isEmpty && brPub1.defects.all ChangeDefect.isClosed && brPub1.passedWithOverride
    | _ => false
  let _ ← expectOk "r3-1a-snap" (validatePersistedSnapshot entry1.ownership (takeSnapshot sLint1))
  let repFull1 ← expectOk "r3-1a-replay" (replayFull entry1.ownership log9)
  assertTrue "r3-1a-replay-eq" (repFull1 == sLint1)
  let cp1 ← expectOk "r3-cp1" (AuthorityProof.mintIndependentChecker entry1.repo checker1 .independentChecker .unattendedAutomation [author1])
  let p2a : ClosureProposal :=
    { defectId := d1a.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeEliminatedUpstream (NonEmptyList.singleton .formalProof) headE
      certifier := .independentChecker cp1
      fixerActor := some fixer1 }
  let (sVerW2, log2b3, _) ← stepRecorded "r3-1b-sub" sRca1 log2 220
    (.submitClosureProposals entry1.runId ⟨p2a, [p1b]⟩)
  let kVer2 ← getPendingKey "r3-1b-kver" sVerW2 entry1.runId
  let (sRepW2, log2b4, _) ← stepRecorded "r3-1b-verup" sVerW2 log2b3 230
    (.effectCompleted kVer2 (.upstreamCommitVerified headE true true))
  let brRepW2 ← getBr "r3-1b-brrep" sRepW2 entry1.runId
  assertTrue "r3-1b-cross-principal-exception-preserved" <|
    brRepW2.stagedClosures.any fun p =>
      p.defectId == d1b.defectId &&
      p.instanceAction == .requestScopedShippedException rat &&
      p.systemicAction == .keepStanding &&
      p.certifierRecord == aliceH.toAuditRecord
  let kRep2 ← getPendingKey "r3-1b-krep" sRepW2 entry1.runId
  let (sRebW2, log2b5, _) ← stepRecorded "r3-1b-fixland" sRepW2 log2b4 240
    (.effectCompleted kRep2 (.repairCommitLanded headC .clean fixer1 ["src/r3.lean"]))
  let kReb2 ← getPendingKey "r3-1b-kreb" sRebW2 entry1.runId
  let (sSw2, log2b6, _) ← stepRecorded "r3-1b-reb" sRebW2 log2b5 250
    (.effectCompleted kReb2 (.rebaseCompleted headC .clean true true []))
  let rep2OnlyB ← expectOk "r3-1b-rep2b" (ReviewStepReport.construct pol headC ["src/r3.lean"] ["src/r3.lean"] [f1b])
  let (sReobs2, log2b7, _) ← stepRecorded "r3-1b-reobs2" sSw2 log2b6 260 (.reviewStepReported entry1.runId rep2OnlyB)
  let (sDoc2, log2b8, _) ← stepRecorded "r3-1b-doc2" sReobs2 log2b7 270 (.cleanStepCompleted entry1.runId .document headC)
  let verGoC ← expectOk "r3-vergoC"
    (decodeVerifyOutput pol ⟨true, shaC, "go", none, [⟨"machine-checked", false, "lake build passed", none, false⟩], [], false⟩)
  let (sVer2, log2b9, _) ← stepRecorded "r3-1b-ver2" sDoc2 log2b8 280 (.verifyStepReported entry1.runId verGoC)
  let (sPostVerW, log2b10, _) ← stepRecorded "r3-1b-lint2" sVer2 log2b9 290 (.cleanStepCompleted entry1.runId .lint headC)
  let kPostVer ← getPendingKey "r3-1b-kpostver" sPostVerW entry1.runId
  let (sPub2, log2b11, _) ← stepRecorded "r3-1b-post-verup" sPostVerW log2b10 300
    (.effectCompleted kPostVer (.upstreamCommitVerified headE true true))
  let brPub2 ← getBr "r3-1b-brpub" sPub2 entry1.runId
  assertTrue "r3-1b-post-sweep-commits-without-spurious-resweep" <|
    match brPub2.phase with
    | .awaitingEffect _ (.afterPublishFacts _) =>
      brPub2.stagedClosures.isEmpty && brPub2.defects.all ChangeDefect.isClosed && brPub2.passedWithOverride
    | _ => false
  let _ ← expectOk "r3-1b-snap" (validatePersistedSnapshot entry1.ownership (takeSnapshot sPub2))
  let repFull2 ← expectOk "r3-1b-replay" (replayFull entry1.ownership log2b11)
  assertTrue "r3-1b-replay-eq" (repFull2 == sPub2)
  let p1bErased := eraseClosureProposal p1b
  let upgraded? :=
    buildVerifiedElimStagedProposal entry1.repo [p1bErased] false (NonEmptyList.singleton .formalProof) headE aliceH.toAuditRecord none d1b
  assertTrue "r3-1c-owner-upgrade-preserves-staged-exception" <|
    match upgraded? with
    | some p => p.instanceAction == .requestScopedShippedException rat && p.systemicAction == .proposeEliminatedUpstream (NonEmptyList.singleton .formalProof) headE
    | none => false
  let nonOwnerSkip? :=
    buildVerifiedElimStagedProposal entry1.repo [p1bErased] false (NonEmptyList.singleton .formalProof) headE cp1.toAuditRecord none d1b
  assertTrue "r3-1c-nonowner-cannot-overwrite-staged-exception" nonOwnerSkip?.isNone

def checkRegR4VerifyInconclusiveAndGoIngest : Except String Unit := do
  let pol ← mkPolicy "r4v-pol" "park" true false
  let headB ← expectOk "r4v-hb" (CommitSha.parse shaB)
  let alice ← expectOk "r4v-alice" (ActorId.parse "alice")
  let author1 ← expectOk "r4v-a1" (ActorId.parse "author-1")
  let rat ← expectOk "r4v-rat" (NonVacuousRationale.parse "Scoped exception for verify inconclusive and go ingestion check")
  let entry1 ← expectOk "r4v-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-r4v-1" "cs-r4v-1" "feat/r4v-inc" shaB
      [⟨"chg-r4v-1", "Verify inconclusive ingests confirmed defects before parking", ["author-1"]⟩])
  let (sRev1, log1) ← enterToReviewRecorded "r4v-1" (init entry1.ownership) [] entry1 pol 100
  let rev1 ← expectOk "r4v-rev1" (ReviewStepReport.construct pol headB ["src/vinc.lean"] ["src/vinc.lean"] [])
  let (sDoc1, log2, _) ← stepRecorded "r4v-srev1" sRev1 log1 110 (.reviewStepReported entry1.runId rev1)
  let (sVer1, log3, _) ← stepRecorded "r4v-sdoc1" sDoc1 log2 120 (.cleanStepCompleted entry1.runId .document headB)
  let rawDefInc := mkConfirmedFindingRaw "f-r4v-inc" "run-r4v-1" ["chg-r4v-1"]
    (some "unvalidated-boundary-input") "src/vinc.lean" "vinc-1" false
  let verIncRep ← expectOk "r4v-dec-inc" <|
    decodeVerifyOutput pol ⟨true, shaB, "inconclusive", some "partial verify run hit confirmed bug", [], [rawDefInc], false⟩
  let (sRca1, log4, _) ← stepRecorded "r4v-ver-inc" sVer1 log3 130 (.verifyStepReported entry1.runId verIncRep)
  let brRca1 ← getBr "r4v-br-rca1" sRca1 entry1.runId
  assertTrue "r4v-inc-enters-rca" <|
    match brRca1.phase with
    | .firstPrinciplesRCA _ rem _ => rem.contains .verify && brRca1.defects.length == 1 && sRca1.ledger.sm1.length == 1
    | _ => false
  let rollInc := projectRollingFVMetrics sRca1 log4 500
  assertTrue "r4v-inc-metrics-parity"
    (rollInc.lifetime.totalConfirmedDefectsObserved == 1 && rollInc.window7d.confirmedDefectsObserved == 1)
  let badDefInc := mkConfirmedFindingRaw "f-r4v-bad" "run-r4v-1" ["chg-r4v-other"]
    (some "unvalidated-boundary-input") "src/vinc.lean" "vinc-bad" false
  let badVerInc ← expectOk "r4v-dec-badinc" <|
    decodeVerifyOutput pol ⟨true, shaB, "inconclusive", some "bad attribution", [], [badDefInc], false⟩
  let _ ← expectErr "r4v-inc-unswept-rejected" (step sVer1 131 (.verifyStepReported entry1.runId badVerInc))
  let defInc ← match brRca1.defects.head? with | some d => pure d | none => throw "[r4v] missing defInc"
  let aliceH ← expectOk "r4v-aliceH" (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [author1])
  let pExcInc : ClosureProposal :=
    { defectId := defInc.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner aliceH }
  let (sReVer1, log5, _) ← stepRecorded "r4v-exc-inc" sRca1 log4 140
    (.submitClosureProposals entry1.runId (NonEmptyList.singleton pExcInc))
  let (sIncPark, log6, _) ← stepRecorded "r4v-inc-excused-parks" sReVer1 log5 150
    (.verifyStepReported entry1.runId verIncRep)
  let brIncPark ← getBr "r4v-br-incpark" sIncPark entry1.runId
  assertTrue "r4v-inc-excused-parks-without-dup" <|
    match brIncPark.phase with
    | .parkedForOwner rs (.resumeSweepStep .verify _ _) =>
      (rs.toList.any fun | .verifyInconclusive _ => true | _ => false) &&
      sIncPark.ledger.totalConfirmedDefectsObserved == 1
    | _ => false
  let _ ← expectOk "r4v-inc-snap" (validatePersistedSnapshot entry1.ownership (takeSnapshot sIncPark))
  let repInc ← expectOk "r4v-inc-replay" (replayFull entry1.ownership log6)
  assertTrue "r4v-inc-replay-eq" (repInc == sIncPark)
  let entry2 ← expectOk "r4v-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-r4v-2" "cs-r4v-2" "feat/r4v-go" shaB
      [⟨"chg-r4v-2", "Verify go with untracked open claim ingests confirmed defects first", ["author-1"]⟩])
  let (sRev2, logGo1) ← enterToReviewRecorded "r4v-2" (init entry2.ownership) [] entry2 pol 200
  let rev2 ← expectOk "r4v-rev2" (ReviewStepReport.construct pol headB ["src/vgo.lean"] ["src/vgo.lean"] [])
  let (sDoc2, logGo2, _) ← stepRecorded "r4v-srev2" sRev2 logGo1 210 (.reviewStepReported entry2.runId rev2)
  let (sVer2, logGo3, _) ← stepRecorded "r4v-sdoc2" sDoc2 logGo2 220 (.cleanStepCompleted entry2.runId .document headB)
  let fGo ← expectOk "r4v-fgo" <|
    decodeGateFinding entry2.repo (mkConfirmedFindingRaw "f-r4v-go" "run-r4v-2" ["chg-r4v-2"]
      (some "unvalidated-boundary-input") "src/vgo.lean" "vgo-1" false)
  let goVerdict ← expectOk "r4v-mkgo"
    (VerifyVerdict.mkGo ⟨.machineChecked "lake build passed", [.openClaim "untracked open claim" none]⟩)
  let goWithOpenAndDef : VerifyStepReport :=
    { headSha := headB
      verdict := goVerdict
      findings := [fGo]
      unexpectedTestsDetected := false }
  let (sRca2, logGo4, _) ← stepRecorded "r4v-ver-go" sVer2 logGo3 230 (.verifyStepReported entry2.runId goWithOpenAndDef)
  let brRca2 ← getBr "r4v-br-rca2" sRca2 entry2.runId
  assertTrue "r4v-go-enters-rca-before-open-park" <|
    match brRca2.phase with
    | .firstPrinciplesRCA _ _ _ => brRca2.defects.length == 1 && sRca2.ledger.totalConfirmedDefectsObserved == 1
    | _ => false
  let defGo ← match brRca2.defects.head? with | some d => pure d | none => throw "[r4v] missing defGo"
  let pExcGo : ClosureProposal :=
    { defectId := defGo.defectId
      instanceAction := .requestScopedShippedException rat
      systemicAction := .requestOwnerAcceptedRisk rat
      certifier := .owner aliceH }
  let (sReVer2, logGo5, _) ← stepRecorded "r4v-exc-go" sRca2 logGo4 240
    (.submitClosureProposals entry2.runId (NonEmptyList.singleton pExcGo))
  let (sGoPark, logGo6, _) ← stepRecorded "r4v-go-excused-parks-open" sReVer2 logGo5 250
    (.verifyStepReported entry2.runId goWithOpenAndDef)
  let brGoPark ← getBr "r4v-br-gopark" sGoPark entry2.runId
  assertTrue "r4v-go-excused-parks-openclaim" <|
    match brGoPark.phase with
    | .parkedForOwner rs (.resumeSweepStep .verify _ _) =>
      (rs.toList.any fun | .verifyUntrackedOpenClaim _ => true | _ => false) &&
      sGoPark.ledger.totalConfirmedDefectsObserved == 1
    | _ => false
  let _ ← expectOk "r4v-go-snap" (validatePersistedSnapshot entry2.ownership (takeSnapshot sGoPark))
  let repGo ← expectOk "r4v-go-replay" (replayFull entry2.ownership logGo6)
  assertTrue "r4v-go-replay-eq" (repGo == sGoPark)

def checkRegR4CICleanupSafetyGuard : Except String Unit := do
  let pol ← mkPolicy "r4ci-pol" "park" false false
  let headB ← expectOk "r4ci-hb" (CommitSha.parse shaB)
  let headC ← expectOk "r4ci-hc" (CommitSha.parse shaC)
  let alice ← expectOk "r4ci-alice" (ActorId.parse "alice")
  let author1 ← expectOk "r4ci-a1" (ActorId.parse "author-1")
  let prRef ← expectOk "r4ci-pr" (PullRequestRef.parse "pr#401")
  let rat ← expectOk "r4ci-rat" (NonVacuousRationale.parse "Owner overrides flaky CI after inspecting published commit")
  let entry ← expectOk "r4ci-e" <|
    decodeGateEntryRequest (mkEntryRaw "run-r4ci-1" "cs-r4ci-1" "feat/r4ci" shaB
      [⟨"chg-r4ci-1", "Guard automatic worktree cleanup on dirty or head-mismatched custody", ["author-1"]⟩])
  let (sRev, log1) ← enterToReviewRecorded "r4ci" (init entry.ownership) [] entry pol 100
  let (sSw, log2) ← completeCleanSweepRecorded "r4ci-sw" sRev log1 pol entry.runId headB 110
  let plan ← expectOk "r4ci-plan" <|
    decodePrePushSafetyPlan
      { proposedHeadSha := headB.value
        expectedRemoteHeadSha := some shaA
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := "refs/vandv/archive/r4ci"
        gitStatus := cleanGitRaw }
  let kFacts ← getPendingKey "r4ci-kfacts" sSw entry.runId
  let (sPushW, log3, _) ← stepRecorded "r4ci-facts" sSw log2 120 (.effectCompleted kFacts (.publishFactsReady plan none))
  let kPush ← getPendingKey "r4ci-kpush" sPushW entry.runId
  let (sPrW, log4, _) ← stepRecorded "r4ci-push" sPushW log3 121 (.effectCompleted kPush (.pushSucceeded headB))
  let kPr ← getPendingKey "r4ci-kpr" sPrW entry.runId
  let (sAwaitCI, log5, _) ← stepRecorded "r4ci-prpub" sPrW log4 122
    (.effectCompleted kPr (.pullRequestPublished prRef "main" headB true true))
  let (_, cmdsNormal) ← stepAppended "r4ci-normal-clean" sAwaitCI 125 (.forgeCIReported entry.runId (.checksPassed headB))
  assertTrue "r4ci-normal-emits-cleanup" (cmdsNormal == [.cleanupWorktree entry.runId "wt-1"])
  let aliceH ← expectOk "r4ci-aliceH" (AuthorityProof.mintOwner entry.ownership alice .humanOwner .explicitInteractive [author1])
  let (sDirtyPark, log6, _) ← stepRecorded "r4ci-crash-dirty" sAwaitCI log5 130
    (.resumeInterruptedStep entry.runId headB .dirtyUncommitted)
  let (sDirtyCI, log7, _) ← stepRecorded "r4ci-retry-dirty" sDirtyPark log6 131
    (.ownerDecided (some entry.runId) (.retryParkedStep aliceH))
  let (sPassPark, log8, cmdsDirtyPass) ← stepRecorded "r4ci-pass-dirty" sDirtyCI log7 132
    (.forgeCIReported entry.runId (.checksPassed headB))
  assertTrue "r4ci-dirty-pass-no-autoclean" cmdsDirtyPass.isEmpty
  let brPassPark ← getBr "r4ci-br-passpark" sPassPark entry.runId
  assertTrue "r4ci-dirty-pass-parks-cleanup" <|
    match brPassPark.phase with
    | .parkedForOwner rs (.resumeCleanup (.cleanPass h (some p))) =>
      h == headB && p == prRef && (rs.toList.any fun | .pushSafetyBlocked _ => true | _ => false)
    | _ => false
  let _ ← expectOk "r4ci-dirty-pass-snap" (validatePersistedSnapshot entry.ownership (takeSnapshot sPassPark))
  let (_, cmdsNoCiDirty) ← stepAppended "r4ci-noci-dirty" sDirtyCI 132
    (.forgeCIReported entry.runId (.noCiConfigured headB))
  assertTrue "r4ci-dirty-noci-no-autoclean" cmdsNoCiDirty.isEmpty
  let (sRetryClean, log9, cmdsRetryClean) ← stepRecorded "r4ci-owner-retry-clean" sPassPark log8 133
    (.ownerDecided (some entry.runId) (.retryCleanup aliceH))
  assertTrue "r4ci-retry-cleanup-emits-cmd" (cmdsRetryClean == [.cleanupWorktree entry.runId "wt-1"])
  let kClean ← getPendingKey "r4ci-kclean" sRetryClean entry.runId
  let (sDone1, log10, _) ← stepRecorded "r4ci-cleaned" sRetryClean log9 134 (.effectCompleted kClean .worktreeCleaned)
  let repDone1 ← expectOk "r4ci-replay1" (replayFull entry.ownership log10)
  assertTrue "r4ci-replay1-eq" (repDone1 == sDone1)
  let (sHeadPark, _) ← stepAppended "r4ci-crash-head" sAwaitCI 140 (.resumeInterruptedStep entry.runId headC .clean)
  let (sHeadCI, _) ← stepAppended "r4ci-retry-head" sHeadPark 141 (.ownerDecided (some entry.runId) (.retryParkedStep aliceH))
  let (sHeadPassPark, cmdsHeadPass) ← stepAppended "r4ci-pass-head" sHeadCI 142
    (.forgeCIReported entry.runId (.checksPassed headB))
  assertTrue "r4ci-head-mismatch-no-autoclean" cmdsHeadPass.isEmpty
  let brHeadPark ← getBr "r4ci-br-headpark" sHeadPassPark entry.runId
  assertTrue "r4ci-head-mismatch-parks-cleanup" <|
    match brHeadPark.phase with
    | .parkedForOwner _ (.resumeCleanup (.cleanPass _ (some _))) => true
    | _ => false
  let (sCiFail, logO1, _) ← stepRecorded "r4ci-fail-dirty" sDirtyCI log7 150
    (.forgeCIReported entry.runId (.checksFailed headB (NonEmptyList.singleton "ci/build")))
  let (sOvPark, logO2, cmdsOv) ← stepRecorded "r4ci-override-dirty" sCiFail logO1 151
    (.ownerDecided (some entry.runId) (.overrideBlockingCI aliceH rat))
  assertTrue "r4ci-override-dirty-no-autoclean" cmdsOv.isEmpty
  let brOvPark ← getBr "r4ci-br-ovpark" sOvPark entry.runId
  assertTrue "r4ci-override-parks-cleanup" <|
    match brOvPark.phase with
    | .parkedForOwner rs (.resumeCleanup (.passedWithClosure h (some p) true)) =>
      h == headB && p == prRef && brOvPark.passedWithOverride && brOvPark.ciOverrideRationale == some rat &&
      (rs.toList.any fun | .pushSafetyBlocked _ => true | _ => false)
    | _ => false
  let _ ← expectOk "r4ci-override-snap" (validatePersistedSnapshot entry.ownership (takeSnapshot sOvPark))
  let (sOvRetry, logO3, cmdsOvRetry) ← stepRecorded "r4ci-ov-retry-clean" sOvPark logO2 152
    (.ownerDecided (some entry.runId) (.retryCleanup aliceH))
  assertTrue "r4ci-ov-retry-emits-cmd" (cmdsOvRetry == [.cleanupWorktree entry.runId "wt-1"])
  let kOvClean ← getPendingKey "r4ci-kovclean" sOvRetry entry.runId
  let (sOvDone, logO4, _) ← stepRecorded "r4ci-ov-cleaned" sOvRetry logO3 153 (.effectCompleted kOvClean .worktreeCleaned)
  let repOv ← expectOk "r4ci-replay-ov" (replayFull entry.ownership logO4)
  assertTrue "r4ci-replay-ov-eq" (repOv == sOvDone)

def checkRegR4PublishToClosureRestoresCustody : Except String Unit := do
  let pol ← mkPolicy "r4pc-pol" "park" true false
  let headB ← expectOk "r4pc-hb" (CommitSha.parse shaB)
  let headC ← expectOk "r4pc-hc" (CommitSha.parse shaC)
  let headD ← expectOk "r4pc-hd" (CommitSha.parse shaD)
  let alice ← expectOk "r4pc-alice" (ActorId.parse "alice")
  let author1 ← expectOk "r4pc-a1" (ActorId.parse "author-1")
  let checker1 ← expectOk "r4pc-ch1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "r4pc-fx1" (ActorId.parse "fixer-1")
  let prRef ← expectOk "r4pc-pr" (PullRequestRef.parse "pr#402")
  assertTrue "r4pc-helper-preserves-dirty-pipeline" <|
    restorePipelineCustodyFromPush (some (.pipelineOwned "wt-x" headB headC .dirtyUncommitted)) headB headD ==
      some (.pipelineOwned "wt-x" headB headC .dirtyUncommitted)
  let entry1 ← expectOk "r4pc-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-r4pc-b1" "cs-r4pc-b1" "feat/r4pc-b1" shaB
      [⟨"chg-r4pc-1", "Branch one entering publish with deferred defect on shared source", ["author-1"]⟩])
  let (s0, log0, _) ← stepRecorded "r4pc-ent1" (init entry1.ownership) [] 100 (.enterChangeSet entry1)
  let kPol1 ← getPendingKey "r4pc-kpol1" s0 entry1.runId
  let (s1, log1, _) ← stepRecorded "r4pc-pol1" s0 log0 101 (.effectCompleted kPol1 (.policyLoaded pol))
  let kWt1 ← getPendingKey "r4pc-kwt1" s1 entry1.runId
  let (s2, log2, _) ← stepRecorded "r4pc-wt1" s1 log1 102 (.effectCompleted kWt1 (.worktreePrepared "wt-b1-real" headB .clean))
  let kReb1 ← getPendingKey "r4pc-kreb1" s2 entry1.runId
  let (sRev1, log3, _) ← stepRecorded "r4pc-reb1" s2 log2 103 (.effectCompleted kReb1 (.rebaseCompleted headB .clean true true []))
  let f1 ← expectOk "r4pc-f1" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-r4pc-1" "run-r4pc-b1" ["chg-r4pc-1"]
      (some "unvalidated-boundary-input") "src/r4pc.lean" "r4pc-1" false)
  let rep1 ← expectOk "r4pc-rep1" (ReviewStepReport.construct pol headB ["src/r4pc.lean"] ["src/r4pc.lean"] [f1])
  let (sRca1, log4, _) ← stepRecorded "r4pc-rev1" sRev1 log3 110 (.reviewStepReported entry1.runId rep1)
  let def1 ← match (← getBr "r4pc-br1" sRca1 entry1.runId).defects.head? with | some d => pure d | none => throw "[r4pc] missing def1"
  let cp1 ← expectOk "r4pc-cp1" (AuthorityProof.mintIndependentChecker entry1.repo checker1 .independentChecker .unattendedAutomation [author1])
  let pDef1 : ClosureProposal :=
    { defectId := def1.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .independentChecker cp1
      fixerActor := some fixer1 }
  let (sRepW1, log5, _) ← stepRecorded "r4pc-sub1" sRca1 log4 120 (.submitClosureProposals entry1.runId (NonEmptyList.singleton pDef1))
  let kRep1 ← getPendingKey "r4pc-krep1" sRepW1 entry1.runId
  let (sRebW2, log6, _) ← stepRecorded "r4pc-fix1" sRepW1 log5 130 (.effectCompleted kRep1 (.repairCommitLanded headC .clean fixer1 ["src/r4pc.lean"]))
  let kReb2 ← getPendingKey "r4pc-kreb2" sRebW2 entry1.runId
  let (sSw2, log7, _) ← stepRecorded "r4pc-reb2" sRebW2 log6 140 (.effectCompleted kReb2 (.rebaseCompleted headC .clean true true []))
  let (sFacts1, log8) ← completeCleanSweepRecorded "r4pc-cl2" sSw2 log7 pol entry1.runId headC 150
  let entry2 ← expectOk "r4pc-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-r4pc-b2" "cs-r4pc-b2" "feat/r4pc-b2" shaB
      [⟨"chg-r4pc-2", "Parallel branch two expiring deferred SM1 on same source", ["author-2"]⟩])
  let (sBoth, logBoth) ← enterToReviewRecorded "r4pc-b2" sFacts1 log8 entry2 pol 200
  let f2 ← expectOk "r4pc-f2" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-r4pc-2" "run-r4pc-b2" ["chg-r4pc-2"]
      (some "unvalidated-boundary-input") "src/r4pc.lean" "r4pc-2" false)
  let rep2 ← expectOk "r4pc-rep2" (ReviewStepReport.construct pol headB ["src/r4pc.lean"] ["src/r4pc.lean"] [f2])
  let planC ← expectOk "r4pc-planC" <|
    decodePrePushSafetyPlan
      { proposedHeadSha := headC.value
        expectedRemoteHeadSha := some shaA
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := "refs/vandv/archive/r4pc"
        gitStatus := cleanGitRaw }
  let kFacts1 ← getPendingKey "r4pc-kf1" sBoth entry1.runId
  let (sPushW, logPushW, _) ← stepRecorded "r4pc-facts1" sBoth logBoth 210 (.effectCompleted kFacts1 (.publishFactsReady planC none))
  let kPush1 ← getPendingKey "r4pc-kp1" sPushW entry1.runId
  let (sStranded, logStr, _) ← stepRecorded "r4pc-cas1" sPushW logPushW 220 (.effectCompleted kPush1 (.pushCasConflict headD))
  let (sStrExp, logStrExp, _) ← stepRecorded "r4pc-b2-expA" sStranded logStr 230 (.reviewStepReported entry2.runId rep2)
  let aliceH ← expectOk "r4pc-aliceH" (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [author1, fixer1])
  let (s3A, log3A, _) ← stepRecorded "r4pc-3a-retry" sStrExp logStrExp 240 (.ownerDecided (some entry1.runId) (.retryParkedStep aliceH))
  let br3A ← getBr "r4pc-br3a" s3A entry1.runId
  assertTrue "r4pc-3a-restores-pipelineOwned" (br3A.custody == some (.pipelineOwned "wt-b1-real" headB headC .clean))
  let (s3ARep, log3ARep, _) ← stepRecorded "r4pc-3a-directRepair" s3A log3A 250
    (.ownerDecided (some entry1.runId) (.directRepair aliceH .review fixer1 none))
  let _ ← expectOk "r4pc-3a-snap" (validatePersistedSnapshot entry1.ownership (takeSnapshot s3ARep))
  let rep3A ← expectOk "r4pc-3a-replay" (replayFull entry1.ownership log3ARep)
  assertTrue "r4pc-3a-replay-eq" (rep3A == s3ARep)
  let (sPushExp, _) ← stepAppended "r4pc-b2-expB" sPushW 230 (.reviewStepReported entry2.runId rep2)
  let headA ← expectOk "r4pc-ha" (CommitSha.parse shaA)
  let (s3B, _) ← stepAppended "r4pc-3b-reconcile" sPushExp 240 (.reconcilePendingEffect kPush1 (.remoteRefObserved (some headA)))
  let br3B ← getBr "r4pc-br3b" s3B entry1.runId
  assertTrue "r4pc-3b-restores-pipelineOwned" (br3B.custody == some (.pipelineOwned "wt-b1-real" headB headC .clean))
  let _ ← stepAppended "r4pc-3b-directRepair" s3B 250 (.ownerDecided (some entry1.runId) (.directRepair aliceH .review fixer1 none))
  let (sRetryFacts, _) ← stepAppended "r4pc-3c-retryfacts" sStranded 225 (.ownerDecided (some entry1.runId) (.retryParkedStep aliceH))
  let kFacts2 ← getPendingKey "r4pc-kf2" sRetryFacts entry1.runId
  let (sRetryFactsExp, _) ← stepAppended "r4pc-b2-expC" sRetryFacts 230 (.reviewStepReported entry2.runId rep2)
  let (s3C, _) ← stepAppended "r4pc-3c-factsready" sRetryFactsExp 240 (.effectCompleted kFacts2 (.publishFactsReady planC none))
  let br3C ← getBr "r4pc-br3c" s3C entry1.runId
  assertTrue "r4pc-3c-restores-pipelineOwned" (br3C.custody == some (.pipelineOwned "wt-b1-real" headB headC .clean))
  let _ ← stepAppended "r4pc-3c-directRepair" s3C 250 (.ownerDecided (some entry1.runId) (.directRepair aliceH .review fixer1 none))
  let livePr : ForgePRInfo := { prRef := prRef, branch := "feat/r4pc-b1", liveBaseBranch := "main" }
  let (sAttWait, _) ← stepAppended "r4pc-3d-facts-pr" sRetryFacts 228 (.effectCompleted kFacts2 (.publishFactsReady planC (some livePr)))
  let kAtt ← getPendingKey "r4pc-katt" sAttWait entry1.runId
  let (sAttExp, _) ← stepAppended "r4pc-b2-expD" sAttWait 230 (.reviewStepReported entry2.runId rep2)
  let (s3D, _) ← stepAppended "r4pc-3d-attwritten" sAttExp 240 (.effectCompleted kAtt (.prePushAttestationWritten prRef headC))
  let br3D ← getBr "r4pc-br3d" s3D entry1.runId
  assertTrue "r4pc-3d-restores-pipelineOwned" (br3D.custody == some (.pipelineOwned "wt-b1-real" headB headC .clean))
  let _ ← stepAppended "r4pc-3d-directRepair" s3D 250 (.ownerDecided (some entry1.runId) (.directRepair aliceH .review fixer1 none))

def checkRegR4AbortHeadMismatchGuard : Except String Unit := do
  let pol ← mkPolicy "r4ab-pol" "park" false false
  let headB ← expectOk "r4ab-hb" (CommitSha.parse shaB)
  let headC ← expectOk "r4ab-hc" (CommitSha.parse shaC)
  let alice ← expectOk "r4ab-alice" (ActorId.parse "alice")
  let author1 ← expectOk "r4ab-a1" (ActorId.parse "author-1")
  let prRef ← expectOk "r4ab-pr" (PullRequestRef.parse "pr#403")
  let entry1 ← expectOk "r4ab-e1" <|
    decodeGateEntryRequest (mkEntryRaw "run-r4ab-1" "cs-r4ab-1" "feat/r4ab-ci" shaB
      [⟨"chg-r4ab-1", "Guard abortRun against clean head-mismatched worktree cleanup", ["author-1"]⟩])
  let (sRev, log1) ← enterToReviewRecorded "r4ab-1" (init entry1.ownership) [] entry1 pol 100
  let (sSw, log2) ← completeCleanSweepRecorded "r4ab-sw" sRev log1 pol entry1.runId headB 110
  let plan ← expectOk "r4ab-plan" <|
    decodePrePushSafetyPlan
      { proposedHeadSha := headB.value
        expectedRemoteHeadSha := some shaA
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := "refs/vandv/archive/r4ab"
        gitStatus := cleanGitRaw }
  let kFacts ← getPendingKey "r4ab-kf" sSw entry1.runId
  let (sPushW, log3, _) ← stepRecorded "r4ab-facts" sSw log2 120 (.effectCompleted kFacts (.publishFactsReady plan none))
  let kPush ← getPendingKey "r4ab-kp" sPushW entry1.runId
  let (sPrW, log4, _) ← stepRecorded "r4ab-push" sPushW log3 121 (.effectCompleted kPush (.pushSucceeded headB))
  let kPr ← getPendingKey "r4ab-kpr" sPrW entry1.runId
  let (sAwaitCI, log5, _) ← stepRecorded "r4ab-prpub" sPrW log4 122
    (.effectCompleted kPr (.pullRequestPublished prRef "main" headB true true))
  let aliceH ← expectOk "r4ab-aliceH" (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [author1])
  let (_, cmdsCleanPipeAbort) ← stepAppended "r4ab-clean-pipe-abort" sRev 108
    (.ownerDecided (some entry1.runId) (.abortRun aliceH "abort clean pipelineOwned at submittedHead"))
  assertTrue "r4ab-clean-pipe-at-subhead-emits-cleanup" (cmdsCleanPipeAbort == [.cleanupWorktree entry1.runId "wt-1"])
  let (sSwHeadPark, logSwP1, _) ← stepRecorded "r4ab-sw-head-mismatch" sRev log1 108
    (.resumeInterruptedStep entry1.runId headC .clean)
  let (sSwAb, logSwP2, cmdsSwAb) ← stepRecorded "r4ab-sw-head-abort" sSwHeadPark logSwP1 109
    (.ownerDecided (some entry1.runId) (.abortRun aliceH "abort interrupted sweeping unexpected commit"))
  assertTrue "r4ab-sw-unexpected-commit-no-cleanup" cmdsSwAb.isEmpty
  let brSwAb ← getBr "r4ab-br-swab" sSwAb entry1.runId
  assertTrue "r4ab-sw-aborted-preserves-custody" <|
    brSwAb.phase == .aborted "abort interrupted sweeping unexpected commit" headC &&
    brSwAb.custody == some (.pipelineOwned "wt-1" headB headC .clean)
  let _ ← expectOk "r4ab-sw-snap" (validatePersistedSnapshot entry1.ownership (takeSnapshot sSwAb))
  let repSwAb ← expectOk "r4ab-sw-replay" (replayFull entry1.ownership logSwP2)
  assertTrue "r4ab-sw-replay-eq" (repSwAb == sSwAb)
  let checker1 ← expectOk "r4ab-ch1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "r4ab-fx1" (ActorId.parse "fixer-1")
  let fRep ← expectOk "r4ab-frep" <|
    decodeGateFinding entry1.repo (mkConfirmedFindingRaw "f-r4ab-rep" "run-r4ab-1" ["chg-r4ab-1"]
      (some "unvalidated-boundary-input") "src/r4ab.lean" "r4ab-1" false)
  let repDef ← expectOk "r4ab-repdef" (ReviewStepReport.construct pol headB ["src/r4ab.lean"] ["src/r4ab.lean"] [fRep])
  let (sRcaAb, logR1, _) ← stepRecorded "r4ab-rca" sRev log1 108 (.reviewStepReported entry1.runId repDef)
  let defAb ← match (← getBr "r4ab-br-rca" sRcaAb entry1.runId).defects.head? with | some d => pure d | none => throw "[r4ab] missing defAb"
  let cpAb ← expectOk "r4ab-cp" (AuthorityProof.mintIndependentChecker entry1.repo checker1 .independentChecker .unattendedAutomation [author1])
  let pDefAb : ClosureProposal :=
    { defectId := defAb.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
      certifier := .independentChecker cpAb
      fixerActor := some fixer1 }
  let (sRepWAb, logR2, _) ← stepRecorded "r4ab-sub" sRcaAb logR1 109 (.submitClosureProposals entry1.runId (NonEmptyList.singleton pDefAb))
  let kRepAb ← getPendingKey "r4ab-krep" sRepWAb entry1.runId
  let (sRebWAb, logR3, _) ← stepRecorded "r4ab-fixland" sRepWAb logR2 110
    (.effectCompleted kRepAb (.repairCommitLanded headC .clean fixer1 ["src/r4ab.lean"]))
  let kRebAb ← getPendingKey "r4ab-kreb" sRebWAb entry1.runId
  let (sRepSwAb, logR4, _) ← stepRecorded "r4ab-reb-rep" sRebWAb logR3 111
    (.effectCompleted kRebAb (.rebaseCompleted headC .clean true true []))
  let aliceHFix ← expectOk "r4ab-aliceHFix" (AuthorityProof.mintOwner entry1.ownership alice .humanOwner .explicitInteractive [author1, fixer1])
  let (sUnarchAb, logR5, cmdsUnarchAb) ← stepRecorded "r4ab-abort-unarch-repair" sRepSwAb logR4 112
    (.ownerDecided (some entry1.runId) (.abortRun aliceHFix "abort unarchived gate repair commit"))
  assertTrue "r4ab-unarch-repair-no-cleanup" cmdsUnarchAb.isEmpty
  let brUnarchAb ← getBr "r4ab-br-unarch" sUnarchAb entry1.runId
  assertTrue "r4ab-unarch-repair-preserves-custody" <|
    brUnarchAb.phase == .aborted "abort unarchived gate repair commit" headC &&
    brUnarchAb.custody == some (.pipelineOwned "wt-1" headB headC .clean)
  let _ ← expectOk "r4ab-unarch-snap" (validatePersistedSnapshot entry1.ownership (takeSnapshot sUnarchAb))
  let repUnarch ← expectOk "r4ab-unarch-replay" (replayFull entry1.ownership logR5)
  assertTrue "r4ab-unarch-replay-eq" (repUnarch == sUnarchAb)
  let (_, cmdsNormalAbort) ← stepAppended "r4ab-normal-abort" sAwaitCI 125
    (.ownerDecided (some entry1.runId) (.abortRun aliceH "abort clean head-matched run"))
  assertTrue "r4ab-normal-abort-emits-cleanup" (cmdsNormalAbort == [.cleanupWorktree entry1.runId "wt-1"])
  let (sHeadPark, log6, _) ← stepRecorded "r4ab-crash-head" sAwaitCI log5 130
    (.resumeInterruptedStep entry1.runId headC .clean)
  let (sAbResCI, log7, cmdsAbResCI) ← stepRecorded "r4ab-abort-resumeci" sHeadPark log6 131
    (.ownerDecided (some entry1.runId) (.abortRun aliceH "abort with unpushed local commit"))
  assertTrue "r4ab-resumeci-no-cleanup" cmdsAbResCI.isEmpty
  let brAbResCI ← getBr "r4ab-br-resci" sAbResCI entry1.runId
  assertTrue "r4ab-resumeci-aborted-preserves-custody" <|
    brAbResCI.phase == .aborted "abort with unpushed local commit" headB &&
    brAbResCI.custody == some (.pipelineOwned "wt-1" headB headC .clean)
  let _ ← expectOk "r4ab-resci-snap" (validatePersistedSnapshot entry1.ownership (takeSnapshot sAbResCI))
  let repResCI ← expectOk "r4ab-resci-replay" (replayFull entry1.ownership log7)
  assertTrue "r4ab-resci-replay-eq" (repResCI == sAbResCI)
  let (sHeadCI, _) ← stepAppended "r4ab-retry-ci" sHeadPark 131 (.ownerDecided (some entry1.runId) (.retryParkedStep aliceH))
  let (sAbAwaitCI, cmdsAbAwaitCI) ← stepAppended "r4ab-abort-awaitci" sHeadCI 132
    (.ownerDecided (some entry1.runId) (.abortRun aliceH "abort awaitingCI with unpushed local commit"))
  assertTrue "r4ab-awaitci-no-cleanup" cmdsAbAwaitCI.isEmpty
  let brAbAwaitCI ← getBr "r4ab-br-awaitci" sAbAwaitCI entry1.runId
  assertTrue "r4ab-awaitci-aborted-preserves-custody" <|
    brAbAwaitCI.phase == .aborted "abort awaitingCI with unpushed local commit" headB &&
    brAbAwaitCI.custody == some (.pipelineOwned "wt-1" headB headC .clean)
  let entry2 ← expectOk "r4ab-e2" <|
    decodeGateEntryRequest (mkEntryRaw "run-r4ab-2" "cs-r4ab-2" "feat/r4ab-wt" shaB
      [⟨"chg-r4ab-2", "Guard abortRun after worktreeObserved head mismatch", ["author-1"]⟩])
  let (sW0, logW0, _) ← stepRecorded "r4ab-w-ent" (init entry2.ownership) [] 200 (.enterChangeSet entry2)
  let kWPol ← getPendingKey "r4ab-w-kpol" sW0 entry2.runId
  let (sW1, logW1, _) ← stepRecorded "r4ab-w-pol" sW0 logW0 201 (.effectCompleted kWPol (.policyLoaded pol))
  let kWWt ← getPendingKey "r4ab-w-kwt" sW1 entry2.runId
  let (sWPark, logW2, _) ← stepRecorded "r4ab-w-rec" sW1 logW1 202
    (.reconcilePendingEffect kWWt (.worktreeObserved "wt-1" headC .clean))
  let (sWAb, logW3, cmdsWAb) ← stepRecorded "r4ab-w-abort" sWPark logW2 203
    (.ownerDecided (some entry2.runId) (.abortRun aliceH "abort mismatched observed worktree"))
  assertTrue "r4ab-wt-mismatch-no-cleanup" cmdsWAb.isEmpty
  let brWAb ← getBr "r4ab-br-wab" sWAb entry2.runId
  assertTrue "r4ab-wt-aborted-preserves-custody" <|
    brWAb.phase == .aborted "abort mismatched observed worktree" headB &&
    brWAb.custody == some (.pipelineOwned "wt-1" headB headC .clean)
  let _ ← expectOk "r4ab-w-snap" (validatePersistedSnapshot entry2.ownership (takeSnapshot sWAb))
  let repW ← expectOk "r4ab-w-replay" (replayFull entry2.ownership logW3)
  assertTrue "r4ab-w-replay-eq" (repW == sWAb)

def runAllChecks : Except String Unit := do
  checkCleanPassAndProjections
  check408SiblingVsDistinctExpiry
  check409VerifyNoGoZeroFindingIsolation
  check420VerifyNoSurfaceOwnerClear
  checkO1CrossBranchPrincipalSwitching
  checkCase80AcceptedRiskStandsOnChronicChurn
  checkCase108InteractionDefectSplitOnEjection
  checkReplayEquivalenceAndUpstreamVerify
  checkReg1ShippedExceptionStagedSystemic
  checkReg2Pass1FactualProtectedPath
  checkReg3And4ParityAndPostRecurrenceElim
  checkReg5Case108SplitDeferralAndException
  checkReg6To9VerifyGuardWorktreeCustodyStranded
  checkReg10And11FVMetricsWindowAndLifetime
  checkRegRound2SplitAuthorityKeepStandingAbort
  checkRegRound3UpstreamVerifyPreservesStagedException
  checkRegR4VerifyInconclusiveAndGoIngest
  checkRegR4CICleanupSafetyGuard
  checkRegR4PublishToClosureRestoresCustody
  checkRegR4AbortHeadMismatchGuard

public def main : IO UInt32 := do
  match runAllChecks with
  | .ok () =>
    IO.println "vandv-core-smoke: all 20 end-to-end kernel, replay, projection, and regression suites passed"
    return 0
  | .error msg =>
    IO.eprintln s!"vandv-core-smoke FAILED: {msg}"
    return 1
