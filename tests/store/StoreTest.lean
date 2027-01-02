module

import VandVCore
import VandVShell.Posix
import VandVShell.Store

open VandVCore
open VandVShell.Posix
open VandVShell.Store
open VandVShell.Store.Codec

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"StoreTest FAILED: {label}")

def expectOk {ε α : Type} [Repr ε] (label : String) (r : Except ε α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"StoreTest FAILED ({label}): unexpected error {reprStr e}")

def expectErr {ε α : Type} (label : String) (r : Except ε α) : IO ε :=
  match r with
  | .error e => pure e
  | .ok _ => throw (IO.userError s!"StoreTest FAILED ({label}): expected error, got ok")

def expectErrEq {ε α : Type} [BEq ε] [Repr ε] (label : String) (want : ε) (r : Except ε α) : IO Unit := do
  let got ← expectErr label r
  if got != want then
    throw (IO.userError s!"StoreTest FAILED ({label}): expected {reprStr want}, got {reprStr got}")

def runLnS (target linkPath : String) : IO Unit := do
  let out ← IO.Process.output { cmd := "ln", args := #["-s", target, linkPath] }
  if out.exitCode != 0 then
    throw (IO.userError s!"ln -s failed: {out.stderr}")

def shaA : String := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def shaB : String := "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
def shaC : String := "cccccccccccccccccccccccccccccccccccccccc"
def shaD : String := "dddddddddddddddddddddddddddddddddddddddd"
def shaE : String := "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"

def cleanGitRaw : RawGitStatusPayload :=
  ⟨true, false, [], false, false, false⟩

def mkPolicy (repoStr : String) : IO TrustedPolicySnapshot := do
  let repo ← expectOk "pol-repo" (RepoId.parse repoStr)
  let sha ← expectOk "pol-sha" (CommitSha.parse shaA)
  let dig ← expectOk "pol-dig" (PolicyDigest.parse "sha256:9f86d081884c7d659a2feaa0c55ad015")
  let ctx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo
      trustedDefaultBranch := "main"
      trustedCommitSha := sha
      configDigest := dig
      prTemplateRegularBlob := false }
  let yamlStr :=
    String.intercalate "\n"
      [ "allow_repo_commands: true"
      , "disable_project_settings: false"
      , "no_ci: true"
      , "ignore_patterns:"
      , "  - \"*.lock\""
      , "commands:"
      , "  verify: \"lake build --wfail\""
      , "  lint: \"make lint\""
      , "review:"
      , "  max_fix_rounds: 3"
      , "verify:"
      , "  max_fix_rounds: 3"
      , "  no_surface: park"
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
      , "chronic_churn_threshold: 3" ]
  let decoded ← expectOk "pol-yaml" (decodeRepoConfigYaml ctx (.content yamlStr))
  pure decoded.policy

def mkEntry (repoStr runId csId branch headSha : String) (changes : List RawChangeEntry) :
    IO GateEntryRequest :=
  expectOk s!"entry-{runId}" <|
    decodeGateEntryRequest
      { repoId := repoStr
        changeSetId := csId
        runId
        branch
        defaultBranch := "main"
        submittedHeadSha := headSha
        repoOwners := ["alice", "coord-1"]
        humanOnlyGovernance := false
        changes
        nestedGateContext := false
        closingRefs := [] }

def mkFinding (repo : RepoId) (fid rid cid fileScope ckey : String) : IO GateFinding :=
  expectOk s!"finding-{fid}" <|
    decodeGateFinding repo
      { findingId := fid
        runId := rid
        category := "confirmed-defect"
        description := "Unvalidated boundary input accepted without strict parse"
        defectClass := some "unvalidated-boundary-input"
        scope := some ⟨"repo-file", fileScope, true⟩
        attributedChanges := [cid]
        rootCauses := [⟨"design", "Missing smart constructor boundary"⟩]
        contentKey := ckey
        repairIntroduced := false
        ruleFixTargetRepo := none
        flakeSource := ""
        carriesRiskAccept := false
        carriesClosure := false }

def stepAndCommit
    (label : String)
    (store : StoreHandle)
    (s : KernelState)
    (t : Nat)
    (ev : InputEvent)
    (forceSnap : Bool := false) : IO (KernelState × List EffectCommand) := do
  let disp ← expectOk s!"step-{label}" (step s t ev)
  expectOk s!"commit-{label}" (← commitStepDisposition store t ev disp (some s) forceSnap)

def getPendingKey (label : String) (s : KernelState) (rid : RunId) : IO IdempotencyKey :=
  match projectPendingRecovery s rid with
  | .probePendingEffect p => pure p.idempotencyKey
  | other => throw (IO.userError s!"StoreTest FAILED ({label}): expected probePendingEffect, got {reprStr other}")

def testColdReadOnlyProbe (base : String) : IO Unit := do
  let missingHome := base ++ "/cold-never-created"
  let repo ← expectOk "cold-repo" (RepoId.parse "owner/vandv-store")
  let rid ← expectOk "cold-rid" (RunId.parse "run-missing")
  expectErrEq "cold openReadOnly returns notFound" StoreError.notFound (← openReadOnly missingHome)
  expectErrEq "cold probeBranchStatusReadOnly returns notFound" StoreError.notFound
    (← probeBranchStatusReadOnly missingHome repo "feat/none")
  expectErrEq "cold probeRunStatusReadOnly returns notFound" StoreError.notFound
    (← probeRunStatusReadOnly missingHome repo rid)
  expectErrEq "cold probeRepoStatusReadOnly returns notFound" StoreError.notFound
    (← probeRepoStatusReadOnly missingHome repo)
  expectErrEq "cold probeFVMetricsReadOnly returns notFound" StoreError.notFound
    (← probeFVMetricsReadOnly missingHome repo)
  expectErrEq "cold missingHome was NOT created" PosixError.notFound (← lstatPath missingHome)

  let emptyHome := base ++ "/cold-empty-dir"
  let _ ← expectOk "mkdir emptyHome" (← mkdir0700 emptyHome false)
  expectErrEq "empty dir missing DB returns notFound" StoreError.notFound
    (← probeBranchStatusReadOnly emptyHome repo "feat/none")
  expectErrEq "no DB created in emptyHome" PosixError.notFound
    (← lstatPath (emptyHome ++ "/" ++ defaultDbFileName))
  expectErrEq "no WAL created in emptyHome" PosixError.notFound
    (← lstatPath (emptyHome ++ "/" ++ defaultDbFileName ++ "-wal"))
  expectErrEq "no SHM created in emptyHome" PosixError.notFound
    (← lstatPath (emptyHome ++ "/" ++ defaultDbFileName ++ "-shm"))

def testPermissionsAndSymlinks (base : String) : IO Unit := do
  let home := base ++ "/perm-home"
  let store ← expectOk "open perm-home" (← openReadWrite home)
  let hStat ← expectOk "lstat perm-home" (← lstatPath home)
  requireTrue "vandvHome is 0700 dir" (hStat.kind == .dir && hStat.mode == 0o700)
  let dbStat ← expectOk "lstat db" (← lstatPath store.dbPath)
  requireTrue "db is 0600 file" (dbStat.kind == .file && dbStat.mode == 0o600)
  let walStat ← expectOk "lstat wal" (← lstatPath (store.dbPath ++ "-wal"))
  requireTrue "wal is 0600 file" (walStat.kind == .file && walStat.mode == 0o600)
  let shmStat ← expectOk "lstat shm" (← lstatPath (store.dbPath ++ "-shm"))
  requireTrue "shm is 0600 file" (shmStat.kind == .file && shmStat.mode == 0o600)
  let (lfsPacked, _, lfsRows) ← VandVFFI.Sqlite.query store.db
    "SELECT sqlite_compileoption_used(?1)" #[2] #[0] #["DISABLE_LFS"]
  requireTrue "libvandv_sqlite compiled with SQLITE_DISABLE_LFS"
    (((lfsPacked >>> 32).toUInt32) == 0 && lfsRows == #[#[(1, (1, ""))]])
  let _ ← expectOk "close perm store" (← store.close)

  let symHome := base ++ "/sym-home"
  runLnS home symHome
  let e1 ← expectErr "openRw symlink home" (← openReadWrite symHome)
  requireTrue "openRw symlink home refused" (e1 == .posix .symlinkRefused)
  let e2 ← expectErr "openRo symlink home" (← openReadOnly symHome)
  requireTrue "openRo symlink home refused" (e2 == .posix .symlinkRefused)

  let linkDir := base ++ "/sym-db-dir"
  let _ ← expectOk "mkdir linkDir" (← mkdir0700 linkDir false)
  runLnS store.dbPath (linkDir ++ "/" ++ defaultDbFileName)
  let e3 ← expectErr "openRw symlink db" (← openReadWrite linkDir)
  requireTrue "openRw symlink db refused" (e3 == .posix .symlinkRefused)
  let e4 ← expectErr "openRo symlink db" (← openReadOnly linkDir)
  requireTrue "openRo symlink db refused" (e4 == .posix .symlinkRefused)

  let e5 ← expectErr "traversal dbRelName" (← openReadWrite home "../escape.sqlite3")
  match e5 with
  | .invalidArg _ => pure ()
  | other => throw (IO.userError s!"expected invalidArg for traversal, got {reprStr other}")

def testRollbackReplayIdempotencyAndRecovery (base : String) : IO Unit := do
  let home := base ++ "/lifecycle-home"
  let repoStr := "owner/vandv-store"
  let cfg : StoreConfig := { snapshotInterval := 3, maxSnapshotsPerRepo := 3 }
  let store ← expectOk "open lifecycle store" (← openReadWrite home defaultDbFileName cfg)
  let pol ← mkPolicy repoStr
  let headB ← expectOk "hb" (CommitSha.parse shaB)
  let headC ← expectOk "hc" (CommitSha.parse shaC)
  let headE ← expectOk "he" (CommitSha.parse shaE)
  let author1 ← expectOk "a1" (ActorId.parse "author-1")
  let checker1 ← expectOk "c1" (ActorId.parse "checker-1")
  let fixer1 ← expectOk "f1" (ActorId.parse "fixer-1")

  let e1 ← mkEntry repoStr "run-1" "cs-1" "feat/store-1" shaB
    [⟨"chg-1", "Implement parameterized SQLite WAL journal and snapshot store", ["author-1"]⟩]
  let s0 := init e1.ownership
  let (s1, cmds1) ← stepAndCommit "e1-enter" store s0 1000 (.enterChangeSet e1)
  requireTrue "cmds1 loadPolicy" (cmds1.length == 1)
  let k1 ← getPendingKey "k1" s1 e1.runId
  let pend1 ← expectOk "pend1" (← loadPendingEffects store e1.repo)
  requireTrue "pend1 materialized" (pend1.length == 1 && pend1.head?.map (·.idempotencyKey) == some k1)

  let disp2 ← expectOk "step-pol-for-fault" (step s1 1010 (.effectCompleted k1 (.policyLoaded pol)))
  let faultRes ← commitStepDispositionWithHook store 1010 (.effectCompleted k1 (.policyLoaded pol)) disp2
    (some s1) true (some (pure (.error (.faultInjected "injected mid-tx failure"))))
  expectErrEq "fault returned faultInjected" (StoreError.faultInjected "injected mid-tx failure") faultRes
  let entriesAfterFault ← expectOk "entries after fault" (← loadAllJournalEntries store e1.repo)
  requireTrue "atomic rollback kept 1 journal row" (entriesAfterFault.length == 1 && entriesAfterFault.head?.map (·.seqNo) == some 1)
  let pendAfterFault ← expectOk "pend after fault" (← loadPendingEffects store e1.repo)
  requireTrue "atomic rollback kept k1 pending effect" (pendAfterFault.length == 1 && pendAfterFault.head?.map (·.idempotencyKey) == some k1)
  let snapCountAfterFault ← expectOk "snapCount after fault" (← countSnapshots store e1.repo)
  requireTrue "atomic rollback kept 0 snapshots" (snapCountAfterFault == 0)
  let statusAfterFault ← expectOk "status after fault" (← probeBranchStatusReadOnly home e1.repo "feat/store-1")
  requireTrue "atomic rollback kept status at k1" (statusAfterFault.bind (·.awaitingEffectKey) == some k1)
  let rehydAfterFault ← expectOk "rehyd after fault" (← rehydrateRepoState store e1.ownership)
  requireTrue "rehydrate after fault matches s1" (rehydAfterFault == s1)

  let (updPacked, _) ← VandVFFI.Sqlite.exec store.db
    "UPDATE journal_entries SET timestamp_ms = ?1 WHERE repo = ?2 AND seq_no = ?3"
    #[1, 2, 1] #[9999, 0, 1] #["", e1.repo.value, ""]
  requireTrue "journal append-only update trigger" (((updPacked >>> 32).toUInt32) == 5)
  let (delPacked, _) ← VandVFFI.Sqlite.exec store.db
    "DELETE FROM journal_entries WHERE repo = ?1 AND seq_no = ?2"
    #[2, 1] #[0, 1] #[e1.repo.value, ""]
  requireTrue "journal append-only delete trigger" (((delPacked >>> 32).toUInt32) == 5)

  let (s2, _) ← stepAndCommit "e1-pol" store s1 1010 (.effectCompleted k1 (.policyLoaded pol))
  let k2 ← getPendingKey "k2" s2 e1.runId
  let (s3, _) ← stepAndCommit "e1-wt" store s2 1020 (.effectCompleted k2 (.worktreePrepared "wt-store-1" headB .clean))
  let k3 ← getPendingKey "k3" s3 e1.runId
  let (recState3, recPlan3) ← expectOk "recover awaitingEffect" (← recoverPendingEffects store e1.ownership e1.runId)
  requireTrue "recover state matches s3" (recState3 == s3)
  requireTrue "recover plan is probePendingEffect k3" <|
    match recPlan3 with
    | .probePendingEffect p => p.idempotencyKey == k3
    | _ => false

  let (s4, _) ← stepAndCommit "e1-reb" store s3 1030 (.effectCompleted k3 (.rebaseCompleted headB .clean true true []))
  let (_, recPlan4) ← expectOk "recover sweeping" (← recoverPendingEffects store e1.ownership e1.runId)
  requireTrue "recover sweeping plan is probeWorktreeAndResume" (recPlan4 == .probeWorktreeAndResume)
  let pend4 ← expectOk "pend4 empty during sweep" (← loadPendingEffects store e1.repo)
  requireTrue "pend4 has zero rows during sweep" pend4.isEmpty

  let f1 ← mkFinding e1.repo "f-store-1" "run-1" "chg-1" "src/store.lean" "store-key-1"
  let revRep1 ← expectOk "revRep1" (ReviewStepReport.construct pol headB ["src/store.lean"] ["src/store.lean", "lake-manifest.lock"] [f1])
  let (s5, _) ← stepAndCommit "e1-rev1" store s4 1040 (.reviewStepReported e1.runId revRep1)
  let br5 ← match findBranchRunByRunId? s5 e1.runId with
    | some br => pure br
    | none => throw (IO.userError "missing br5")
  let def1 ← match br5.defects.head? with
    | some d => pure d
    | none => throw (IO.userError "missing def1")
  let checkerProof ← expectOk "checkerProof"
    (AuthorityProof.mintIndependentChecker e1.repo checker1 .independentChecker .unattendedAutomation [author1])
  let propElim : ClosureProposal :=
    { defectId := def1.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .proposeEliminatedUpstream (NonEmptyList.singleton .unrepresentableType) headE
      certifier := .independentChecker checkerProof
      fixerActor := some fixer1 }
  let (s6, _) ← stepAndCommit "e1-prop" store s5 1050 (.submitClosureProposals e1.runId (NonEmptyList.singleton propElim))
  let kVerUp ← getPendingKey "kVerUp" s6 e1.runId
  let (s7, _) ← stepAndCommit "e1-verup" store s6 1060 (.effectCompleted kVerUp (.upstreamCommitVerified headE true true))
  let kRep ← getPendingKey "kRep" s7 e1.runId
  let (s8, _) ← stepAndCommit "e1-repair" store s7 1070 (.effectCompleted kRep (.repairCommitLanded headC .clean fixer1 ["src/store.lean"]))
  let kReb2 ← getPendingKey "kReb2" s8 e1.runId
  let (s9, _) ← stepAndCommit "e1-reb2" store s8 1080 (.effectCompleted kReb2 (.rebaseCompleted headC .clean true true []))
  let revRep2 ← expectOk "revRep2" (ReviewStepReport.construct pol headC ["src/store.lean"] ["src/store.lean", "lake-manifest.lock"] [])
  let (s10, _) ← stepAndCommit "e1-rev2" store s9 1090 (.reviewStepReported e1.runId revRep2)
  let (s11, _) ← stepAndCommit "e1-doc" store s10 1100 (.cleanStepCompleted e1.runId .document headC)
  let verRep ← expectOk "verRep"
    (decodeVerifyOutput pol ⟨true, headC.value, "go", none, [⟨"machine-checked", false, "lake build passed", none, false⟩], [], false⟩)
  let (s12, _) ← stepAndCommit "e1-ver" store s11 1110 (.verifyStepReported e1.runId verRep)
  let (s13, _) ← stepAndCommit "e1-lint" store s12 1120 (.cleanStepCompleted e1.runId .lint headC)
  let kVerUp2 ← getPendingKey "kVerUp2" s13 e1.runId
  let (s14, _) ← stepAndCommit "e1-verup2" store s13 1130 (.effectCompleted kVerUp2 (.upstreamCommitVerified headE true true))
  let kFacts ← getPendingKey "kFacts" s14 e1.runId
  let plan ← expectOk "plan" <|
    decodePrePushSafetyPlan
      { proposedHeadSha := headC.value
        expectedRemoteHeadSha := some shaA
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := "refs/vandv/archive/store-1"
        gitStatus := cleanGitRaw }
  let (s15, _) ← stepAndCommit "e1-facts" store s14 1140 (.effectCompleted kFacts (.publishFactsReady plan none))
  let kPush ← getPendingKey "kPush" s15 e1.runId
  let (s16, _) ← stepAndCommit "e1-push" store s15 1150 (.effectCompleted kPush (.pushSucceeded headC))
  let kPr ← getPendingKey "kPr" s16 e1.runId
  let prRef ← expectOk "prRef" (PullRequestRef.parse "pr#12")
  let (s17, _) ← stepAndCommit "e1-pr" store s16 1160 (.effectCompleted kPr (.pullRequestPublished prRef "main" headC true true))
  let kClean ← getPendingKey "kClean" s17 e1.runId
  let (s18, _) ← stepAndCommit "e1-clean" store s17 1170 (.reconcilePendingEffect kClean .worktreeMissing)

  let (_, recPlanDone) ← expectOk "recover terminal" (← recoverPendingEffects store e1.ownership e1.runId)
  requireTrue "recover terminal is noneRequired" (recPlanDone == .noneRequired)
  let pendDone ← expectOk "pendDone" (← loadPendingEffects store e1.repo)
  requireTrue "pendDone is empty" pendDone.isEmpty

  let entriesBeforeNoOp ← expectOk "entries before noop" (← loadAllJournalEntries store e1.repo)
  requireTrue "18 journal entries committed" (entriesBeforeNoOp.length == 18 && s18.seqNo == 18)
  let noopDisp1 ← expectOk "step noop effectCompleted" (step s18 1180 (.effectCompleted kClean .worktreeCleaned))
  requireTrue "noopDisp1 is idempotentNoOp" (!noopDisp1.shouldAppendJournal)
  let (sNoOp1, cmdsNoOp1) ← expectOk "commit noop1" (← commitStepDisposition store 1180 (.effectCompleted kClean .worktreeCleaned) noopDisp1 (some s18))
  requireTrue "noop1 state and empty cmds" (sNoOp1 == s18 && cmdsNoOp1.isEmpty)
  let noopDisp2 ← expectOk "step noop reconcile" (step s18 1181 (.reconcilePendingEffect kClean .worktreeMissing))
  requireTrue "noopDisp2 is idempotentNoOp" (!noopDisp2.shouldAppendJournal)
  let (sNoOp2, cmdsNoOp2) ← expectOk "commit noop2" (← commitStepDisposition store 1181 (.reconcilePendingEffect kClean .worktreeMissing) noopDisp2 (some s18))
  requireTrue "noop2 state and empty cmds" (sNoOp2 == s18 && cmdsNoOp2.isEmpty)
  let entriesAfterNoOp ← expectOk "entries after noop" (← loadAllJournalEntries store e1.repo)
  requireTrue "idempotentNoOp appended zero rows" (entriesAfterNoOp.length == 18)

  let e2 ← mkEntry repoStr "run-2" "cs-2" "feat/store-2" shaD
    [⟨"chg-2", "Parallel tail event after snapshot boundary", ["author-1"]⟩]
  let (s19, _) ← stepAndCommit "e2-enter" store s18 1200 (.enterChangeSet e2)

  let snapCount ← expectOk "snapCount bounded" (← countSnapshots store e1.repo)
  requireTrue "snapshots bounded to <= 3" (snapCount == 3)
  let latestSnap? ← expectOk "latestSnap" (← loadLatestSnapshot store e1.repo)
  let latestSnap ← match latestSnap? with
    | some sn => pure sn
    | none => throw (IO.userError "expected persisted snapshot")
  requireTrue "latestSnap seq is 18 with tail 19" (latestSnap.snapshotSeq == 18 && latestSnap.schemaVersion == currentSchemaVersion)
  let rehydSnap ← expectOk "rehydrateRepoState" (← rehydrateRepoState store e1.ownership)
  let allEntries ← expectOk "allEntries" (← loadAllJournalEntries store e1.repo)
  let rehydFull ← expectOk "replayFull" (replayFull e1.ownership allEntries)
  requireTrue "replaySnapshot == replayFull == live s19" (rehydSnap == rehydFull && rehydSnap == s19)

  let rogue ← expectOk "rogue" (ActorId.parse "mallory")
  let wrongOwnership : RepoOwnership := { repo := e1.repo, owners := NonEmptyList.singleton rogue, humanOnlyGovernance := true }
  let badOwnErr ← expectErr "wrong expectedOwnership rejected" (← rehydrateRepoState store wrongOwnership)
  match badOwnErr with
  | .rehydration (.persistedAuthorityInvalid _) => pure ()
  | other => throw (IO.userError s!"expected persistedAuthorityInvalid, got {reprStr other}")

  let rolling ← expectOk "refreshRollingFVMetrics" (← refreshRollingFVMetrics store s19 5000)
  requireTrue "rolling lifetime matches projectFVMetrics" (rolling.lifetime == projectFVMetrics s19)
  requireTrue "rolling matches projectRollingFVMetrics" (rolling == projectRollingFVMetrics s19 allEntries 5000)
  let fvProbe ← expectOk "probeFVMetricsReadOnly" (← probeFVMetricsReadOnly home e1.repo)
  let fvSum ← match fvProbe with
    | some s => pure s
    | none => throw (IO.userError "expected persisted FV summary")
  requireTrue "persisted FV lifetime matches" (fvSum.lifetime == projectFVMetrics s19)
  requireTrue "persisted FV rolling matches" (fvSum.rolling == some rolling)

  let k2Enter ← getPendingKey "k2Enter" s19 e2.runId
  let (s20, _) ← stepAndCommit "e2-pol-clears-stale-rolling" store s19 5010 (.effectCompleted k2Enter (.policyLoaded pol))
  let fvAfterNewSeq ← expectOk "probeFVMetricsReadOnly after new seq" (← probeFVMetricsReadOnly home e1.repo)
  let fvSum2 ← match fvAfterNewSeq with
    | some s => pure s
    | none => throw (IO.userError "expected persisted FV summary after new seq")
  requireTrue "updated_seq_no advanced to 20" (fvSum2.updatedSeqNo == 20 && fvSum2.lifetime == projectFVMetrics s20)
  requireTrue "stale rolling summary cleared on newer lifetime commit" fvSum2.rolling.isNone

  let staleRefreshErr ← expectErr "refreshRollingFVMetrics rejects stale state" (← refreshRollingFVMetrics store s19 5020)
  match staleRefreshErr with
  | .schemaMismatch _ => pure ()
  | other => throw (IO.userError s!"expected schemaMismatch for stale refreshRollingFVMetrics, got {reprStr other}")
  let fvAfterStaleRefresh ← expectOk "probeFVMetricsReadOnly after stale refresh" (← probeFVMetricsReadOnly home e1.repo)
  let fvSum3 ← match fvAfterStaleRefresh with
    | some s => pure s
    | none => throw (IO.userError "expected persisted FV summary after stale refresh")
  requireTrue "stale refresh left updated_seq_no at 20"
    (fvSum3.updatedSeqNo == 20 && fvSum3.lifetime == projectFVMetrics s20 && fvSum3.rolling.isNone)

  let _ ← expectOk "stale upsertRollingFVInTx guarded by WHERE"
    (← withImmediateTx store.db (upsertRollingFVInTx store.db s19 rolling 5030))
  let fvAfterStaleRollingUpsert ← expectOk "probeFVMetricsReadOnly after stale rolling upsert" (← probeFVMetricsReadOnly home e1.repo)
  let fvSum4 ← match fvAfterStaleRollingUpsert with
    | some s => pure s
    | none => throw (IO.userError "expected persisted FV summary after stale rolling upsert")
  requireTrue "stale upsertRollingFVInTx did not regress seq 20"
    (fvSum4.updatedSeqNo == 20 && fvSum4.lifetime == projectFVMetrics s20 && fvSum4.rolling.isNone)

  let rolling20 ← expectOk "refreshRollingFVMetrics at current seq 20" (← refreshRollingFVMetrics store s20 5040)
  let _ ← expectOk "stale upsertLifetimeFVInTx guarded by WHERE"
    (← withImmediateTx store.db (upsertLifetimeFVInTx store.db s19 5050))
  let fvAfterStaleLifetimeUpsert ← expectOk "probeFVMetricsReadOnly after stale lifetime upsert" (← probeFVMetricsReadOnly home e1.repo)
  let fvSum5 ← match fvAfterStaleLifetimeUpsert with
    | some s => pure s
    | none => throw (IO.userError "expected persisted FV summary after stale lifetime upsert")
  requireTrue "stale upsertLifetimeFVInTx did not regress seq 20 or clear rolling20"
    (fvSum5.updatedSeqNo == 20 && fvSum5.computedAtMs == 5040 && fvSum5.rolling == some rolling20)

  let repoStatuses ← expectOk "probeRepoStatusReadOnly" (← probeRepoStatusReadOnly home e1.repo)
  requireTrue "repoStatuses has 2 branches" (repoStatuses.length == 2)
  let br1Status ← expectOk "probeBranchStatusReadOnly feat/store-1" (← probeBranchStatusReadOnly home e1.repo "feat/store-1")
  requireTrue "feat/store-1 status matches projection" (br1Status == some (projectBranchStatus s20 "feat/store-1"))
  let br2Status ← expectOk "probeBranchStatusReadOnly feat/store-2" (← probeBranchStatusReadOnly home e1.repo "feat/store-2")
  requireTrue "feat/store-2 status matches projection" (br2Status == some (projectBranchStatus s20 "feat/store-2"))
  let r2Status ← expectOk "probeRunStatusReadOnly run-2" (← probeRunStatusReadOnly home e1.repo e2.runId)
  requireTrue "run-2 status matches projection" (r2Status == some (projectRunStatus s20 e2.runId))

  let snapRt ← expectOk "snapshot codec roundtrip" (decodeSnapshotJson (encodeSnapshotJson latestSnap))
  requireTrue "snapshot codec exact equality" (snapRt == latestSnap)
  let entryRt ← expectOk "journal entry codec roundtrip" (decodeJournalEntryJson (encodeJournalEntryJson (allEntries.headD ⟨1, e1.repo, 0, .enterChangeSet e1⟩)))
  requireTrue "journal entry codec exact equality" (some entryRt == allEntries.head?)
  let _ ← expectOk "close lifecycle store" (← store.close)

def testReviewReportGlobMetacharFallback : IO Unit := do
  let repo ← expectOk "meta-repo" (RepoId.parse "owner/vandv-meta")
  let sha ← expectOk "meta-sha" (CommitSha.parse shaA)
  let headB ← expectOk "meta-hb" (CommitSha.parse shaB)
  let rid ← expectOk "meta-rid" (RunId.parse "run-meta-1")
  let dig ← expectOk "meta-dig" (PolicyDigest.parse "sha256:9f86d081884c7d659a2feaa0c55ad015")
  let ctx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo
      trustedDefaultBranch := "main"
      trustedCommitSha := sha
      configDigest := dig
      prTemplateRegularBlob := false }
  let yamlStr :=
    String.intercalate "\n"
      [ "allow_repo_commands: true"
      , "disable_project_settings: false"
      , "no_ci: true"
      , "ignore_patterns:"
      , "  - \"generated/[[]id[]]/page.tsx\""
      , "  - \"generated/[{]v1[}]/a.ts\""
      , "  - \"generated/wild[*]name[?]1.lock\""
      , "commands:"
      , "  verify: \"lake build --wfail\""
      , "review:"
      , "  max_fix_rounds: 3"
      , "verify:"
      , "  max_fix_rounds: 3"
      , "  no_surface: park"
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
      , "chronic_churn_threshold: 3" ]
  let decoded ← expectOk "meta-pol-yaml" (decodeRepoConfigYaml ctx (.content yamlStr))
  let reviewable := ["src/app.lean", "generated/i/page.tsx", "generated/wildXname11.lock"]
  let allChanged :=
    reviewable ++
    [ "generated/[id]/page.tsx"
    , "generated/{v1}/a.ts"
    , "generated/wild*name?1.lock" ]
  let rep ← expectOk "meta-rev-rep" (ReviewStepReport.construct decoded.policy headB reviewable allChanged [])
  requireTrue "meta trustedReviewablePaths excludes only literal ignored paths" (rep.trustedReviewablePaths == reviewable)
  let ev : PersistedEvent := .reviewStepReported rid rep
  let evJson := encodePersistedEventJson ev
  let evRt ← expectOk "meta-event-fallback-rt" (decodePersistedEventJson evJson)
  requireTrue "meta event fallback roundtrip exact equality" (evRt == ev)
  let entry : JournalEntry := { seqNo := 1, repo, timestampMs := 1234, event := ev }
  let entryJson := encodeJournalEntryJson entry
  let entryRt ← expectOk "meta-entry-fallback-rt" (decodeJournalEntryJson entryJson)
  requireTrue "meta journal entry fallback roundtrip exact equality" (entryRt == entry)

def testAuthorResweepCodecRoundtrip : IO Unit := do
  let repo ← expectOk "resweep-codec-repo" (RepoId.parse "owner/vandv-resweep")
  let rid ← expectOk "resweep-codec-rid" (RunId.parse "run-resweep-1")
  let branch ← expectOk "resweep-codec-branch" (BranchRef.parse "feat/resweep-codec" "main")
  let headA ← expectOk "resweep-codec-head-a" (CommitSha.parse shaA)
  let headC ← expectOk "resweep-codec-head-c" (CommitSha.parse shaC)
  let author1 ← expectOk "resweep-codec-a1" (ActorId.parse "author-1")
  let author2 ← expectOk "resweep-codec-a2" (ActorId.parse "author-2")
  let actors : NonEmptyList ActorId := ⟨author1, [author2]⟩
  let ev : PersistedEvent := .authorResweep rid headC actors
  requireTrue "author-resweep event kind" (persistedEventKind ev == "author-resweep")
  requireTrue "author-resweep eventRunId?" (eventRunId? ev == some rid)
  let evJson := encodePersistedEventJson ev
  let evRt ← expectOk "author-resweep event roundtrip" (decodePersistedEventJson evJson)
  requireTrue "author-resweep event roundtrip exact equality" (evRt == ev)
  let entry : JournalEntry := { seqNo := 7, repo, timestampMs := 2000, event := ev }
  let entryJson := encodeJournalEntryJson entry
  let entryRt ← expectOk "author-resweep journal entry roundtrip" (decodeJournalEntryJson entryJson)
  requireTrue "author-resweep journal entry roundtrip exact equality" (entryRt == entry)
  let cmd : EffectCommand := .prepareResweepWorktree rid repo branch headA headC
  let cmdJson := encodeEffectCommandJson cmd
  let cmdRt ← expectOk "prepare-resweep-worktree cmd roundtrip" (decodeEffectCommandJson cmdJson)
  requireTrue "prepare-resweep-worktree cmd roundtrip exact equality" (cmdRt == cmd)
  let key : IdempotencyKey := IdempotencyKey.derive repo rid 7 .prepareResweep
  let keyRt ← expectOk "prepare-resweep idempotency key roundtrip"
    (IdempotencyKey.decode repo.value rid.value 7 key.tag.wireName)
  requireTrue "prepare-resweep idempotency key exact equality" (keyRt == key)
  let pend : PendingEffect := { idempotencyKey := key, command := cmd }
  let target : EffectResumeTarget := .afterResweepWorktree headA headC CheckStep.allCore .review
  let phase : SM2Phase := .awaitingEffect pend target
  let phaseRt ← expectOk "after-resweep-worktree phase roundtrip" (decSM2Phase (encSM2Phase phase))
  requireTrue "after-resweep-worktree phase roundtrip exact equality" (phaseRt == phase)
  let parkResweep : SM2Phase :=
    .parkedForOwner (NonEmptyList.singleton (.pushSafetyBlocked "resweep prepare failed"))
      (.resumeResweepPrepare headA headC CheckStep.allCore .review)
  let parkResweepRt ← expectOk "resume-resweep-prepare phase roundtrip" (decSM2Phase (encSM2Phase parkResweep))
  requireTrue "resume-resweep-prepare phase roundtrip exact equality" (parkResweepRt == parkResweep)
  let effEv : PersistedEvent :=
    .effectCompleted key (.resweepWorktreePrepared headC .clean true ["src/app.lean", "tests/app.lean"])
  let effRt ← expectOk "resweep-worktree-prepared event roundtrip"
    (decodePersistedEventJson (encodePersistedEventJson effEv))
  requireTrue "resweep-worktree-prepared event roundtrip exact equality" (effRt == effEv)
  let recEv : PersistedEvent :=
    .reconcilePendingEffect key (.resweepWorktreeObserved headC .dirtyUncommitted ["src/app.lean"])
  let recRt ← expectOk "resweep-worktree-observed event roundtrip"
    (decodePersistedEventJson (encodePersistedEventJson recEv))
  requireTrue "resweep-worktree-observed event roundtrip exact equality" (recRt == recEv)
  let emptyActorsJson := renderJson (.obj
    [ ("kind", .str "author-resweep")
    , ("run_id", .str rid.value)
    , ("new_head", .str headC.value)
    , ("author_actors", .arr []) ])
  let _ ← expectErr "author-resweep empty author_actors rejected" (decodePersistedEventJson emptyActorsJson)
  let extraFieldJson := renderJson (.obj
    [ ("kind", .str "author-resweep")
    , ("run_id", .str rid.value)
    , ("new_head", .str headC.value)
    , ("author_actors", .arr [.str author1.value])
    , ("unexpected", .bool true) ])
  let _ ← expectErr "author-resweep unknown field rejected" (decodePersistedEventJson extraFieldJson)
  let badCmdJson := renderJson (.obj
    [ ("kind", .str "prepare-resweep-worktree")
    , ("run_id", .str rid.value)
    , ("repo", .str repo.value)
    , ("branch", encBranchRef branch)
    , ("parked_head", .str headA.value)
    , ("new_head", .str headC.value)
    , ("extra_key", .bool true) ])
  let _ ← expectErr "prepare-resweep-worktree unknown field rejected" (decodeEffectCommandJson badCmdJson)
  let csId ← expectOk "resweep-codec-cs" (ChangeSetId.parse "cs-resweep-codec-1")
  let chId ← expectOk "resweep-codec-chg" (ChangeId.parse "chg-resweep-codec-1")
  let chInt ← expectOk "resweep-codec-intent" (NonVacuousIntent.parse "Verify resweep_submitted_heads codec compatibility")
  let chRec : ChangeRecord :=
    { changeId := chId, repo := repo, intent := chInt, authorsAndFixers := NonEmptyList.singleton author1 }
  let brWithResweep : BranchRunState :=
    { branch := branch
      runId := rid
      changeSetId := csId
      submittedHead := headA
      resweepSubmittedHeads := [headC]
      closingRefs := []
      policy := none
      changes := [chRec]
      ejectedChanges := []
      sweptChanges := [chId]
      lastObservedChangedPaths := []
      custody := some (.userOwned headA)
      phase := parkResweep
      defects := []
      stagedClosures := []
      verifiedUpstreamCommits := []
      settledEffects := []
      reviewRepairRounds := 0
      verifyRepairRounds := 0
      autoFixUsed := { review := 0, verify := 0, lint := 0, document := 0 }
      reconcileAttempts := 0
      stepResumeAttempts := 0
      ciPollAttempts := 0
      sweepsCompleted := 0
      passedWithOverride := false
      ciOverrideRationale := none
      stepStartedAtMs := 100
      roundStartedAtMs := 100
      lastActivityAtMs := 100 }
  let brEnc := encBranchRunState brWithResweep
  let brRt ← expectOk "branch_run_state resweep_submitted_heads roundtrip" (decBranchRunState brEnc)
  requireTrue "branch_run_state resweep_submitted_heads exact equality"
    (brRt == brWithResweep && brRt.resweepSubmittedHeads == [headC])
  let legacyBrJson : JsonValue :=
    match brEnc with
    | .obj entries => .obj (entries.filter fun p => p.1 != "resweep_submitted_heads")
    | other => other
  let legacyBrRt ← expectOk "branch_run_state legacy missing resweep_submitted_heads decodes cleanly"
    (decBranchRunState legacyBrJson)
  requireTrue "branch_run_state legacy missing resweep_submitted_heads defaults to []"
    (legacyBrRt == { brWithResweep with resweepSubmittedHeads := [] })
  let badResweepHeadsJson : JsonValue :=
    match brEnc with
    | .obj entries =>
      .obj (entries.map fun p =>
        if p.1 == "resweep_submitted_heads" then ("resweep_submitted_heads", .arr [.str "not-a-sha"])
        else p)
    | other => other
  let _ ← expectErr "branch_run_state invalid resweep_submitted_heads element rejected"
    (decBranchRunState badResweepHeadsJson)

def medianNat (xs : List Nat) : Nat :=
  let sorted := xs.mergeSort (· <= ·)
  match sorted[sorted.length / 2]? with
  | some v => v
  | none => 0

def formatMs (ns : Nat) : String :=
  let us := ns / 1000
  let msWhole := us / 1000
  let msFrac := us % 1000
  let pad :=
    if msFrac < 10 then s!"00{msFrac}"
    else if msFrac < 100 then s!"0{msFrac}"
    else s!"{msFrac}"
  s!"{msWhole}.{pad}"

def testMeasuredLatencies (base : String) : IO Unit := do
  let home := base ++ "/bench-home"
  let repoStr := "owner/vandv-bench"
  let store ← expectOk "open bench store" (← openReadWrite home defaultDbFileName { snapshotInterval := 0, maxSnapshotsPerRepo := 4 })
  let repo ← expectOk "bench repo" (RepoId.parse repoStr)
  let alice ← expectOk "bench alice" (ActorId.parse "alice")
  let coord ← expectOk "bench coord" (ActorId.parse "coord-1")
  let ownership : RepoOwnership := { repo, owners := ⟨alice, [coord]⟩, humanOnlyGovernance := false }
  let mut s := init ownership
  let mut writeDurations : List Nat := []
  let numWrites : Nat := 25
  for i in [:numWrites] do
    let idx := i + 1
    let e ← mkEntry repoStr s!"run-b-{idx}" s!"cs-b-{idx}" s!"feat/bench-{idx}" shaB
      [⟨s!"chg-b-{idx}", s!"Durable write latency probe number {idx} with WAL fullfsync", ["author-1"]⟩]
    let ts := 10000 + idx
    let disp ← expectOk s!"bench-step-{idx}" (step s ts (.enterChangeSet e))
    let t0 ← IO.monoNanosNow
    let (s', _) ← expectOk s!"bench-commit-{idx}" (← commitStepDisposition store ts (.enterChangeSet e) disp (some s))
    let t1 ← IO.monoNanosNow
    writeDurations := writeDurations ++ [t1 - t0]
    s := s'
  let ro ← expectOk "open bench ro" (← openReadOnly home)
  let mut readDurations : List Nat := []
  let numReads : Nat := 50
  for i in [:numReads] do
    let idx := (i % numWrites) + 1
    let t0 ← IO.monoNanosNow
    let res ← expectOk s!"bench-read-{i}" (← ro.probeBranchStatus repo s!"feat/bench-{idx}")
    let t1 ← IO.monoNanosNow
    requireTrue s!"bench-read-{i} found" res.isSome
    readDurations := readDurations ++ [t1 - t0]
  let _ ← expectOk "close bench ro" (← ro.close)
  let mut coldReadDurations : List Nat := []
  for i in [:numWrites] do
    let idx := i + 1
    let t0 ← IO.monoNanosNow
    let res ← expectOk s!"bench-cold-read-{i}" (← probeBranchStatusReadOnly home repo s!"feat/bench-{idx}")
    let t1 ← IO.monoNanosNow
    requireTrue s!"bench-cold-read-{i} found" res.isSome
    coldReadDurations := coldReadDurations ++ [t1 - t0]
  let _ ← expectOk "close bench store" (← store.close)
  requireTrue "durable write latency samples collected" (writeDurations.length == numWrites)
  requireTrue "indexed status read latency samples collected" (readDurations.length == numReads)
  requireTrue "cold RO open+read latency samples collected" (coldReadDurations.length == numWrites)
  let medWriteNs := medianNat writeDurations
  let medReadNs := medianNat readDurations
  let medColdReadNs := medianNat coldReadDurations
  IO.println s!"vandv-store-test latency (diagnostic): median durable write = {formatMs medWriteNs} ms (N={numWrites}), median indexed status read = {formatMs medReadNs} ms (N={numReads}), median cold RO open+read = {formatMs medColdReadNs} ms (N={numWrites})"

def testAutoFixBudgetsCodecCompat : IO Unit := do
  let canonical : AutoFixBudgets := { review := 1, verify := 2, lint := 3, document := 4 }
  let enc := encAutoFixBudgets canonical
  requireTrue "encAutoFixBudgets omits legacy ci field" ((enc.getField? "ci").isNone)
  let rt ← expectOk "decAutoFixBudgets canonical 4-field roundtrip" (decAutoFixBudgets enc)
  requireTrue "decAutoFixBudgets canonical exact equality" (rt == canonical)
  let legacyJson : JsonValue :=
    .obj
      [ ("review", JsonValue.ofNat 1)
      , ("verify", JsonValue.ofNat 2)
      , ("lint", JsonValue.ofNat 3)
      , ("document", JsonValue.ofNat 4)
      , ("ci", JsonValue.ofNat 3) ]
  let legRt ← expectOk "decAutoFixBudgets accepts legacy persisted 5-field ci nat" (decAutoFixBudgets legacyJson)
  requireTrue "decAutoFixBudgets legacy matches canonical" (legRt == canonical)
  let badCiType : JsonValue :=
    .obj
      [ ("review", JsonValue.ofNat 1)
      , ("verify", JsonValue.ofNat 2)
      , ("lint", JsonValue.ofNat 3)
      , ("document", JsonValue.ofNat 4)
      , ("ci", .str "bad") ]
  requireTrue "decAutoFixBudgets must reject non-nat legacy ci value"
    (match decAutoFixBudgets badCiType with
     | .error (.schemaViolation f _) => f == "auto_fix_budgets.ci"
     | _ => false)
  let badUnknownKey : JsonValue :=
    .obj
      [ ("review", JsonValue.ofNat 1)
      , ("verify", JsonValue.ofNat 2)
      , ("lint", JsonValue.ofNat 3)
      , ("document", JsonValue.ofNat 4)
      , ("unknown_field", JsonValue.ofNat 1) ]
  requireTrue "decAutoFixBudgets must reject unknown field"
    (match decAutoFixBudgets badUnknownKey with
     | .error (.schemaViolation f detail) =>
       f == "auto_fix_budgets" && (detail.splitOn "unknown_field").length > 1
     | _ => false)

def testLegacyDocFactualAccuracyReplay (base : String) : IO Unit := do
  let home := base ++ "/legacy-doc-scope-home"
  let repoStr := "owner/vandv-legacy-doc"
  let store ← expectOk "legacy-doc open store" (← openReadWrite home defaultDbFileName { snapshotInterval := 2, maxSnapshotsPerRepo := 4 })
  let pol ← mkPolicy repoStr
  let headB ← expectOk "legacy-doc hb" (CommitSha.parse shaB)
  let alice ← expectOk "legacy-doc alice" (ActorId.parse "alice")
  let docEditor ← expectOk "legacy-doc editor" (ActorId.parse "doc-editor")
  let legacyRule ← expectOk "legacy-doc KnownRuleId.parse" (KnownRuleId.parse "rule:doc-factual-accuracy")
  requireTrue "legacy-doc KnownRuleId is docFactualAccuracy" (legacyRule == .docFactualAccuracy)
  let legacyScope ← expectOk "legacy-doc SpecificScope.parseKnownRule" (SpecificScope.parseKnownRule "rule:doc-factual-accuracy")
  let legacySource ← expectOk "legacy-doc DefectSource.construct" (DefectSource.construct pol.repo none (some legacyScope))
  requireTrue "legacy-doc rendered key matches historical format"
    (legacySource.key.render == "unclassified@rule:doc-factual-accuracy")
  let scopeRt ← expectOk "legacy-doc codec SpecificScope roundtrip" (decSpecificScope (encSpecificScope legacyScope))
  requireTrue "legacy-doc codec SpecificScope equality" (scopeRt == legacyScope)
  let sourceRt ← expectOk "legacy-doc codec DefectSource roundtrip" (decDefectSource (encDefectSource legacySource))
  requireTrue "legacy-doc codec DefectSource equality" (sourceRt == legacySource)

  let freshErr ← expectErr "legacy-doc fresh decodeGateFinding rejects unclassified rule:doc-factual-accuracy"
    (decodeGateFinding pol.repo
      { findingId := "f-fresh-catchall"
        runId := "run-legacy-1"
        category := "confirmed-defect"
        description := "Fresh unclassified catch-all doc finding must fail closed"
        defectClass := none
        scope := some ⟨"known-rule", "rule:doc-factual-accuracy", false⟩
        attributedChanges := ["chg-legacy-1"]
        rootCauses := [⟨"spec", "catch-all rule scope is rejected on fresh turns"⟩]
        contentKey := "fresh-catchall"
        repairIntroduced := false
        ruleFixTargetRepo := none
        flakeSource := ""
        carriesRiskAccept := false
        carriesClosure := false })
  match freshErr with
  | .invalidScope _ => pure ()
  | other => throw (IO.userError s!"StoreTest FAILED (legacy-doc fresh rejection): expected invalidScope, got {reprStr other}")

  let e1 ← mkEntry repoStr "run-legacy-1" "cs-legacy-1" "feat/legacy-doc" shaB
    [⟨"chg-legacy-1", "Replay historical SQLite journal and snapshot containing unclassified rule:doc-factual-accuracy", ["author-1"]⟩]
  let s0 := init e1.ownership
  let (s1, _) ← stepAndCommit "legacy-enter" store s0 2000 (.enterChangeSet e1)
  let k1 ← getPendingKey "legacy-k1" s1 e1.runId
  let (s2, _) ← stepAndCommit "legacy-pol" store s1 2010 (.effectCompleted k1 (.policyLoaded pol))
  let k2 ← getPendingKey "legacy-k2" s2 e1.runId
  let (s3, _) ← stepAndCommit "legacy-wt" store s2 2020 (.effectCompleted k2 (.worktreePrepared "wt-legacy-1" headB .clean))
  let k3 ← getPendingKey "legacy-k3" s3 e1.runId
  let (s4, _) ← stepAndCommit "legacy-reb" store s3 2030 (.effectCompleted k3 (.rebaseCompleted headB .clean true true []))
  let revClean ← expectOk "legacy-rev-clean" (ReviewStepReport.construct pol headB ["docs/guide.md"] ["docs/guide.md"] [])
  let (s5, _) ← stepAndCommit "legacy-rev" store s4 2040 (.reviewStepReported e1.runId revClean)

  let fid ← expectOk "legacy-fid" (FindingId.parse "f-legacy-doc-1")
  let cid ← expectOk "legacy-cid" (ChangeId.parse "chg-legacy-1")
  let rc ← expectOk "legacy-rc" (RootCause.construct .spec "Historical document finding stored before #71")
  let legacyFinding : ConfirmedDefectFinding :=
    { findingId := fid
      runId := e1.runId
      source := legacySource
      attributedChanges := OccurrenceKey.singleton cid
      rootCauses := NonEmptyList.singleton rc
      contentKey := "legacy-doc-drift-1"
      description := "Historical documentation factual drift stored with rule:doc-factual-accuracy"
      repairIntroduced := false }
  let (s6, _) ← stepAndCommit "legacy-doc-defect" store s5 2050
    (.pass1AutoEditReported e1.runId .document .documentFactualDefect headB ["docs/guide.md"] (some docEditor) [legacyFinding] [])

  let br6 ← match findBranchRunByRunId? s6 e1.runId with
    | some br => pure br
    | none => throw (IO.userError "StoreTest FAILED (legacy-doc): missing br6")
  let legDef ← match br6.defects.head? with
    | some d => pure d
    | none => throw (IO.userError "StoreTest FAILED (legacy-doc): missing legDef")
  let riskRat ← expectOk "legacy-risk-rat"
    (NonVacuousRationale.parse "Owner resolves historical unclassified doc-factual-accuracy record cleanly after upgrade")
  let checker1 ← expectOk "legacy-checker" (ActorId.parse "checker-1")
  let author1 ← expectOk "legacy-author" (ActorId.parse "author-1")
  let fixer1 ← expectOk "legacy-fixer" (ActorId.parse "fixer-1")
  let checkerProof ← expectOk "legacy-checker-proof"
    (AuthorityProof.mintIndependentChecker e1.repo checker1 .independentChecker .unattendedAutomation [author1, docEditor, fixer1])
  let riskProp : ClosureProposal :=
    { defectId := legDef.defectId
      instanceAction := .fixedBeforeLanding
      systemicAction := .requestOwnerAcceptedRisk riskRat
      certifier := .independentChecker checkerProof
      fixerActor := some fixer1 }
  let (s6b, _) ← stepAndCommit "legacy-park-for-owner-snap" store s6 2055
    (.submitClosureProposals e1.runId (NonEmptyList.singleton riskProp)) true

  let ownerProof ← expectOk "legacy-owner-proof"
    (AuthorityProof.mintOwner e1.ownership alice .humanOwner .explicitInteractive [author1, docEditor, fixer1])
  let (s7, _) ← stepAndCommit "legacy-owner-accept-tail" store s6b 2060
    (.ownerDecided e1.runId (.acceptSystemicRisk ownerProof legacySource riskRat))

  let latestSnap? ← expectOk "legacy-latest-snap" (← loadLatestSnapshot store e1.repo)
  let latestSnap ← match latestSnap? with
    | some sn => pure sn
    | none => throw (IO.userError "StoreTest FAILED (legacy-doc): expected persisted snapshot")
  requireTrue "legacy-doc snapshot contains historical unclassified@rule:doc-factual-accuracy SM1 record"
    (latestSnap.state.ledger.sm1.any fun r => r.source == legacySource)
  let snapRt ← expectOk "legacy-doc snapshot codec roundtrip" (decodeSnapshotJson (encodeSnapshotJson latestSnap))
  requireTrue "legacy-doc snapshot codec exact equality" (snapRt == latestSnap)

  let allEntries ← expectOk "legacy-doc allEntries" (← loadAllJournalEntries store e1.repo)
  for entry in allEntries do
    let entryRt ← expectOk s!"legacy-doc journal entry {entry.seqNo} codec roundtrip"
      (decodeJournalEntryJson (encodeJournalEntryJson entry))
    requireTrue s!"legacy-doc journal entry {entry.seqNo} exact equality" (entryRt == entry)

  let rehydSnap ← expectOk "legacy-doc rehydrateRepoState" (← rehydrateRepoState store e1.ownership)
  let rehydFull ← expectOk "legacy-doc replayFull" (replayFull e1.ownership allEntries)
  requireTrue "legacy-doc replaySnapshot == replayFull == live s7"
    (rehydSnap == rehydFull && rehydSnap == s7)
  requireTrue "legacy-doc rehydrated SM1 preserves historical source"
    (rehydSnap.ledger.sm1.any fun r => r.source == legacySource)
  let brStatus ← expectOk "legacy-doc cold RO probeBranchStatus"
    (← probeBranchStatusReadOnly home e1.repo "feat/legacy-doc")
  requireTrue "legacy-doc cold RO branch status matches projection"
    (brStatus == some (projectBranchStatus s7 "feat/legacy-doc"))
  let _ ← expectOk "legacy-doc close store" (← store.close)

def testOrphanReapCodecRoundtrip : IO Unit := do
  let rid ← expectOk "orphan-codec-rid" (RunId.parse "run-orphan-codec-1")
  let hA ← expectOk "orphan-codec-shaA" (CommitSha.parse shaA)
  let arch := "refs/vandv/archive/feat/orphan/gc-0123456789abcdef/" ++ shaA
  let cases : List OrphanReapRequest :=
    [ { runId := rid
        lockState := .unlockedOrMissing
        branchState := .verifiedAbsentLocallyAndRemote
        worktreeState := .presentClean hA arch
        retentionMs := 604800000
        reason := "orphan GC: source branch absent" }
    , { runId := rid
        lockState := .unlockedOrMissing
        branchState := .unverifiable
        worktreeState := .absent (some arch)
        retentionMs := 1000
        reason := "orphan GC: dead past retention with archive" }
    , { runId := rid
        lockState := .unlockedOrMissing
        branchState := .present
        worktreeState := .absent none
        retentionMs := 0
        reason := "orphan GC: dead past retention no worktree" }
    , { runId := rid
        lockState := .held
        branchState := .present
        worktreeState := .presentUnclean hA .dirtyUncommitted
        retentionMs := 1000
        reason := "orphan GC: unclean probe" }
    , { runId := rid
        lockState := .unlockedOrMissing
        branchState := .unverifiable
        worktreeState := .unreadable "lstat failed"
        retentionMs := 1000
        reason := "orphan GC: unreadable probe" } ]
  for req in cases do
    let ev : PersistedEvent := .reapOrphanRun req
    requireTrue "orphan codec kind" (persistedEventKind ev == "reap-orphan-run")
    requireTrue "orphan codec eventRunId?" (eventRunId? ev == some rid)
    let encoded := encodePersistedEventJson ev
    let decoded ← expectOk "orphan codec decode" (decodePersistedEventJson encoded)
    requireTrue "orphan codec roundtrip exact equality" (decoded == ev)

def testPass1MultiDefectAndLegacyCodecReplay (base : String) : IO Unit := do
  let home := base ++ "/pass1-multi-codec-home"
  let repoStr := "owner/vandv-pass1-multi"
  let store ← expectOk "pass1-multi open store" (← openReadWrite home defaultDbFileName { snapshotInterval := 2, maxSnapshotsPerRepo := 4 })
  let pol ← mkPolicy repoStr
  let headB ← expectOk "pass1-multi hb" (CommitSha.parse shaB)
  let docEditor ← expectOk "pass1-multi editor" (ActorId.parse "doc-editor")
  let e1 ← mkEntry repoStr "run-p1-multi" "cs-p1-multi" "feat/pass1-multi" shaB
    [⟨"chg-p1-multi-1", "Verify multi-defect pass-1 journal round-trip and legacy singular replay", ["author-1"]⟩]
  let s0 := init e1.ownership
  let (s1, _) ← stepAndCommit "p1-enter" store s0 3000 (.enterChangeSet e1)
  let k1 ← getPendingKey "p1-k1" s1 e1.runId
  let (s2, _) ← stepAndCommit "p1-pol" store s1 3010 (.effectCompleted k1 (.policyLoaded pol))
  let k2 ← getPendingKey "p1-k2" s2 e1.runId
  let (s3, _) ← stepAndCommit "p1-wt" store s2 3020 (.effectCompleted k2 (.worktreePrepared "wt-p1-1" headB .clean))
  let k3 ← getPendingKey "p1-k3" s3 e1.runId
  let (s4, _) ← stepAndCommit "p1-reb" store s3 3030 (.effectCompleted k3 (.rebaseCompleted headB .clean true true []))
  let revClean ← expectOk "p1-rev-clean" (ReviewStepReport.construct pol headB ["docs/guide.md"] ["docs/guide.md"] [])
  let (s5, _) ← stepAndCommit "p1-rev" store s4 3040 (.reviewStepReported e1.runId revClean)

  let sc1 ← expectOk "p1-sc1" (SpecificScope.parseRepoFile "docs/guide.md" true)
  let sc2 ← expectOk "p1-sc2" (SpecificScope.parsePackageDir "docs" true)
  let src1 ← expectOk "p1-src1" (DefectSource.construct e1.repo none (some sc1))
  let src2 ← expectOk "p1-src2" (DefectSource.construct e1.repo none (some sc2))
  let cid ← expectOk "p1-cid" (ChangeId.parse "chg-p1-multi-1")
  let rc1 ← expectOk "p1-rc1" (RootCause.construct .spec "First factual doc drift")
  let rc2 ← expectOk "p1-rc2" (RootCause.construct .spec "Second factual doc drift")
  let fid1 ← expectOk "p1-fid1" (FindingId.parse "f-p1-m1")
  let fid2 ← expectOk "p1-fid2" (FindingId.parse "f-p1-m2")
  let fidObs ← expectOk "p1-fobs" (FindingId.parse "f-p1-obs")
  let cf1 : ConfirmedDefectFinding :=
    { findingId := fid1, runId := e1.runId, source := src1, attributedChanges := OccurrenceKey.singleton cid,
      rootCauses := NonEmptyList.singleton rc1, contentKey := "p1-multi-1",
      description := "First multi-defect document finding", repairIntroduced := false }
  let cf2 : ConfirmedDefectFinding :=
    { findingId := fid2, runId := e1.runId, source := src2, attributedChanges := OccurrenceKey.singleton cid,
      rootCauses := NonEmptyList.singleton rc2, contentKey := "p1-multi-2",
      description := "Second multi-defect document finding", repairIntroduced := false }
  let obs1 : GateFinding := .nonBlockingObservation fidObs e1.runId "Non-blocking style suggestion"
  let (s6, _) ← stepAndCommit "p1-multi-doc" store s5 3050
    (.pass1AutoEditReported e1.runId .document .documentFactualDefect headB [] none [cf1, cf2] [obs1]) true
  requireTrue "p1-multi ledger observed 2 confirmed defects and 1 observation"
    (s6.ledger.totalConfirmedDefectsObserved == 2 && s6.ledger.totalNonBlockingObservations == 1)
  let br6 ← match findBranchRunByRunId? s6 e1.runId with
    | some br => pure br
    | none => throw (IO.userError "StoreTest FAILED (p1-multi): missing br6")
  requireTrue "p1-multi branch run has 2 open defects" (br6.defects.length == 2)

  let allEntries ← expectOk "p1-multi loadAllJournalEntries" (← loadAllJournalEntries store e1.repo)
  for entry in allEntries do
    let rt ← expectOk s!"p1-multi journal entry {entry.seqNo} roundtrip"
      (decodeJournalEntryJson (encodeJournalEntryJson entry))
    requireTrue s!"p1-multi journal entry {entry.seqNo} equality" (rt == entry)
  let rehydSnap ← expectOk "p1-multi rehydrateRepoState" (← rehydrateRepoState store e1.ownership)
  let rehydFull ← expectOk "p1-multi replayFull" (replayFull e1.ownership allEntries)
  requireTrue "p1-multi rehydrateRepoState == replayFull == live s6"
    (rehydSnap == rehydFull && rehydSnap == s6)

  let legacySomeJson : JsonValue :=
    .obj
      [ ("kind", .str "pass1-auto-edit-reported")
      , ("run_id", .str e1.runId.value)
      , ("step", .str "document")
      , ("edit_kind", .str "document-factual-defect")
      , ("head_sha", .str headB.value)
      , ("modified_paths", .arr [.str "docs/guide.md"])
      , ("editor_actor", .str docEditor.value)
      , ("defect_if_factual", encConfirmedDefectFinding cf1) ]
  let decLegacySome ← expectOk "p1-legacy singular defect_if_factual decodes" (decodePersistedEvent legacySomeJson)
  requireTrue "p1-legacy singular defect_if_factual matches 1-element defects list"
    (decLegacySome == .pass1AutoEditReported e1.runId .document .documentFactualDefect headB ["docs/guide.md"] (some docEditor) [cf1] [])

  let legacyNullJson : JsonValue :=
    .obj
      [ ("kind", .str "pass1-auto-edit-reported")
      , ("run_id", .str e1.runId.value)
      , ("step", .str "lint")
      , ("edit_kind", .str "deterministic-mechanical-format")
      , ("head_sha", .str headB.value)
      , ("modified_paths", .arr [.str "src/app.lean"])
      , ("editor_actor", .str docEditor.value)
      , ("defect_if_factual", .null) ]
  let decLegacyNull ← expectOk "p1-legacy null defect_if_factual decodes" (decodePersistedEvent legacyNullJson)
  requireTrue "p1-legacy null defect_if_factual matches empty defects list"
    (decLegacyNull == .pass1AutoEditReported e1.runId .lint .deterministicMechanicalFormat headB ["src/app.lean"] (some docEditor) [] [])

  let prefixEntries := allEntries.take 5
  let legacyEntry6 : JournalEntry :=
    { seqNo := 6, repo := e1.repo, timestampMs := 3050, event := decLegacySome }
  let rehydLegacy ← expectOk "p1-legacy journal entry replays cleanly"
    (replayFull e1.ownership (prefixEntries ++ [legacyEntry6]))
  requireTrue "p1-legacy replay recorded 1 defect and 0 observations"
    (rehydLegacy.ledger.totalConfirmedDefectsObserved == 1 && rehydLegacy.ledger.totalNonBlockingObservations == 0)

  let bothKeysJson : JsonValue :=
    .obj
      [ ("kind", .str "pass1-auto-edit-reported")
      , ("run_id", .str e1.runId.value)
      , ("step", .str "document")
      , ("edit_kind", .str "document-factual-defect")
      , ("head_sha", .str headB.value)
      , ("modified_paths", .arr [])
      , ("editor_actor", .null)
      , ("defect_if_factual", encConfirmedDefectFinding cf1)
      , ("defects_if_factual", .arr [encConfirmedDefectFinding cf1]) ]
  requireTrue "p1-codec rejects both defect_if_factual and defects_if_factual"
    (match decodePersistedEvent bothKeysJson with | .error (.schemaViolation "persisted_event" _) => true | _ => false)

  let badPluralNullJson : JsonValue :=
    .obj
      [ ("kind", .str "pass1-auto-edit-reported")
      , ("run_id", .str e1.runId.value)
      , ("step", .str "document")
      , ("edit_kind", .str "document-factual-defect")
      , ("head_sha", .str headB.value)
      , ("modified_paths", .arr [])
      , ("editor_actor", .null)
      , ("defects_if_factual", .null) ]
  requireTrue "p1-codec rejects null defects_if_factual"
    (match decodePersistedEvent badPluralNullJson with | .error (.schemaViolation "persisted_event.defects_if_factual" _) => true | _ => false)

  let badNonDefNullJson : JsonValue :=
    .obj
      [ ("kind", .str "pass1-auto-edit-reported")
      , ("run_id", .str e1.runId.value)
      , ("step", .str "document")
      , ("edit_kind", .str "document-factual-defect")
      , ("head_sha", .str headB.value)
      , ("modified_paths", .arr [])
      , ("editor_actor", .null)
      , ("defects_if_factual", .arr [encConfirmedDefectFinding cf1])
      , ("non_defect_findings", .null) ]
  requireTrue "p1-codec rejects null non_defect_findings"
    (match decodePersistedEvent badNonDefNullJson with | .error (.schemaViolation "persisted_event.non_defect_findings" _) => true | _ => false)

  let fidFlake ← expectOk "p1-fflake" (FindingId.parse "f-p1-flake")
  let flake1 : GateFinding := .infrastructureFlake fidFlake e1.runId "lint-service" "transient flake"
  let flakeEv : PersistedEvent :=
    .pass1AutoEditReported e1.runId .lint .deterministicMechanicalFormat headB [] none [] [flake1]
  let flakeRt ← expectOk "p1-flake codec roundtrip" (decodePersistedEventJson (encodePersistedEventJson flakeEv))
  requireTrue "p1-flake codec equality" (flakeRt == flakeEv)

  let _ ← expectOk "p1-multi close store" (← store.close)

public def main (args : List String) : IO UInt32 := do
  let base ← match args with
    | [dir] => pure dir
    | _ =>
      IO.eprintln "Usage: vandv-store-test <temp-dir>"
      return 2
  testColdReadOnlyProbe base
  testPermissionsAndSymlinks base
  testRollbackReplayIdempotencyAndRecovery base
  testReviewReportGlobMetacharFallback
  testAutoFixBudgetsCodecCompat
  testLegacyDocFactualAccuracyReplay base
  testPass1MultiDefectAndLegacyCodecReplay base
  testAuthorResweepCodecRoundtrip
  testOrphanReapCodecRoundtrip
  testMeasuredLatencies base
  IO.println "vandv-store-test (Lean FFI + SQLite WAL): all store integration checks passed"
  return 0
