module

import VandVCore
import VandVShell.Posix
import VandVShell.Store
import VandVShell.Locks
import VandVShell.GC

open VandVCore
open VandVShell.Posix
open VandVShell.Store
open VandVShell.Locks
open VandVShell.GC

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"LocksTest FAILED: {label}")

def expectOk {ε α : Type} [Repr ε] (label : String) (r : Except ε α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"LocksTest FAILED ({label}): unexpected error {reprStr e}")

def expectErr {ε α : Type} (label : String) (r : Except ε α) : IO ε :=
  match r with
  | .error e => pure e
  | .ok _ => throw (IO.userError s!"LocksTest FAILED ({label}): expected error, got ok")

def expectErrEq {ε α : Type} [BEq ε] [Repr ε] (label : String) (want : ε) (r : Except ε α) : IO Unit := do
  let got ← expectErr label r
  if got != want then
    throw (IO.userError s!"LocksTest FAILED ({label}): expected {reprStr want}, got {reprStr got}")

def pathExists (p : String) : IO Bool := do
  match ← lstatPath p with
  | .ok _ => pure true
  | .error .notFound => pure false
  | .error e => throw (IO.userError s!"lstat failed for {p}: {reprStr e}")

def touchMarker (p : String) (content : String := "ok") : IO Unit := do
  IO.FS.writeFile (System.FilePath.mk p) content

def waitForFile (label : String) (p : String) (maxAttempts : Nat := 1000) : IO Unit := do
  for _ in [:maxAttempts] do
    if ← pathExists p then
      return ()
    IO.sleep 10
  throw (IO.userError s!"LocksTest FAILED ({label}): timed out waiting for {p}")

def runExternal (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{cmd} failed (exit {out.exitCode}): {out.stderr}")

def spawnSelf (args : Array String) : IO (IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }) := do
  let exe ← IO.appPath
  IO.Process.spawn
    { cmd := exe.toString
      args
      stdin := .null
      stdout := .piped
      stderr := .piped }

def sendSigkill (pid : UInt32) : IO Unit :=
  runExternal "/bin/kill" #["-9", toString pid]

def shaA : String := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def shaB : String := "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
def shaC : String := "cccccccccccccccccccccccccccccccccccccccc"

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
  let decoded ← expectOk "pol-yaml" (decodeRepoConfigYaml ctx (.content yamlStr))
  pure decoded.policy

def mkEntry (repoStr runId csId branch headSha : String) : IO GateEntryRequest :=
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
        changes := [⟨"chg-" ++ runId, "Verify multi-process kernel flock lease and status probe semantics", ["author-1"]⟩]
        nestedGateContext := false
        closingRefs := [] }

def stepAndCommit
    (label : String)
    (store : StoreHandle)
    (s : KernelState)
    (t : Nat)
    (ev : InputEvent) : IO KernelState := do
  let disp ← expectOk s!"step-{label}" (step s t ev)
  let (s', _) ← expectOk s!"commit-{label}" (← commitStepDisposition store t ev disp (some s))
  pure s'

def getPendingKey (label : String) (s : KernelState) (rid : RunId) : IO IdempotencyKey :=
  match projectPendingRecovery s rid with
  | .probePendingEffect p => pure p.idempotencyKey
  | other => throw (IO.userError s!"LocksTest FAILED ({label}): expected probePendingEffect, got {reprStr other}")

def commitWorkingRun (home repoStr branch runIdStr csIdStr : String) (ts : Nat) : IO Unit := do
  let entry ← mkEntry repoStr runIdStr csIdStr branch shaB
  let store ← expectOk "open rw commitWorking" (← openReadWrite home)
  try
    let s0 ← expectOk "rehydrate working" (← rehydrateRepoState store entry.ownership)
    let tsEff := if ts < s0.lastTimestampMs then s0.lastTimestampMs + 1 else ts
    let _ ← stepAndCommit s!"enter-{runIdStr}" store s0 tsEff (.enterChangeSet entry)
  finally
    let _ ← store.close

def commitParkedRun (home repoStr branch runIdStr csIdStr : String) (ts : Nat) : IO Unit := do
  let entry ← mkEntry repoStr runIdStr csIdStr branch shaB
  let pol ← mkPolicy repoStr
  let headB ← expectOk "headB" (CommitSha.parse shaB)
  let store ← expectOk "open rw commitParked" (← openReadWrite home)
  try
    let s0 ← expectOk "rehydrate parked" (← rehydrateRepoState store entry.ownership)
    let t0 := if ts < s0.lastTimestampMs then s0.lastTimestampMs + 1 else ts
    let s1 ← stepAndCommit s!"enter-{runIdStr}" store s0 t0 (.enterChangeSet entry)
    let k1 ← getPendingKey "park-k1" s1 entry.runId
    let s2 ← stepAndCommit s!"pol-{runIdStr}" store s1 (t0 + 1) (.effectCompleted k1 (.policyLoaded pol))
    let k2 ← getPendingKey "park-k2" s2 entry.runId
    let _ ← stepAndCommit s!"wt-dirty-{runIdStr}" store s2 (t0 + 2)
      (.effectCompleted k2 (.worktreePrepared ("wt-" ++ runIdStr) headB .dirtyUncommitted))
  finally
    let _ ← store.close

def commitResumeParkedRun (home repoStr runIdStr : String) (ts : Nat) : IO Unit := do
  let repo ← expectOk "resume-repo" (RepoId.parse repoStr)
  let rid ← expectOk "resume-rid" (RunId.parse runIdStr)
  let alice ← expectOk "resume-alice" (ActorId.parse "alice")
  let coord ← expectOk "resume-coord" (ActorId.parse "coord-1")
  let ownership : RepoOwnership := { repo, owners := ⟨alice, [coord]⟩, humanOnlyGovernance := false }
  let ownerProof ← expectOk "resume-owner-proof"
    (AuthorityProof.mintOwner ownership alice .humanOwner .explicitInteractive [])
  let store ← expectOk "open rw resumeParked" (← openReadWrite home)
  try
    let s0 ← expectOk "rehydrate resume" (← rehydrateRepoState store ownership)
    let t0 := if ts < s0.lastTimestampMs then s0.lastTimestampMs + 1 else ts
    let _ ← stepAndCommit s!"retry-{runIdStr}" store s0 t0
      (.ownerDecided (some rid) (.retryParkedStep ownerProof))
  finally
    let _ ← store.close

def commitAbortedTerminalRun (home repoStr branch runIdStr csIdStr : String) (ts : Nat) : IO Unit := do
  let entry ← mkEntry repoStr runIdStr csIdStr branch shaB
  let store ← expectOk "open rw commitAborted" (← openReadWrite home)
  try
    let s0 ← expectOk "rehydrate aborted" (← rehydrateRepoState store entry.ownership)
    let t0 := if ts < s0.lastTimestampMs then s0.lastTimestampMs + 1 else ts
    let s1 ← stepAndCommit s!"enter-{runIdStr}" store s0 t0 (.enterChangeSet entry)
    let k1 ← getPendingKey "abort-k1" s1 entry.runId
    let _ ← stepAndCommit s!"fail-pol-{runIdStr}" store s1 (t0 + 1)
      (.effectCompleted k1 (.effectFailed "trusted config missing"))
  finally
    let _ ← store.close

def commitCleanPassTerminalRun (home repoStr branch runIdStr csIdStr : String) (ts : Nat) : IO Unit := do
  let entry ← mkEntry repoStr runIdStr csIdStr branch shaB
  let pol ← mkPolicy repoStr
  let headB ← expectOk "clean-headB" (CommitSha.parse shaB)
  let prRef ← expectOk "clean-prRef" (PullRequestRef.parse "pr#13")
  let plan ← expectOk "clean-plan" <|
    decodePrePushSafetyPlan
      { proposedHeadSha := headB.value
        expectedRemoteHeadSha := some shaA
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := "refs/vandv/archive/clean-pass"
        gitStatus := cleanGitRaw }
  let store ← expectOk "open rw commitCleanPass" (← openReadWrite home)
  try
    let s0 ← expectOk "rehydrate cleanPass" (← rehydrateRepoState store entry.ownership)
    let t0 := if ts < s0.lastTimestampMs then s0.lastTimestampMs + 1 else ts
    let s1 ← stepAndCommit "cp-enter" store s0 t0 (.enterChangeSet entry)
    let k1 ← getPendingKey "cp-k1" s1 entry.runId
    let s2 ← stepAndCommit "cp-pol" store s1 (t0 + 1) (.effectCompleted k1 (.policyLoaded pol))
    let k2 ← getPendingKey "cp-k2" s2 entry.runId
    let s3 ← stepAndCommit "cp-wt" store s2 (t0 + 2) (.effectCompleted k2 (.worktreePrepared ("wt-" ++ runIdStr) headB .clean))
    let k3 ← getPendingKey "cp-k3" s3 entry.runId
    let s4 ← stepAndCommit "cp-reb" store s3 (t0 + 3) (.effectCompleted k3 (.rebaseCompleted headB .clean true true []))
    let revRep ← expectOk "cp-revRep" (ReviewStepReport.construct pol headB ["src/locks.lean"] ["src/locks.lean"] [])
    let s5 ← stepAndCommit "cp-rev" store s4 (t0 + 4) (.reviewStepReported entry.runId revRep)
    let s6 ← stepAndCommit "cp-doc" store s5 (t0 + 5) (.cleanStepCompleted entry.runId .document headB)
    let verRep ← expectOk "cp-verRep"
      (decodeVerifyOutput pol ⟨true, headB.value, "go", none, [⟨"machine-checked", false, "lake build passed", none, false⟩], [], false⟩)
    let s7 ← stepAndCommit "cp-ver" store s6 (t0 + 6) (.verifyStepReported entry.runId verRep)
    let s8 ← stepAndCommit "cp-lint" store s7 (t0 + 7) (.cleanStepCompleted entry.runId .lint headB)
    let kFacts ← getPendingKey "cp-kFacts" s8 entry.runId
    let s9 ← stepAndCommit "cp-facts" store s8 (t0 + 8) (.effectCompleted kFacts (.publishFactsReady plan none))
    let kPush ← getPendingKey "cp-kPush" s9 entry.runId
    let s10 ← stepAndCommit "cp-push" store s9 (t0 + 9) (.effectCompleted kPush (.pushSucceeded headB))
    let kPr ← getPendingKey "cp-kPr" s10 entry.runId
    let s11 ← stepAndCommit "cp-pr" store s10 (t0 + 10) (.effectCompleted kPr (.pullRequestPublished prRef "main" headB true true))
    let kClean ← getPendingKey "cp-kClean" s11 entry.runId
    let _ ← stepAndCommit "cp-clean" store s11 (t0 + 11) (.effectCompleted kClean .worktreeCleaned)
  finally
    let _ ← store.close

def runWorker (args : List String) : IO UInt32 := do
  match args with
  | ["hold-branch-run", home, repoStr, branch, runIdStr, readyFile, releaseFile, doneFile] =>
    let repo ← expectOk "w-repo" (RepoId.parse repoStr)
    let rid ← expectOk "w-rid" (RunId.parse runIdStr)
    let res ← withBranchAndRunLease home repo branch rid .failFastRun fun _ => do
      touchMarker readyFile "held"
      waitForFile "w-hold-release" releaseFile 2000
      return .ok ()
    let _ ← expectOk "w-hold-branch-run" res
    touchMarker doneFile "released"
    return 0
  | ["try-failfast", home, repoStr, branch] =>
    let repo ← expectOk "ff-repo" (RepoId.parse repoStr)
    let res ← withBranchLease home repo branch .failFastRun fun _ => return .ok ()
    match res with
    | .error (.contentionRejected r b) =>
      if r == repo && b == BranchRef.stripHeadsPrefix (trimStr branch) then
        return 42
      else
        IO.eprintln s!"unexpected contention payload: {reprStr r} {b}"
        return 1
    | other =>
      IO.eprintln s!"expected contentionRejected, got {reprStr other}"
      return 1
  | ["respond-wait", home, repoStr, branch, runIdStr, acquiredFile] =>
    let repo ← expectOk "rw-repo" (RepoId.parse repoStr)
    let rid ← expectOk "rw-rid" (RunId.parse runIdStr)
    let res ← withBranchAndRunLease home repo branch rid .blockingRespond fun _ => do
      touchMarker acquiredFile "acquired"
      return .ok ()
    let _ ← expectOk "w-respond-wait" res
    return 0
  | ["parallel-branch", home, repoStr, branch, runIdStr, csIdStr, selfReady, peerReady, timingFile] =>
    let repo ← expectOk "pb-repo" (RepoId.parse repoStr)
    let rid ← expectOk "pb-rid" (RunId.parse runIdStr)
    let res ← withBranchAndRunLease home repo branch rid .failFastRun fun rLease => do
      touchMarker selfReady "ready"
      waitForFile s!"pb-peer-{branch}" peerReady 2000
      withRepoCommitLease rLease fun _ => do
        let t0 ← IO.monoNanosNow
        commitWorkingRun home repoStr branch runIdStr csIdStr 2000
        IO.sleep 120
        let t1 ← IO.monoNanosNow
        touchMarker timingFile s!"{t0},{t1}"
        return .ok ()
    let _ ← expectOk s!"w-parallel-{branch}" res
    return 0
  | ["hold-working-forever", home, repoStr, branch, runIdStr, csIdStr, readyFile] =>
    let repo ← expectOk "hwf-repo" (RepoId.parse repoStr)
    let rid ← expectOk "hwf-rid" (RunId.parse runIdStr)
    let res ← withBranchAndRunLease home repo branch rid .failFastRun fun rLease => do
      let inner ← withRepoCommitLease rLease fun _ => do
        commitWorkingRun home repoStr branch runIdStr csIdStr 3000
        return .ok ()
      match inner with
      | .error e => return .error e
      | .ok () =>
        touchMarker readyFile "working-live"
        for _ in [:6000] do
          IO.sleep 50
        return .ok ()
    let _ ← expectOk "w-hold-working-forever" res
    return 0
  | ["hold-working-until", home, repoStr, branch, runIdStr, csIdStr, readyFile, releaseFile] =>
    let repo ← expectOk "hwu-repo" (RepoId.parse repoStr)
    let rid ← expectOk "hwu-rid" (RunId.parse runIdStr)
    let res ← withBranchAndRunLease home repo branch rid .failFastRun fun rLease => do
      let inner ← withRepoCommitLease rLease fun _ => do
        commitWorkingRun home repoStr branch runIdStr csIdStr 3000
        return .ok ()
      match inner with
      | .error e => return .error e
      | .ok () =>
        touchMarker readyFile "working-live"
        waitForFile "hwu-release" releaseFile 2000
        return .ok ()
    let _ ← expectOk "w-hold-working-until" res
    return 0
  | ["hold-respond-turn", home, repoStr, branch, runIdStr, phase1Ready, advanceFile, phase2Ready, releaseFile] =>
    let repo ← expectOk "hrt-repo" (RepoId.parse repoStr)
    let rid ← expectOk "hrt-rid" (RunId.parse runIdStr)
    let res ← withBranchAndRunLease home repo branch rid .blockingRespond fun rLease => do
      touchMarker phase1Ready "respond-phase1"
      waitForFile "hrt-advance" advanceFile 2000
      let inner ← withRepoCommitLease rLease fun _ => do
        commitResumeParkedRun home repoStr runIdStr 4000
        return .ok ()
      match inner with
      | .error e => return .error e
      | .ok () =>
        touchMarker phase2Ready "respond-phase2"
        waitForFile "hrt-release" releaseFile 2000
        return .ok ()
    let _ ← expectOk "w-hold-respond-turn" res
    return 0
  | ["hold-gc-lock", home, readyFile, releaseFile] =>
    let res ← withGcLease home fun _ => do
      touchMarker readyFile "gc-held"
      waitForFile "gc-release" releaseFile 2000
      return .ok ()
    let held ← expectOk "w-hold-gc" res
    requireTrue "w-hold-gc acquired" held.isSome
    return 0
  | ["hold-run-shared", home, repoStr, runIdStr, readyFile, releaseFile] =>
    let repo ← expectOk "hrs-repo" (RepoId.parse repoStr)
    let rid ← expectOk "hrs-rid" (RunId.parse runIdStr)
    let lockName ← expectOk "hrs-lockname" (runLockFileName repo rid)
    let resolvedHome? ← expectOk "hrs-home" (← inspectReadOnlyHome home)
    let resolvedHome ← match resolvedHome? with
      | some h => pure h
      | none => throw (IO.userError "hrs-home missing")
    match ← probeLockFileReadOnly resolvedHome lockName with
    | .ok (.acquiredSh fd confinedPath) =>
      try
        touchMarker readyFile "sh-held"
        waitForFile "hrs-release" releaseFile 2000
        let _ ← expectOk "hrs-inode-still-intact" (← verifyRegularFileInode fd confinedPath)
      finally
        releaseLockFd fd
      return 0
    | other =>
      IO.eprintln s!"expected acquiredSh on {lockName}, got {reprStr other}"
      return 1
  | _ =>
    IO.eprintln s!"unknown worker args: {reprStr args}"
    return 2

def parseTimingPair (raw : String) : IO (Nat × Nat) :=
  match raw.trimAscii.toString.splitOn "," with
  | [a, b] =>
    match a.toNat?, b.toNat? with
    | some x, some y => pure (x, y)
    | _, _ => throw (IO.userError s!"invalid timing integers: {raw}")
  | _ => throw (IO.userError s!"invalid timing pair: {raw}")

def testFailFastAndBlockingRespond (base : String) : IO Unit := do
  let home := base ++ "/t1-failfast"
  let repoStr := "owner/vandv-locks"
  let branch := "feat/same-branch"
  let readyFile := base ++ "/t1-ready"
  let releaseFile := base ++ "/t1-release"
  let doneFile := base ++ "/t1-done"
  let respAcq := base ++ "/t1-resp-acq"

  let writer ← spawnSelf #["worker", "hold-branch-run", home, repoStr, branch, "run-w1", readyFile, releaseFile, doneFile]
  waitForFile "t1-writer-ready" readyFile

  let t0 ← IO.monoNanosNow
  let contender ← spawnSelf #["worker", "try-failfast", home, repoStr, branch]
  let cExit ← contender.wait
  let t1 ← IO.monoNanosNow
  requireTrue s!"FailFast contender returned exit 42 (got {cExit})" (cExit == 42)
  requireTrue "FailFast returned promptly (< 2s)" (t1 - t0 < 2000000000)

  let responder ← spawnSelf #["worker", "respond-wait", home, repoStr, branch, "run-w1", respAcq]
  IO.sleep 250
  requireTrue "respond still blocked while writer holds branch.lock" (!(← pathExists respAcq))

  touchMarker releaseFile "go"
  let wExit ← writer.wait
  let rExit ← responder.wait
  requireTrue s!"writer exited 0 (got {wExit})" (wExit == 0)
  requireTrue s!"responder exited 0 (got {rExit})" (rExit == 0)
  requireTrue "writer done marker present" (← pathExists doneFile)
  requireTrue "responder acquired after release" (← pathExists respAcq)

  let repo ← expectOk "t1-repo" (RepoId.parse repoStr)
  let rid ← expectOk "t1-rid" (RunId.parse "run-w1")
  let bFile ← expectOk "t1-bfile" (branchLockFileName repo branch)
  let rFile ← expectOk "t1-rfile" (runLockFileName repo rid)
  let bSt ← expectOk "t1-bstat" (← lstatPath (home ++ "/locks/" ++ bFile))
  let rSt ← expectOk "t1-rstat" (← lstatPath (home ++ "/locks/" ++ rFile))
  requireTrue "branch lock preserved with 0600" (bSt.kind == .file && bSt.mode == 0o600)
  requireTrue "run lock preserved with 0600" (rSt.kind == .file && rSt.mode == 0o600)

def testParallelDistinctBranches (base : String) : IO Unit := do
  let home := base ++ "/t2-parallel"
  let repoStr := "owner/vandv-parallel"
  let repo ← expectOk "t2-repo" (RepoId.parse repoStr)
  let storeInit ← expectOk "t2-init-store" (← openReadWrite home)
  let _ ← expectOk "t2-close-init" (← storeInit.close)

  let aReady := base ++ "/t2-a-ready"
  let bReady := base ++ "/t2-b-ready"
  let aTime := base ++ "/t2-a-time"
  let bTime := base ++ "/t2-b-time"

  let childA ← spawnSelf #["worker", "parallel-branch", home, repoStr, "feat/a", "run-par-a", "cs-par-a", aReady, bReady, aTime]
  let childB ← spawnSelf #["worker", "parallel-branch", home, repoStr, "feat/b", "run-par-b", "cs-par-b", bReady, aReady, bTime]

  let exitA ← childA.wait
  let exitB ← childB.wait
  requireTrue s!"parallel feat/a exited 0 (got {exitA})" (exitA == 0)
  requireTrue s!"parallel feat/b exited 0 (got {exitB})" (exitB == 0)

  let (a0, a1) ← parseTimingPair (← IO.FS.readFile (System.FilePath.mk aTime))
  let (b0, b1) ← parseTimingPair (← IO.FS.readFile (System.FilePath.mk bTime))
  requireTrue "leaf repo.lock strictly serialized commit intervals" (a1 <= b0 || b1 <= a0)

  let statuses ← expectOk "t2-probe-repo" (← probeRepoStatusReadOnly home repo)
  requireTrue s!"both distinct branches persisted (got {statuses.length})" (statuses.length == 2)
  let repoLock ← expectOk "t2-repo-lock" (repoLockFileName repo)
  let rSt ← expectOk "t2-repo-lock-stat" (← lstatPath (home ++ "/locks/" ++ repoLock))
  requireTrue "repo lock preserved with 0600" (rSt.kind == .file && rSt.mode == 0o600)

def testImmediateDeadAfterSigkill (base : String) : IO Unit := do
  let home := base ++ "/t3-sigkill"
  let repoStr := "owner/vandv-kill"
  let branch := "feat/kill-test"
  let runIdStr := "run-kill-1"
  let readyFile := base ++ "/t3-ready"
  let repo ← expectOk "t3-repo" (RepoId.parse repoStr)
  let rid ← expectOk "t3-rid" (RunId.parse runIdStr)

  let child ← spawnSelf #["worker", "hold-working-forever", home, repoStr, branch, runIdStr, "cs-kill-1", readyFile]
  waitForFile "t3-live-ready" readyFile

  let liveRun ← expectOk "t3-probe-live-run" (← probeRunLiveness home repo rid)
  requireTrue "live writer run probe is working"
    (liveRun.observed == .working && liveRun.lockState == .heldByWriter && !liveRun.reprobed)
  let liveBr ← expectOk "t3-probe-live-branch" (← probeBranchStatusWithLiveness home repo branch)
  requireTrue "live writer branch probe is working"
    (liveBr.observed == .working && liveBr.lockState == .heldByWriter && !liveBr.reprobed)

  sendSigkill child.pid
  let _ ← child.wait

  let deadRun ← expectOk "t3-probe-dead-run" (← probeRunLiveness home repo rid)
  requireTrue "post-SIGKILL run probe immediately reports dead"
    (deadRun.observed == .dead && deadRun.lockState == .unlocked && !deadRun.reprobed)
  let deadBr ← expectOk "t3-probe-dead-branch" (← probeBranchStatusWithLiveness home repo branch)
  requireTrue "post-SIGKILL branch probe immediately reports dead"
    (deadBr.observed == .dead && deadBr.lockState == .unlocked && !deadBr.reprobed)

  let bFile ← expectOk "t3-bfile" (branchLockFileName repo branch)
  let rFile ← expectOk "t3-rfile" (runLockFileName repo rid)
  requireTrue "branch lock file still exists after SIGKILL" (← pathExists (home ++ "/locks/" ++ bFile))
  requireTrue "run lock file still exists after SIGKILL" (← pathExists (home ++ "/locks/" ++ rFile))

def testZeroFalseDeadStartupAndRespond (base : String) : IO Unit := do
  let home := base ++ "/t4-toctou"
  let repoStr := "owner/vandv-toctou"
  let repo ← expectOk "t4-repo" (RepoId.parse repoStr)
  let storeInit ← expectOk "t4-init-store" (← openReadWrite home)
  let _ ← expectOk "t4-close-init" (← storeInit.close)

  let startRid ← expectOk "t4-start-rid" (RunId.parse "run-startup-1")
  let startReady := base ++ "/t4-start-ready"
  let startRelease := base ++ "/t4-start-release"
  let childRef ← IO.mkRef (none : Option (IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }))
  let hook : IO Unit := do
    let ch ← spawnSelf #["worker", "hold-working-until", home, repoStr, "feat/startup", "run-startup-1", "cs-startup-1", startReady, startRelease]
    childRef.set (some ch)
    waitForFile "t4-hook-start-ready" startReady

  let probeStartup ← expectOk "t4-startup-reprobe"
    (← probeRunLivenessWithHook home repo startRid defaultDbFileName (some hook))
  requireTrue "ENOENT->working single re-probe classifies live writer as working (zero false-dead)"
    (probeStartup.observed == .working && probeStartup.lockState == .heldByWriter && probeStartup.reprobed)

  match ← childRef.get with
  | none => throw (IO.userError "LocksTest FAILED: hook did not spawn startup writer")
  | some ch =>
    sendSigkill ch.pid
    let _ ← ch.wait

  let probeAfterKill ← expectOk "t4-after-kill" (← probeRunLiveness home repo startRid)
  requireTrue "after SIGKILL startup run becomes dead"
    (probeAfterKill.observed == .dead && probeAfterKill.lockState == .unlocked && !probeAfterKill.reprobed)

  commitWorkingRun home repoStr "feat/missing-lock" "run-missing-lock" "cs-missing-lock" 3100
  let missingRid ← expectOk "t4-missing-rid" (RunId.parse "run-missing-lock")
  let probeMissing ← expectOk "t4-missing-lock-reprobe" (← probeRunLiveness home repo missingRid)
  requireTrue "working with permanently missing lockfile re-probes once and reports dead"
    (probeMissing.observed == .dead && probeMissing.lockState == .missing && probeMissing.reprobed)

  let parkBranch := "feat/parked-respond"
  let parkRunStr := "run-parked-1"
  let parkRid ← expectOk "t4-park-rid" (RunId.parse parkRunStr)
  commitParkedRun home repoStr parkBranch parkRunStr "cs-parked-1" 3500
  let pIdleParked ← expectOk "t4-parked-unlocked" (← probeBranchStatusWithLiveness home repo parkBranch)
  requireTrue "unlocked parked run reports parked (not dead)" (pIdleParked.observed == .parked)

  let p1Ready := base ++ "/t4-resp-p1"
  let pAdvance := base ++ "/t4-resp-adv"
  let p2Ready := base ++ "/t4-resp-p2"
  let pRel := base ++ "/t4-resp-rel"
  let respChild ← spawnSelf #["worker", "hold-respond-turn", home, repoStr, parkBranch, parkRunStr, p1Ready, pAdvance, p2Ready, pRel]
  waitForFile "t4-resp-p1" p1Ready
  let pPhase1 ← expectOk "t4-resp-probe-p1" (← probeRunLiveness home repo parkRid)
  requireTrue "live respond phase 1 (parked + held) is not dead"
    (pPhase1.observed == .parked && pPhase1.lockState == .heldByWriter)

  touchMarker pAdvance "go"
  waitForFile "t4-resp-p2" p2Ready
  let pPhase2 ← expectOk "t4-resp-probe-p2" (← probeRunLiveness home repo parkRid)
  requireTrue "live respond phase 2 (working + held) is working (zero false-dead)"
    (pPhase2.observed == .working && pPhase2.lockState == .heldByWriter)
  let pPhase2Br ← expectOk "t4-resp-probe-p2-br" (← probeBranchStatusWithLiveness home repo parkBranch)
  requireTrue "live respond phase 2 branch probe is working"
    (pPhase2Br.observed == .working && pPhase2Br.lockState == .heldByWriter)

  touchMarker pRel "done"
  let respExit ← respChild.wait
  requireTrue s!"respond turn child exited 0 (got {respExit})" (respExit == 0)

  for idx in [:3] do
    let rIdStr := s!"run-race-{idx}"
    let bStr := s!"feat/race-{idx}"
    let csStr := s!"cs-race-{idx}"
    let rid ← expectOk "t4-race-rid" (RunId.parse rIdStr)
    let rReady := base ++ s!"/t4-race-ready-{idx}"
    let rRel := base ++ s!"/t4-race-rel-{idx}"
    let ch ← spawnSelf #["worker", "hold-working-until", home, repoStr, bStr, rIdStr, csStr, rReady, rRel]
    let mut seenWorking := false
    for _ in [:200] do
      let p ← expectOk "t4-race-probe" (← probeRunLiveness home repo rid)
      if p.observed == .dead then
        let childExited ← ch.tryWait
        let errTxt ← match childExited with | some _ => ch.stderr.readToEnd | none => pure "<still-running>"
        throw (IO.userError s!"LocksTest FAILED: zero false-dead during live startup race {idx} (lockState={reprStr p.lockState}, reprobed={p.reprobed}, readyExists={← pathExists rReady}, childExited={reprStr childExited}, stderr={errTxt})")
      if p.observed == .working then
        seenWorking := true
      if ← pathExists rReady then
        let pFinal ← expectOk "t4-race-probe-ready" (← probeRunLiveness home repo rid)
        requireTrue s!"live writer working at ready {idx}" (pFinal.observed == .working)
        seenWorking := true
        break
      IO.sleep 5
    touchMarker rRel "done"
    let rc ← ch.wait
    requireTrue s!"race writer {idx} exited 0 (got {rc})" (rc == 0)
    requireTrue s!"race writer {idx} observed working" seenWorking

def testColdProbeAndColdGc (base : String) : IO Unit := do
  let missingHome := base ++ "/t5-cold-never-exists"
  let repo ← expectOk "t5-repo" (RepoId.parse "owner/vandv-cold")
  let rid ← expectOk "t5-rid" (RunId.parse "run-cold-1")

  let pr ← expectOk "t5-cold-run" (← probeRunLiveness missingHome repo rid)
  requireTrue "cold run probe idle" (pr.observed == .idle && pr.status.isNone && pr.lockState == .missing && !pr.reprobed)
  let pb ← expectOk "t5-cold-branch" (← probeBranchStatusWithLiveness missingHome repo "feat/cold")
  requireTrue "cold branch probe idle" (pb.observed == .idle && pb.status.isNone && pb.lockState == .missing && !pb.reprobed)
  let gc1 ← expectOk "t5-cold-gc" (← runGC missingHome 10000)
  requireTrue "cold runGC empty receipt"
    (gc1.coldMissingHome && !gc1.skippedContended && gc1.scannedKeys == 0 && gc1.reapedLockFiles.isEmpty && gc1.reapedArtifacts.isEmpty)
  expectErrEq "cold missingHome was NEVER created" PosixError.notFound (← lstatPath missingHome)

  let emptyHome := base ++ "/t5-empty-home"
  let _ ← expectOk "t5-mkdir-empty" (← mkdir0700 emptyHome false)
  let pr2 ← expectOk "t5-empty-run" (← probeRunLiveness emptyHome repo rid)
  requireTrue "empty home run probe idle" (pr2.observed == .idle)
  let gc3 ← expectOk "t5-empty-gc" (← runGC emptyHome 10000)
  requireTrue "empty home gc clean" (!gc3.coldMissingHome && !gc3.skippedContended && gc3.scannedKeys == 0)
  expectErrEq "emptyHome has no locks dir created" PosixError.notFound (← lstatPath (emptyHome ++ "/locks"))
  expectErrEq "emptyHome has no db created" PosixError.notFound (← lstatPath (emptyHome ++ "/" ++ defaultDbFileName))

def createRunArtifactsAndLock
    (home : String)
    (repo : RepoId)
    (branch : String)
    (rid : RunId) : IO (String × String × String) := do
  let key ← expectOk "art-key" (runLockKey repo rid)
  let bFile ← expectOk "art-bfile" (branchLockFileName repo branch)
  let rFile ← expectOk "art-rfile" (runLockFileName repo rid)
  let artEntry ← expectOk "art-entry" (runArtifactEntryName repo rid)
  let _ ← expectOk "art-ensure-branch-run"
    (← withBranchAndRunLease home repo branch rid .failFastRun fun _ => return .ok ())
  let artRoot := home ++ "/" ++ artifactsDirName
  let _ ← expectOk "art-mkdir-root" (← mkdir0700 artRoot true)
  let artDir := artRoot ++ "/" ++ artEntry
  let _ ← expectOk "art-mkdir-dir" (← mkdir0700 artDir true)
  let nestedDir := artDir ++ "/logs"
  let _ ← expectOk "art-mkdir-nested" (← mkdir0700 nestedDir true)
  touchMarker (nestedDir ++ "/step.log") "evidence"
  touchMarker (artRoot ++ "/" ++ artEntry ++ ".json") "{\"ok\":true}"
  pure (key, bFile, rFile)

def testGcReapingAndSafety (base : String) : IO Unit := do
  let home := base ++ "/t6-gc"
  let repoStr := "owner/vandv-gc"
  let repo ← expectOk "t6-repo" (RepoId.parse repoStr)

  let ridLive ← expectOk "rid-live" (RunId.parse "run-gc-live")
  let ridParked ← expectOk "rid-parked" (RunId.parse "run-gc-parked")
  let ridCrashed ← expectOk "rid-crashed" (RunId.parse "run-gc-crashed")
  let ridUnknown ← expectOk "rid-unknown" (RunId.parse "run-gc-unknown")
  let ridFresh ← expectOk "rid-fresh" (RunId.parse "run-gc-term-fresh")
  let ridClean ← expectOk "rid-clean" (RunId.parse "run-gc-term-clean")
  let ridAborted ← expectOk "rid-aborted" (RunId.parse "run-gc-term-aborted")
  let ridShHeld ← expectOk "rid-sh-held" (RunId.parse "run-gc-sh-held")

  let (kParked, bParked, rParked) ← createRunArtifactsAndLock home repo "feat/gc-parked" ridParked
  commitParkedRun home repoStr "feat/gc-parked" "run-gc-parked" "cs-gc-parked" 2000

  let (kUnknown, bUnknown, rUnknown) ← createRunArtifactsAndLock home repo "feat/gc-unknown" ridUnknown

  let (kClean, bClean, rClean) ← createRunArtifactsAndLock home repo "feat/gc-clean" ridClean
  commitCleanPassTerminalRun home repoStr "feat/gc-clean" "run-gc-term-clean" "cs-gc-clean" 2200

  let (kAborted, bAborted, rAborted) ← createRunArtifactsAndLock home repo "feat/gc-aborted" ridAborted
  commitAbortedTerminalRun home repoStr "feat/gc-aborted" "run-gc-term-aborted" "cs-gc-aborted" 2300

  let (kShHeld, bShHeld, rShHeld) ← createRunArtifactsAndLock home repo "feat/gc-sh-held" ridShHeld
  commitAbortedTerminalRun home repoStr "feat/gc-sh-held" "run-gc-sh-held" "cs-gc-sh-held" 2350

  let (kFresh, bFresh, rFresh) ← createRunArtifactsAndLock home repo "feat/gc-fresh" ridFresh
  commitAbortedTerminalRun home repoStr "feat/gc-fresh" "run-gc-term-fresh" "cs-gc-fresh" 5000

  let (kCrashed, bCrashed, rCrashed) ← createRunArtifactsAndLock home repo "feat/gc-crashed" ridCrashed
  commitWorkingRun home repoStr "feat/gc-crashed" "run-gc-crashed" "cs-gc-crashed" 5050

  let _ ← expectOk "t6-repo-lock-touch" (← withRepoCommitLeaseStandalone home repo fun _ => return .ok ())
  let repoLock ← expectOk "t6-repo-lock-name" (repoLockFileName repo)

  let liveReady := base ++ "/t6-live-ready"
  let liveRel := base ++ "/t6-live-rel"
  let liveChild ← spawnSelf #["worker", "hold-working-until", home, repoStr, "feat/gc-live", "run-gc-live", "cs-gc-live", liveReady, liveRel]
  waitForFile "t6-live-ready" liveReady
  let kLive ← expectOk "k-live" (runLockKey repo ridLive)
  let bLive ← expectOk "b-live" (branchLockFileName repo "feat/gc-live")
  let rLive ← expectOk "r-live" (runLockFileName repo ridLive)
  let artLiveDir := home ++ "/" ++ artifactsDirName ++ "/run-" ++ kLive
  let _ ← expectOk "art-live-mkdir" (← mkdir0700 artLiveDir true)
  touchMarker (artLiveDir ++ "/live.log") "running"

  let gcHoldReady := base ++ "/t6-gchold-ready"
  let gcHoldRel := base ++ "/t6-gchold-rel"
  let gcHolder ← spawnSelf #["worker", "hold-gc-lock", home, gcHoldReady, gcHoldRel]
  waitForFile "t6-gchold-ready" gcHoldReady
  let contendedRec ← expectOk "t6-gc-contended" (← runGC home 5500 { retentionMs := 1000 })
  requireTrue "GC skipped cleanly when gc.lock is contended"
    (contendedRec.skippedContended && contendedRec.reapedLockFiles.isEmpty && contendedRec.reapedArtifacts.isEmpty)
  requireTrue "expired terminal lock untouched while gc.lock contended" (← pathExists (home ++ "/locks/" ++ rClean))
  touchMarker gcHoldRel "go"
  let gcHoldExit ← gcHolder.wait
  requireTrue s!"gc holder exited 0 (got {gcHoldExit})" (gcHoldExit == 0)

  let shReady := base ++ "/t6-sh-ready"
  let shRel := base ++ "/t6-sh-rel"
  let shChild ← spawnSelf #["worker", "hold-run-shared", home, repoStr, "run-gc-sh-held", shReady, shRel]
  waitForFile "t6-sh-ready" shReady

  let rec ← expectOk "t6-gc-run" (← runGC home 5500 { retentionMs := 1000 })
  requireTrue "GC ran uncontended" (!rec.skippedContended && !rec.coldMissingHome && rec.scannedKeys == 8)
  requireTrue "live held skipped" (rec.skippedLiveHeld.contains kLive)
  requireTrue "shared-lock reader held skipped on LOCK_EX upgrade" (rec.skippedLiveHeld.contains kShHeld)
  requireTrue "parked skipped as non-terminal" (rec.skippedNonTerminal.contains kParked)
  requireTrue "crashed skipped as non-terminal" (rec.skippedNonTerminal.contains kCrashed)
  requireTrue "dirty parked reported in skippedDirtyOrMoved" (rec.skippedDirtyOrMoved.contains "run-gc-parked")
  requireTrue "young crashed outside repo reported in skippedUnverifiable" (rec.skippedUnverifiable.contains "run-gc-crashed")
  requireTrue "zero orphan runs reaped in baseline terminal GC test" rec.reapedOrphanRuns.isEmpty
  requireTrue "unknown skipped as unknown" (rec.skippedUnknown.contains kUnknown)
  requireTrue "fresh terminal skipped within retention" (rec.skippedWithinRetention.contains kFresh)
  requireTrue "expired cleanPass lock reaped" (rec.reapedLockFiles.contains rClean)
  requireTrue "expired aborted lock reaped" (rec.reapedLockFiles.contains rAborted)
  requireTrue "shared-lock held terminal lock NOT reaped" (!rec.reapedLockFiles.contains rShHeld)
  requireTrue "expired cleanPass artifacts reaped"
    (rec.reapedArtifacts.contains ("run-" ++ kClean) && rec.reapedArtifacts.contains ("run-" ++ kClean ++ ".json"))
  requireTrue "expired aborted artifacts reaped"
    (rec.reapedArtifacts.contains ("run-" ++ kAborted) && rec.reapedArtifacts.contains ("run-" ++ kAborted ++ ".json"))

  requireTrue "expired cleanPass lock removed from disk" (!(← pathExists (home ++ "/locks/" ++ rClean)))
  requireTrue "expired aborted lock removed from disk" (!(← pathExists (home ++ "/locks/" ++ rAborted)))
  requireTrue "expired cleanPass artifact dir removed" (!(← pathExists (home ++ "/" ++ artifactsDirName ++ "/run-" ++ kClean)))
  requireTrue "expired aborted artifact dir removed" (!(← pathExists (home ++ "/" ++ artifactsDirName ++ "/run-" ++ kAborted)))

  requireTrue "shared-lock held run lock preserved on disk" (← pathExists (home ++ "/locks/" ++ rShHeld))
  requireTrue "shared-lock held artifact preserved on disk" (← pathExists (home ++ "/" ++ artifactsDirName ++ "/run-" ++ kShHeld))
  touchMarker shRel "done"
  let shExit ← shChild.wait
  requireTrue s!"shared-lock reader exited 0 with intact inode (got {shExit})" (shExit == 0)

  let recAfterSh ← expectOk "t6-gc-after-sh" (← runGC home 5500 { retentionMs := 1000 })
  requireTrue "expired run lock reaped once LOCK_SH released" (recAfterSh.reapedLockFiles.contains rShHeld)
  requireTrue "expired run artifacts reaped once LOCK_SH released"
    (recAfterSh.reapedArtifacts.contains ("run-" ++ kShHeld) && recAfterSh.reapedArtifacts.contains ("run-" ++ kShHeld ++ ".json"))
  requireTrue "expired sh-held lock removed from disk after release" (!(← pathExists (home ++ "/locks/" ++ rShHeld)))
  requireTrue "expired sh-held artifact removed from disk after release" (!(← pathExists (home ++ "/" ++ artifactsDirName ++ "/run-" ++ kShHeld)))

  requireTrue "live run lock preserved" (← pathExists (home ++ "/locks/" ++ rLive))
  requireTrue "live artifact preserved" (← pathExists artLiveDir)
  requireTrue "parked run lock preserved" (← pathExists (home ++ "/locks/" ++ rParked))
  requireTrue "parked artifact preserved" (← pathExists (home ++ "/" ++ artifactsDirName ++ "/run-" ++ kParked))
  requireTrue "crashed run lock preserved" (← pathExists (home ++ "/locks/" ++ rCrashed))
  requireTrue "crashed artifact preserved" (← pathExists (home ++ "/" ++ artifactsDirName ++ "/run-" ++ kCrashed))
  requireTrue "unknown run lock preserved" (← pathExists (home ++ "/locks/" ++ rUnknown))
  requireTrue "unknown artifact preserved" (← pathExists (home ++ "/" ++ artifactsDirName ++ "/run-" ++ kUnknown))
  requireTrue "fresh terminal run lock preserved" (← pathExists (home ++ "/locks/" ++ rFresh))
  requireTrue "fresh terminal artifact preserved" (← pathExists (home ++ "/" ++ artifactsDirName ++ "/run-" ++ kFresh))

  for bf in [bLive, bParked, bCrashed, bUnknown, bFresh, bClean, bAborted, bShHeld] do
    requireTrue s!"branch lock NEVER unlinked: {bf}" (← pathExists (home ++ "/locks/" ++ bf))
  requireTrue "repo lock NEVER unlinked" (← pathExists (home ++ "/locks/" ++ repoLock))
  requireTrue "gc.lock NEVER unlinked" (← pathExists (home ++ "/locks/" ++ gcLockFileName))

  touchMarker liveRel "done"
  let liveExit ← liveChild.wait
  requireTrue s!"live child exited 0 (got {liveExit})" (liveExit == 0)

def testSecurityKeysSymlinksAndTraversal (base : String) : IO Unit := do
  requireTrue "SHA-256 empty NIST vector"
    (sha256Hex "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  requireTrue "SHA-256 abc NIST vector"
    (sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")

  let repo1 ← expectOk "sec-repo1" (RepoId.parse "owner/repo-a")
  let repo2 ← expectOk "sec-repo2" (RepoId.parse "owner/repo-b")
  let rid1 ← expectOk "sec-rid1" (RunId.parse "run-1")
  let kSlash ← expectOk "k-slash" (branchLockKey repo1 "feat/a")
  let kDash ← expectOk "k-dash" (branchLockKey repo1 "feat-a")
  let kRefs ← expectOk "k-refs" (branchLockKey repo1 "refs/heads/feat/a")
  requireTrue "feat/a != feat-a (collision-safe)" (kSlash != kDash)
  requireTrue "refs/heads/feat/a == feat/a" (kRefs == kSlash)
  requireTrue "key is 64 lowercase hex" (isHexLower64 kSlash)
  let rk1 ← expectOk "rk1" (runLockKey repo1 rid1)
  let rk2 ← expectOk "rk2" (runLockKey repo2 rid1)
  requireTrue "distinct repos with same runId have distinct run lock keys" (rk1 != rk2)

  let home := base ++ "/t7-sec"
  let outside := base ++ "/t7-outside"
  let _ ← expectOk "t7-mkdir-outside" (← mkdir0700 outside false)
  touchMarker (outside ++ "/target.txt") "secret"

  for badBranch in ["../../escape", "feat/../escape", "feat/./x", "/leading", "trailing/", "a//b", "a\\b", "", "   ", "bad" ++ String.singleton (Char.ofNat 0) ++ "x"] do
    let e1 ← expectErr s!"traversal branchLockFileName {badBranch}" (branchLockFileName repo1 badBranch)
    match e1 with
    | .invalidKey _ _ => pure ()
    | other => throw (IO.userError s!"expected invalidKey for '{badBranch}', got {reprStr other}")
    let e2 ← expectErr s!"traversal withBranchLease {badBranch}"
      (← withBranchLease home repo1 badBranch .failFastRun fun _ => return .ok ())
    match e2 with
    | .invalidKey _ _ => pure ()
    | other => throw (IO.userError s!"expected invalidKey on lease for '{badBranch}', got {reprStr other}")
    let e3 ← expectErr s!"traversal probeBranch {badBranch}"
      (← probeBranchStatusWithLiveness home repo1 badBranch)
    match e3 with
    | .invalidKey _ _ => pure ()
    | other => throw (IO.userError s!"expected invalidKey on probe for '{badBranch}', got {reprStr other}")

  let _ ← expectOk "t7-init-root" (← ensureLockRoot home)
  let bFile ← expectOk "t7-bfile" (branchLockFileName repo1 "feat/sym-branch")
  let rFile ← expectOk "t7-rfile" (runLockFileName repo1 rid1)
  let repoFile ← expectOk "t7-repofile" (repoLockFileName repo1)
  runExternal "ln" #["-s", outside ++ "/target.txt", home ++ "/locks/" ++ bFile]
  runExternal "ln" #["-s", outside ++ "/target.txt", home ++ "/locks/" ++ rFile]
  runExternal "ln" #["-s", outside ++ "/target.txt", home ++ "/locks/" ++ repoFile]
  runExternal "ln" #["-s", outside ++ "/target.txt", home ++ "/locks/" ++ gcLockFileName]

  expectErrEq "symlink branch.lock refused on acquire" (LockError.posix .symlinkRefused)
    (← withBranchLease home repo1 "feat/sym-branch" .failFastRun fun _ => return .ok ())
  expectErrEq "symlink branch.lock refused on probe" (LockError.posix .symlinkRefused)
    (← probeBranchStatusWithLiveness home repo1 "feat/sym-branch")
  expectErrEq "symlink run.lock refused on acquire" (LockError.posix .symlinkRefused)
    (← withBranchAndRunLease home repo1 "feat/clean-branch" rid1 .failFastRun fun _ => return .ok ())
  expectErrEq "symlink run.lock refused on probe" (LockError.posix .symlinkRefused)
    (← probeRunLiveness home repo1 rid1)
  expectErrEq "symlink repo.lock refused on acquire" (LockError.posix .symlinkRefused)
    (← withRepoCommitLeaseStandalone home repo1 fun _ => return .ok ())
  expectErrEq "symlink gc.lock refused on gc" (GCError.lock (.posix .symlinkRefused))
    (← runGC home 5000)

  let symHome := base ++ "/t7-sym-home"
  runExternal "ln" #["-s", home, symHome]
  expectErrEq "symlink vandvHome refused on acquire" (LockError.posix .symlinkRefused)
    (← withBranchLease symHome repo1 "feat/a" .failFastRun fun _ => return .ok ())
  expectErrEq "symlink vandvHome refused on probe" (LockError.posix .symlinkRefused)
    (← probeRunLiveness symHome repo1 rid1)
  expectErrEq "symlink vandvHome refused on gc" (GCError.lock (.posix .symlinkRefused))
    (← runGC symHome 5000)

  let fifoHome := base ++ "/t7-fifo"
  let _ ← expectOk "t7-fifo-root" (← ensureLockRoot fifoHome)
  let fifoBrFile ← expectOk "t7-fifo-bfile" (branchLockFileName repo1 "feat/fifo")
  let fifoRunFile ← expectOk "t7-fifo-rfile" (runLockFileName repo1 rid1)
  runExternal "mkfifo" #[fifoHome ++ "/locks/" ++ fifoBrFile]
  runExternal "mkfifo" #[fifoHome ++ "/locks/" ++ fifoRunFile]
  expectErrEq "FIFO branch.lock refused" (LockError.posix .modeMismatch)
    (← withBranchLease fifoHome repo1 "feat/fifo" .failFastRun fun _ => return .ok ())
  expectErrEq "FIFO run.lock refused on probe" (LockError.posix .modeMismatch)
    (← probeRunLiveness fifoHome repo1 rid1)

  let dirHome := base ++ "/t7-dirlock"
  let _ ← expectOk "t7-dir-root" (← ensureLockRoot dirHome)
  let dirRunFile ← expectOk "t7-dir-rfile" (runLockFileName repo1 rid1)
  let _ ← expectOk "t7-mkdir-fakelock" (← mkdir0700 (dirHome ++ "/locks/" ++ dirRunFile) false)
  expectErrEq "directory masquerading as run.lock refused on probe" (LockError.posix .modeMismatch)
    (← probeRunLiveness dirHome repo1 rid1)

  let gcSymRunHome := base ++ "/t7-gc-sym-run"
  let _ ← expectOk "t7-gc-sym-run-root" (← ensureLockRoot gcSymRunHome)
  runExternal "ln" #["-s", outside ++ "/target.txt", gcSymRunHome ++ "/locks/" ++ rFile]
  expectErrEq "GC refuses symlinked run-*.lock" (GCError.posix .symlinkRefused)
    (← runGC gcSymRunHome 5000)

  let gcSymArtHome := base ++ "/t7-gc-sym-art"
  let _ ← expectOk "t7-gc-sym-art-root" (← ensureLockRoot gcSymArtHome)
  runExternal "ln" #["-s", outside, gcSymArtHome ++ "/" ++ artifactsDirName]
  expectErrEq "GC refuses symlinked artifacts dir" (GCError.posix .symlinkRefused)
    (← runGC gcSymArtHome 5000)

def runGitOut (dir : String) (args : Array String) : IO String := do
  let out ← IO.Process.output
    { cmd := "git"
      args := #["-C", dir] ++ args
      env := #[ ("GIT_CONFIG_NOSYSTEM", some "1")
              , ("GIT_CONFIG_GLOBAL", some "/dev/null")
              , ("GIT_TERMINAL_PROMPT", some "0")
              , ("GIT_DIR", none)
              , ("GIT_WORK_TREE", none) ] }
  if out.exitCode != 0 then
    throw (IO.userError s!"git {args} in {dir} failed: {out.stderr}")
  pure (trimStr out.stdout)

def mkGitTestPairForOrphanGc (root : String) : IO (String × String) := do
  let remoteDir := root ++ "/origin.git"
  let srcDir := root ++ "/src"
  IO.FS.createDirAll (System.FilePath.mk remoteDir)
  IO.FS.createDirAll (System.FilePath.mk srcDir)
  let r1 ← IO.Process.output { cmd := "git", args := #["init", "-q", "--bare", "-b", "main", remoteDir] }
  requireTrue "orphan-gc bare init" (r1.exitCode == 0)
  let r2 ← IO.Process.output { cmd := "git", args := #["init", "-q", "-b", "main", srcDir] }
  requireTrue "orphan-gc src init" (r2.exitCode == 0)
  let _ ← runGitOut srcDir #["config", "user.name", "Orphan Test"]
  let _ ← runGitOut srcDir #["config", "user.email", "orphan@example.invalid"]
  let _ ← runGitOut srcDir #["config", "commit.gpgsign", "false"]
  let _ ← runGitOut srcDir #["remote", "add", "origin", remoteDir]
  touchMarker (srcDir ++ "/README.md") "base\n"
  let _ ← runGitOut srcDir #["add", "-A"]
  let _ ← runGitOut srcDir #["commit", "-q", "-m", "chore: init"]
  let _ ← runGitOut srcDir #["push", "-q", "-u", "origin", "main"]
  pure (remoteDir, srcDir)

def createBranchCommit (srcDir branchName fileName content : String) : IO CommitSha := do
  let _ ← runGitOut srcDir #["checkout", "-q", "main"]
  let _ ← runGitOut srcDir #["checkout", "-q", "-b", branchName]
  touchMarker (srcDir ++ "/" ++ fileName) content
  let _ ← runGitOut srcDir #["add", "-A"]
  let _ ← runGitOut srcDir #["commit", "-q", "-m", s!"feat: {branchName}"]
  let _ ← runGitOut srcDir #["push", "-q", "origin", branchName]
  let shaStr ← runGitOut srcDir #["rev-parse", "HEAD"]
  let _ ← runGitOut srcDir #["checkout", "-q", "main"]
  expectOk s!"sha-{branchName}" (CommitSha.parse shaStr)

def setupBareAndWorktree
    (home : String)
    (repo : RepoId)
    (srcDir : String)
    (runId : RunId)
    (headSha : CommitSha) : IO (String × String × String) := do
  let repoKey ← expectOk "orphan-repo-key" (repoLockKey repo)
  let runKey ← expectOk "orphan-run-key" (runLockKey repo runId)
  let reposDir := home ++ "/repos"
  let bareDir := reposDir ++ "/" ++ repoKey ++ ".git"
  let wtParent := home ++ "/worktrees/" ++ repoKey
  let wtId := "wt-" ++ runKey
  let _ ← expectOk "orphan-mkdir-home" (← mkdir0700 home true)
  let _ ← expectOk "orphan-mkdir-repos" (← mkdir0700 reposDir true)
  let _ ← expectOk "orphan-mkdir-wts" (← mkdir0700 (home ++ "/worktrees") true)
  let _ ← expectOk "orphan-mkdir-wtparent" (← mkdir0700 wtParent true)
  if !(← pathExists bareDir) then
    let _ ← expectOk "orphan-init-bare" (← VandVShell.Git.initBareGateRepo {} bareDir)
  let _ ← runGitOut bareDir #["fetch", "--no-tags", "--no-write-fetch-head", srcDir, headSha.value]
  let confinedWt ← expectOk s!"orphan-add-wt-{runId.value}"
    (← VandVShell.Git.addDetachedWorktree {} bareDir wtParent wtId headSha)
  pure (bareDir, wtId, confinedWt)

def commitCleanPipelineRun
    (home repoStr branch runIdStr csIdStr : String)
    (headSha : CommitSha)
    (wtId : String)
    (ts : Nat)
    (parked : Bool)
    (humanOnly : Bool := false)
    (seedSM1Defect : Bool := false) : IO RepoOwnership := do
  let entry ← expectOk s!"orphan-entry-{runIdStr}" <|
    decodeGateEntryRequest
      { repoId := repoStr
        changeSetId := csIdStr
        runId := runIdStr
        branch
        defaultBranch := "main"
        submittedHeadSha := headSha.value
        repoOwners := if humanOnly then ["alice"] else ["alice", "coord-1"]
        humanOnlyGovernance := humanOnly
        changes := [⟨"chg-" ++ runIdStr, "Verify non-destructive archive-before-reap orphan GC", ["author-1"]⟩]
        nestedGateContext := false
        closingRefs := [] }
  let pol ← mkPolicy repoStr
  let store ← expectOk s!"orphan-store-{runIdStr}" (← openReadWrite home)
  try
    let s0 ← expectOk s!"orphan-rehyd-{runIdStr}" (← rehydrateRepoState store entry.ownership)
    let t0 := if ts < s0.lastTimestampMs then s0.lastTimestampMs + 1 else ts
    let s1 ← stepAndCommit s!"enter-{runIdStr}" store s0 t0 (.enterChangeSet entry)
    let k1 ← getPendingKey s!"k1-{runIdStr}" s1 entry.runId
    let s2 ← stepAndCommit s!"pol-{runIdStr}" store s1 (t0 + 1) (.effectCompleted k1 (.policyLoaded pol))
    let k2 ← getPendingKey s!"k2-{runIdStr}" s2 entry.runId
    let s3 ← stepAndCommit s!"wt-{runIdStr}" store s2 (t0 + 2) (.effectCompleted k2 (.worktreePrepared wtId headSha .clean))
    if !parked then
      return entry.ownership
    let k3 ← getPendingKey s!"k3-{runIdStr}" s3 entry.runId
    let s4 ← stepAndCommit s!"reb-{runIdStr}" store s3 (t0 + 3) (.effectCompleted k3 (.rebaseCompleted headSha .clean true true []))
    if seedSM1Defect then
      let fid ← expectOk "orphan-fid" (FindingId.parse ("f-" ++ runIdStr))
      let cid ← expectOk "orphan-cid" (ChangeId.parse ("chg-" ++ runIdStr))
      let rc ← expectOk "orphan-rc" (RootCause.construct .spec "Verify SM1 ledger immutability on orphan GC")
      let scope ← expectOk "orphan-scope" (SpecificScope.parseRepoFile "README.md" true)
      let src ← expectOk "orphan-src" (DefectSource.construct pol.repo (some .unvalidatedBoundaryInput) (some scope))
      let finding : ConfirmedDefectFinding :=
        { findingId := fid
          runId := entry.runId
          source := src
          attributedChanges := OccurrenceKey.singleton cid
          rootCauses := NonEmptyList.singleton rc
          contentKey := "orphan-sm1-test-" ++ runIdStr
          description := "Seed SM1 defect to verify orphan GC leaves ledger unchanged"
          repairIntroduced := false }
      let rep ← expectOk "orphan-rev-rep"
        (ReviewStepReport.construct pol headSha ["README.md"] ["README.md"] [.confirmedDefect finding])
      let s5 ← stepAndCommit s!"rev-def-{runIdStr}" store s4 (t0 + 4) (.reviewStepReported entry.runId rep)
      let checker ← expectOk "orphan-chk" (ActorId.parse "checker-1")
      let author1 ← expectOk "orphan-auth" (ActorId.parse "author-1")
      let chkProof ← expectOk "orphan-chk-proof"
        (AuthorityProof.mintIndependentChecker entry.repo checker .independentChecker .unattendedAutomation [author1])
      let rat ← expectOk "orphan-rat" (NonVacuousRationale.parse "Park awaiting owner risk decision on branch")
      let defId ← match findBranchRunByRunId? s5 entry.runId with
        | some br =>
          match br.defects.head? with
          | some d => pure d.defectId
          | none => throw (IO.userError "missing defect")
        | none => throw (IO.userError "missing br")
      let prop : ClosureProposal :=
        { defectId := defId
          instanceAction := .fixedBeforeLanding
          systemicAction := .requestOwnerAcceptedRisk rat
          certifier := .independentChecker chkProof
          fixerActor := none }
      let _ ← stepAndCommit s!"park-prop-{runIdStr}" store s5 (t0 + 5)
        (.submitClosureProposals entry.runId (NonEmptyList.singleton prop))
      return entry.ownership
    else
      let revClean ← expectOk "orphan-rev-clean" (ReviewStepReport.construct pol headSha ["README.md"] ["README.md"] [])
      let s5 ← stepAndCommit s!"rev-{runIdStr}" store s4 (t0 + 4) (.reviewStepReported entry.runId revClean)
      let s6 ← stepAndCommit s!"doc-{runIdStr}" store s5 (t0 + 5) (.cleanStepCompleted entry.runId .document headSha)
      let vRep : VerifyStepReport :=
        { headSha := headSha
          verdict := .noSurface []
          findings := [] }
      let _ ← stepAndCommit s!"ver-park-{runIdStr}" store s6 (t0 + 6) (.verifyStepReported entry.runId vRep)
      return entry.ownership
  finally
    let _ ← store.close

def testGcOrphanArchiveAndReap (base : String) : IO Unit := do
  let root := base ++ "/t8-orphan-gc"
  let (_, srcDir) ← mkGitTestPairForOrphanGc root
  let home := root ++ "/home"
  let repoStr := "owner/vandv-orphan-gc"
  let repo ← expectOk "t8-repo" (RepoId.parse repoStr)
  let gcCtx : GCRepoContext :=
    { repoId := repo
      repoDir := srcDir
      remoteName := "origin"
      remoteConfigured := true
      transports := [.file] }

  let coldHome := root ++ "/cold-missing-home"
  let coldRec ← expectOk "t8-cold-with-ctx" (← runGC coldHome 10000 { retentionMs := 0, repoContext := some gcCtx })
  requireTrue "cold GC with repoContext creates 0 files" (coldRec.coldMissingHome && !(← pathExists coldHome))

  let hParkedDel ← createBranchCommit srcDir "feat/orphan-parked-del" "f1.txt" "parked-del\n"
  let hDeadDel ← createBranchCommit srcDir "feat/orphan-dead-del" "f2.txt" "dead-del\n"
  let hDeadYoung ← createBranchCommit srcDir "feat/orphan-dead-young" "f3.txt" "dead-young\n"
  let hDeadAged ← createBranchCommit srcDir "feat/orphan-dead-aged" "f4.txt" "dead-aged\n"
  let hParkedActive ← createBranchCommit srcDir "feat/orphan-parked-active" "f5.txt" "parked-active\n"
  let hDirty ← createBranchCommit srcDir "feat/orphan-dirty" "f6.txt" "dirty\n"
  let hMoved ← createBranchCommit srcDir "feat/orphan-moved" "f7.txt" "moved\n"
  let hLive ← createBranchCommit srcDir "feat/orphan-live" "f8.txt" "live\n"

  let ridParkedDel ← expectOk "rid-pdel" (RunId.parse "run-orphan-parked-del")
  let ridDeadDel ← expectOk "rid-ddel" (RunId.parse "run-orphan-dead-del")
  let ridDeadYoung ← expectOk "rid-dyoung" (RunId.parse "run-orphan-dead-young")
  let ridDeadAged ← expectOk "rid-daged" (RunId.parse "run-orphan-dead-aged")
  let ridParkedActive ← expectOk "rid-pact" (RunId.parse "run-orphan-parked-active")
  let ridDirty ← expectOk "rid-dirty" (RunId.parse "run-orphan-dirty")
  let ridMoved ← expectOk "rid-moved" (RunId.parse "run-orphan-moved")
  let ridLive ← expectOk "rid-live" (RunId.parse "run-orphan-live")

  let (bareDir, wtIdPDel, wtDirPDel) ← setupBareAndWorktree home repo srcDir ridParkedDel hParkedDel
  let (_, wtIdDDel, wtDirDDel) ← setupBareAndWorktree home repo srcDir ridDeadDel hDeadDel
  let (_, wtIdDYoung, wtDirDYoung) ← setupBareAndWorktree home repo srcDir ridDeadYoung hDeadYoung
  let (_, wtIdDAged, wtDirDAged) ← setupBareAndWorktree home repo srcDir ridDeadAged hDeadAged
  let (_, wtIdPAct, wtDirPAct) ← setupBareAndWorktree home repo srcDir ridParkedActive hParkedActive
  let (_, wtIdDirty, wtDirDirty) ← setupBareAndWorktree home repo srcDir ridDirty hDirty
  let (_, wtIdMoved, wtDirMoved) ← setupBareAndWorktree home repo srcDir ridMoved hMoved
  let (_, wtIdLive, wtDirLive) ← setupBareAndWorktree home repo srcDir ridLive hLive

  let own ← commitCleanPipelineRun home repoStr "feat/orphan-parked-del" "run-orphan-parked-del" "cs-pdel" hParkedDel wtIdPDel 1000 true false true
  let _ ← commitCleanPipelineRun home repoStr "feat/orphan-dead-aged" "run-orphan-dead-aged" "cs-daged" hDeadAged wtIdDAged 2000 false
  let _ ← commitCleanPipelineRun home repoStr "feat/orphan-parked-active" "run-orphan-parked-active" "cs-pact" hParkedActive wtIdPAct 3000 true
  let _ ← commitCleanPipelineRun home repoStr "feat/orphan-dirty" "run-orphan-dirty" "cs-dirty" hDirty wtIdDirty 4000 true
  let _ ← commitCleanPipelineRun home repoStr "feat/orphan-moved" "run-orphan-moved" "cs-moved" hMoved wtIdMoved 5000 true
  let _ ← commitCleanPipelineRun home repoStr "feat/orphan-live" "run-orphan-live" "cs-live" hLive wtIdLive 6000 false
  let _ ← commitCleanPipelineRun home repoStr "feat/orphan-dead-del" "run-orphan-dead-del" "cs-ddel" hDeadDel wtIdDDel 9800 false
  let _ ← commitCleanPipelineRun home repoStr "feat/orphan-dead-young" "run-orphan-dead-young" "cs-dyoung" hDeadYoung wtIdDYoung 9900 false

  touchMarker (wtDirDirty ++ "/untracked-work.txt") "do not lose me\n"
  touchMarker (wtDirMoved ++ "/gate-repair.txt") "gate repair commit\n"
  let _ ← runGitOut wtDirMoved #["add", "-A"]
  let _ ← runGitOut wtDirMoved #["-c", "user.name=Fixer", "-c", "user.email=fixer@example.invalid", "-c", "commit.gpgsign=false", "commit", "-q", "-m", "fix: gate repair"]

  for br in ["feat/orphan-parked-del", "feat/orphan-dead-del", "feat/orphan-dirty", "feat/orphan-moved", "feat/orphan-live"] do
    let _ ← runGitOut srcDir #["branch", "-D", br]
    let _ ← runGitOut srcDir #["push", "-q", "origin", "--delete", br]

  let ledgerBefore ← expectOk "t8-ledger-before" (← withReadOnlyStore home defaultDbFileName fun ro => do
    let st ← match ← rehydrateRepoStateReadOnly ro own with
      | .ok s => pure s
      | .error e => return .error e
    return .ok st.ledger)

  let recOffline ← expectOk "t8-gc-offline" (← runGC home 10000
    { retentionMs := 5000
      repoContext := some { gcCtx with remoteName := "missing-remote", remoteConfigured := false } })
  requireTrue "unconfigured remote skips parked deleted-branch run fail-closed"
    (recOffline.skippedUnverifiable.contains "run-orphan-parked-del")
  requireTrue "unconfigured remote skips young dead deleted-branch run fail-closed"
    (recOffline.skippedUnverifiable.contains "run-orphan-dead-del")
  requireTrue "aged dead run reaped even with unconfigured remote (3b)"
    (recOffline.reapedOrphanRuns.any fun r => r.runId == "run-orphan-dead-aged" && r.trigger == "dead-past-retention" && r.worktreeRemoved)
  requireTrue "aged dead worktree removed after archiving" (!(← pathExists wtDirDAged))
  match recOffline.reapedOrphanRuns.find? (fun r => r.runId == "run-orphan-dead-aged") with
  | some r =>
    match r.archiveRef with
    | some ref =>
      requireTrue "aged dead archive ref has refs/vandv/archive/ prefix" (ref.startsWith "refs/vandv/archive/")
      let refTarget ← expectOk "t8-aged-arch" (← VandVShell.Git.directRefTarget {} bareDir ref)
      requireTrue "aged dead archive ref points to exact submittedHead" (refTarget == some hDeadAged)
    | none => throw (IO.userError "aged dead reaped run missing archiveRef")
  | none => throw (IO.userError "aged dead reaped run missing")

  let liveKey ← expectOk "t8-live-key" (runLockKey repo ridLive)
  let recMain ← expectOk "t8-gc-with-live-lock" (← withBranchAndRunLease home repo "feat/orphan-live" ridLive .failFastRun fun _ => do
    match ← runGC home 10000 { retentionMs := 5000, repoContext := some gcCtx } with
    | .ok r => return .ok r
    | .error e => return .error (.invalidPath (reprStr e)))
  requireTrue "deleted-branch parked run reaped"
    (recMain.reapedOrphanRuns.any fun r => r.runId == "run-orphan-parked-del" && r.trigger == "branch-deleted" && r.worktreeRemoved)
  requireTrue "deleted-branch young dead run reaped immediately under 3a"
    (recMain.reapedOrphanRuns.any fun r => r.runId == "run-orphan-dead-del" && r.trigger == "branch-deleted" && r.worktreeRemoved)
  requireTrue "active-branch parked run skipped" (recMain.skippedActiveBranch.contains "run-orphan-parked-active")
  requireTrue "young active-branch dead run skipped" (recMain.skippedActiveBranch.contains "run-orphan-dead-young")
  requireTrue "dirty worktree run skipped" (recMain.skippedDirtyOrMoved.contains "run-orphan-dirty")
  requireTrue "moved HEAD worktree run skipped" (recMain.skippedDirtyOrMoved.contains "run-orphan-moved")
  requireTrue "live-locked deleted-branch run skipped" (recMain.skippedLiveHeld.contains liveKey)
  requireTrue "live-locked run NOT reaped" (!(recMain.reapedOrphanRuns.any fun r => r.runId == "run-orphan-live"))

  requireTrue "reaped parked-del worktree removed" (!(← pathExists wtDirPDel))
  requireTrue "reaped dead-del worktree removed" (!(← pathExists wtDirDDel))
  requireTrue "active parked worktree preserved" (← pathExists wtDirPAct)
  requireTrue "young dead worktree preserved" (← pathExists wtDirDYoung)
  requireTrue "dirty worktree preserved" (← pathExists wtDirDirty)
  requireTrue "moved HEAD worktree preserved" (← pathExists wtDirMoved)
  requireTrue "live-locked worktree preserved" (← pathExists wtDirLive)

  for (ridStr, expSha) in [("run-orphan-parked-del", hParkedDel), ("run-orphan-dead-del", hDeadDel)] do
    match recMain.reapedOrphanRuns.find? (fun r => r.runId == ridStr) with
    | some r =>
      match r.archiveRef with
      | some ref =>
        requireTrue s!"{ridStr} archive ref prefix" (ref.startsWith "refs/vandv/archive/")
        let refTarget ← expectOk s!"{ridStr} arch target" (← VandVShell.Git.directRefTarget {} bareDir ref)
        requireTrue s!"{ridStr} archive ref points to submittedHead" (refTarget == some expSha)
      | none => throw (IO.userError s!"{ridStr} missing archiveRef")
    | none => throw (IO.userError s!"{ridStr} missing from reapedOrphanRuns")

  let ledgerAfter ← expectOk "t8-ledger-after" (← withReadOnlyStore home defaultDbFileName fun ro => do
    let st ← match ← rehydrateRepoStateReadOnly ro own with
      | .ok s => pure s
      | .error e => return .error e
    return .ok st.ledger)
  requireTrue "s.ledger (SM1, defects, watermarks, FV telemetry) 100% unchanged after orphan GC"
    (ledgerAfter == ledgerBefore)

  let recZeroRet ← expectOk "t8-gc-zero-ret" (← runGC home 10000 { retentionMs := 0, repoContext := some gcCtx })
  requireTrue "active-branch parked run STILL skipped even at retentionMs=0"
    (recZeroRet.skippedActiveBranch.contains "run-orphan-parked-active")

  let hoRoot := base ++ "/t8-human-only"
  let (_, hoSrc) ← mkGitTestPairForOrphanGc hoRoot
  let hoHome := hoRoot ++ "/home"
  let hoRepoStr := "owner/vandv-orphan-ho"
  let hoRepo ← expectOk "t8-ho-repo" (RepoId.parse hoRepoStr)
  let hHo ← createBranchCommit hoSrc "feat/orphan-ho" "ho.txt" "human-only\n"
  let ridHo ← expectOk "rid-ho" (RunId.parse "run-orphan-ho")
  let (hoBare, wtIdHo, wtDirHo) ← setupBareAndWorktree hoHome hoRepo hoSrc ridHo hHo
  let hoOwn ← commitCleanPipelineRun hoHome hoRepoStr "feat/orphan-ho" "run-orphan-ho" "cs-ho" hHo wtIdHo 1000 true true true
  let _ ← runGitOut hoSrc #["branch", "-D", "feat/orphan-ho"]
  let _ ← runGitOut hoSrc #["push", "-q", "origin", "--delete", "feat/orphan-ho"]
  let hoLedgerBefore ← expectOk "t8-ho-ledger-before" (← withReadOnlyStore hoHome defaultDbFileName fun ro => do
    match ← rehydrateRepoStateReadOnly ro hoOwn with
    | .ok s => return .ok s.ledger
    | .error e => return .error e)
  let hoCtx : GCRepoContext :=
    { repoId := hoRepo, repoDir := hoSrc, remoteName := "origin", remoteConfigured := true, transports := [.file] }
  let hoRec ← expectOk "t8-ho-gc" (← runGC hoHome 5000 { retentionMs := 604800000, repoContext := some hoCtx })
  requireTrue "human_only_governance=true repo reaps clean deleted-branch orphan uniformly"
    (hoRec.reapedOrphanRuns.any fun r => r.runId == "run-orphan-ho" && r.trigger == "branch-deleted" && r.worktreeRemoved)
  requireTrue "human_only_governance=true worktree removed" (!(← pathExists wtDirHo))
  match hoRec.reapedOrphanRuns.find? (fun r => r.runId == "run-orphan-ho") with
  | some r =>
    match r.archiveRef with
    | some ref =>
      let target ← expectOk "t8-ho-arch" (← VandVShell.Git.directRefTarget {} hoBare ref)
      requireTrue "human_only_governance=true archive ref intact" (target == some hHo)
    | none => throw (IO.userError "ho reaped run missing archiveRef")
  | none => throw (IO.userError "ho reaped run missing")
  let hoLedgerAfter ← expectOk "t8-ho-ledger-after" (← withReadOnlyStore hoHome defaultDbFileName fun ro => do
    match ← rehydrateRepoStateReadOnly ro hoOwn with
    | .ok s => return .ok s.ledger
    | .error e => return .error e)
  requireTrue "human_only_governance=true ledger unchanged" (hoLedgerAfter == hoLedgerBefore)

def setupAcceptedRiskAndDeadRunForRace
    (root repoStr runIdStr branchName : String)
    (tsDead : Nat) : IO (String × RepoId × GCRepoContext × RepoOwnership × DefectSource × String × String × CommitSha) := do
  let (_, srcDir) ← mkGitTestPairForOrphanGc root
  let home := root ++ "/home"
  let repo ← expectOk s!"race-repo-{runIdStr}" (RepoId.parse repoStr)
  let pol ← mkPolicy repoStr
  let scope ← expectOk s!"race-scope-{runIdStr}" (SpecificScope.parseRepoFile "README.md" true)
  let src ← expectOk s!"race-src-{runIdStr}" (DefectSource.construct pol.repo (some .unvalidatedBoundaryInput) (some scope))
  let hSeed ← createBranchCommit srcDir "feat/race-seed" "seed.txt" "seed\n"
  let ridSeed ← expectOk s!"race-seed-rid-{runIdStr}" (RunId.parse "run-race-seed")
  let (_, wtIdSeed, _) ← setupBareAndWorktree home repo srcDir ridSeed hSeed
  let seedEntry ← expectOk s!"race-seed-entry-{runIdStr}" <|
    decodeGateEntryRequest
      { repoId := repoStr
        changeSetId := "cs-race-seed"
        runId := "run-race-seed"
        branch := "feat/race-seed"
        defaultBranch := "main"
        submittedHeadSha := hSeed.value
        repoOwners := ["alice", "coord-1"]
        humanOnlyGovernance := false
        changes := [⟨"chg-race-seed", "Seed standing ownerAcceptedRisk for concurrent reopen race test", ["author-1"]⟩]
        nestedGateContext := false
        closingRefs := [] }
  let own := seedEntry.ownership
  let alice ← expectOk "race-alice" (ActorId.parse "alice")
  let author1 ← expectOk "race-author1" (ActorId.parse "author-1")
  let checker ← expectOk "race-checker" (ActorId.parse "checker-1")
  let ownerProof ← expectOk "race-owner-proof"
    (AuthorityProof.mintOwner own alice .humanOwner .explicitInteractive [author1])
  let chkProof ← expectOk "race-chk-proof"
    (AuthorityProof.mintIndependentChecker own.repo checker .independentChecker .unattendedAutomation [author1])
  let ratAccept ← expectOk "race-rat-accept" (NonVacuousRationale.parse "Accept risk on seed run to test concurrent reopen race")
  let rc ← expectOk "race-rc" (RootCause.construct .spec "Race test defect source")
  let store ← expectOk s!"race-store-{runIdStr}" (← openReadWrite home)
  try
    let s0 ← expectOk "race-s0" (← rehydrateRepoState store own)
    let s1 ← stepAndCommit "race-seed-enter" store s0 100 (.enterChangeSet seedEntry)
    let k1 ← getPendingKey "race-seed-k1" s1 ridSeed
    let s2 ← stepAndCommit "race-seed-pol" store s1 101 (.effectCompleted k1 (.policyLoaded pol))
    let k2 ← getPendingKey "race-seed-k2" s2 ridSeed
    let s3 ← stepAndCommit "race-seed-wt" store s2 102 (.effectCompleted k2 (.worktreePrepared wtIdSeed hSeed .clean))
    let k3 ← getPendingKey "race-seed-k3" s3 ridSeed
    let s4 ← stepAndCommit "race-seed-reb" store s3 103 (.effectCompleted k3 (.rebaseCompleted hSeed .clean true true []))
    let fidSeed ← expectOk "race-fid-seed" (FindingId.parse "f-race-seed")
    let cidSeed ← expectOk "race-cid-seed" (ChangeId.parse "chg-race-seed")
    let findSeed : ConfirmedDefectFinding :=
      { findingId := fidSeed
        runId := ridSeed
        source := src
        attributedChanges := OccurrenceKey.singleton cidSeed
        rootCauses := NonEmptyList.singleton rc
        contentKey := "race-seed-defect"
        description := "Seed confirmed defect for ownerAcceptedRisk"
        repairIntroduced := false }
    let repSeed ← expectOk "race-rep-seed"
      (ReviewStepReport.construct pol hSeed ["README.md"] ["README.md"] [.confirmedDefect findSeed])
    let s5 ← stepAndCommit "race-seed-rev" store s4 104 (.reviewStepReported ridSeed repSeed)
    let defSeedId ← match findBranchRunByRunId? s5 ridSeed with
      | some br => match br.defects.head? with | some d => pure d.defectId | none => throw (IO.userError "missing seed defect")
      | none => throw (IO.userError "missing seed br")
    let propSeed : ClosureProposal :=
      { defectId := defSeedId
        instanceAction := .fixedBeforeLanding
        systemicAction := .requestOwnerAcceptedRisk ratAccept
        certifier := .independentChecker chkProof
        fixerActor := none }
    let s6 ← stepAndCommit "race-seed-prop" store s5 105 (.submitClosureProposals ridSeed (NonEmptyList.singleton propSeed))
    let s7 ← stepAndCommit "race-seed-accept" store s6 106 (.ownerDecided (some ridSeed) (.acceptSystemicRisk ownerProof src ratAccept))
    let s8 ← stepAndCommit "race-seed-abort" store s7 107 (.ownerDecided (some ridSeed) (.abortRun ownerProof "seed complete"))
    let _ ← match findBranchRunByRunId? s8 ridSeed with
      | some br =>
        match br.phase with
        | .awaitingEffect pend _ =>
          let _ ← stepAndCommit "race-seed-clean" store s8 108 (.effectCompleted pend.idempotencyKey .worktreeCleaned)
          pure ()
        | _ => pure ()
      | none => pure ()
  finally
    let _ ← store.close

  let hRace ← createBranchCommit srcDir branchName "race.txt" s!"{runIdStr}\n"
  let ridRace ← expectOk s!"race-rid-{runIdStr}" (RunId.parse runIdStr)
  let (bareDir, wtIdRace, wtDirRace) ← setupBareAndWorktree home repo srcDir ridRace hRace
  let raceEntry ← expectOk s!"race-entry-{runIdStr}" <|
    decodeGateEntryRequest
      { repoId := repoStr
        changeSetId := "cs-" ++ runIdStr
        runId := runIdStr
        branch := branchName
        defaultBranch := "main"
        submittedHeadSha := hRace.value
        repoOwners := ["alice", "coord-1"]
        humanOnlyGovernance := false
        changes := [⟨"chg-" ++ runIdStr, "Dead run referencing ownerAcceptedRisk source for GC race test", ["author-1"]⟩]
        nestedGateContext := false
        closingRefs := [] }
  let store2 ← expectOk s!"race-store2-{runIdStr}" (← openReadWrite home)
  try
    let s0 ← expectOk "race2-s0" (← rehydrateRepoState store2 own)
    let t0 := if tsDead < s0.lastTimestampMs then s0.lastTimestampMs + 1 else tsDead
    let s1 ← stepAndCommit "race-enter" store2 s0 t0 (.enterChangeSet raceEntry)
    let k1 ← getPendingKey "race-k1" s1 ridRace
    let s2 ← stepAndCommit "race-pol" store2 s1 (t0 + 1) (.effectCompleted k1 (.policyLoaded pol))
    let k2 ← getPendingKey "race-k2" s2 ridRace
    let s3 ← stepAndCommit "race-wt" store2 s2 (t0 + 2) (.effectCompleted k2 (.worktreePrepared wtIdRace hRace .clean))
    let k3 ← getPendingKey "race-k3" s3 ridRace
    let s4 ← stepAndCommit "race-reb" store2 s3 (t0 + 3) (.effectCompleted k3 (.rebaseCompleted hRace .clean true true []))
    let fidRace ← expectOk "race-fid" (FindingId.parse ("f-" ++ runIdStr))
    let cidRace ← expectOk "race-cid" (ChangeId.parse ("chg-" ++ runIdStr))
    let findRace : ConfirmedDefectFinding :=
      { findingId := fidRace
        runId := ridRace
        source := src
        attributedChanges := OccurrenceKey.singleton cidRace
        rootCauses := NonEmptyList.singleton rc
        contentKey := "race-defect-" ++ runIdStr
        description := "Confirmed defect placing dead run in FirstPrinciplesRCA referencing src"
        repairIntroduced := false }
    let repRace ← expectOk "race-rep"
      (ReviewStepReport.construct pol hRace ["README.md"] ["README.md"] [.confirmedDefect findRace])
    let _ ← stepAndCommit "race-rev" store2 s4 (t0 + 4) (.reviewStepReported ridRace repRace)
  finally
    let _ ← store2.close
  let gcCtx : GCRepoContext :=
    { repoId := repo, repoDir := srcDir, remoteName := "origin", remoteConfigured := true, transports := [.file] }
  pure (home, repo, gcCtx, own, src, bareDir, wtDirRace, hRace)

def commitConcurrentReopen
    (home : String)
    (own : RepoOwnership)
    (src : DefectSource)
    (tsReopen : Nat) : IO Unit := do
  let alice ← expectOk "reopen-alice" (ActorId.parse "alice")
  let author1 ← expectOk "reopen-author1" (ActorId.parse "author-1")
  let ownerProof ← expectOk "reopen-owner-proof"
    (AuthorityProof.mintOwner own alice .humanOwner .explicitInteractive [author1])
  let ratReopen ← expectOk "reopen-rat" (NonVacuousRationale.parse "Concurrent cross-branch reopenAcceptedRisk bumping lastActivityAtMs")
  let store ← expectOk "reopen-store" (← openReadWrite home)
  try
    let s0 ← expectOk "reopen-s0" (← rehydrateRepoState store own)
    let _ ← stepAndCommit "reopen-commit" store s0 tsReopen (.ownerDecided none (.reopenAcceptedRisk ownerProof src ratReopen))
  finally
    let _ ← store.close

def testGcOrphanReapConcurrentReopenAndCommitSafety (base : String) : IO Unit := do
  let (home1, repo1, gcCtx1, own1, src1, bare1, wt1, _) ←
    setupAcceptedRiskAndDeadRunForRace (base ++ "/t9-skew") "owner/vandv-race-skew" "run-race-skew" "feat/race-skew" 2000
  let ridSkew ← expectOk "t9-rid-skew" (RunId.parse "run-race-skew")
  let fired1 ← IO.mkRef false
  let hookSkew : IO Unit := do
    if !(← fired1.get) then
      fired1.set true
      commitConcurrentReopen home1 own1 src1 10500
  let recSkew ← expectOk "t9-gc-skew"
    (← runGCWithBeforeOrphanCommitHook home1 10000 { retentionMs := 0, repoContext := some gcCtx1 } (some hookSkew))
  requireTrue "t9 skew hook fired" (← fired1.get)
  requireTrue "t9 concurrent reopen t_reopen > nowMs with retentionMs=0 NOT reaped" recSkew.reapedOrphanRuns.isEmpty
  requireTrue "t9 concurrent reopen t_reopen > nowMs reported in skippedActiveBranch"
    (recSkew.skippedActiveBranch.contains "run-race-skew")
  requireTrue "t9 concurrent reopen skew worktree preserved untouched on disk" (← pathExists wt1)
  let archSkew ← runGitOut bare1 #["for-each-ref", "refs/vandv/archive/"]
  requireTrue "t9 concurrent reopen skew created zero archive refs" archSkew.isEmpty
  let probeSkew ← expectOk "t9-probe-skew" (← probeRunLiveness home1 repo1 ridSkew)
  requireTrue "t9 concurrent reopen skew run remains non-terminal dead in SQLite" (probeSkew.observed == .dead)

  let (home2, repo2, gcCtx2, own2, src2, bare2, wt2, _) ←
    setupAcceptedRiskAndDeadRunForRace (base ++ "/t9-ret") "owner/vandv-race-ret" "run-race-ret" "feat/race-ret" 2000
  let ridRet ← expectOk "t9-rid-ret" (RunId.parse "run-race-ret")
  let fired2 ← IO.mkRef false
  let hookRet : IO Unit := do
    if !(← fired2.get) then
      fired2.set true
      commitConcurrentReopen home2 own2 src2 9000
  let recRet ← expectOk "t9-gc-ret"
    (← runGCWithBeforeOrphanCommitHook home2 10000 { retentionMs := 5000, repoContext := some gcCtx2 } (some hookRet))
  requireTrue "t9 ret hook fired" (← fired2.get)
  requireTrue "t9 concurrent reopen refreshing retentionMs NOT reaped" recRet.reapedOrphanRuns.isEmpty
  requireTrue "t9 concurrent reopen refreshing retentionMs reported in skippedActiveBranch"
    (recRet.skippedActiveBranch.contains "run-race-ret")
  requireTrue "t9 concurrent reopen retention worktree preserved untouched on disk" (← pathExists wt2)
  let archRet ← runGitOut bare2 #["for-each-ref", "refs/vandv/archive/"]
  requireTrue "t9 concurrent reopen retention created zero archive refs" archRet.isEmpty
  let probeRet ← expectOk "t9-probe-ret" (← probeRunLiveness home2 repo2 ridRet)
  requireTrue "t9 concurrent reopen retention run remains non-terminal dead in SQLite" (probeRet.observed == .dead)

  let (home3, _, gcCtx3, _, _, bare3, wt3, _) ←
    setupAcceptedRiskAndDeadRunForRace (base ++ "/t9-dirty") "owner/vandv-race-dirty" "run-race-dirty" "feat/race-dirty" 2000
  let fired3 ← IO.mkRef false
  let hookDirty : IO Unit := do
    if !(← fired3.get) then
      fired3.set true
      touchMarker (wt3 ++ "/late-untracked.txt") "do not lose late edit\n"
  let recDirty ← expectOk "t9-gc-dirty"
    (← runGCWithBeforeOrphanCommitHook home3 10000 { retentionMs := 5000, repoContext := some gcCtx3 } (some hookDirty))
  requireTrue "t9 dirty hook fired" (← fired3.get)
  requireTrue "t9 late dirty worktree NOT reaped" recDirty.reapedOrphanRuns.isEmpty
  requireTrue "t9 late dirty worktree reported in skippedDirtyOrMoved"
    (recDirty.skippedDirtyOrMoved.contains "run-race-dirty")
  requireTrue "t9 late dirty worktree preserved untouched on disk" (← pathExists wt3)
  let archDirty ← runGitOut bare3 #["for-each-ref", "refs/vandv/archive/"]
  requireTrue "t9 late dirty worktree created zero archive refs" archDirty.isEmpty

  let (home4, repo4, gcCtx4, _, _, bare4, wt4, h4) ←
    setupAcceptedRiskAndDeadRunForRace (base ++ "/t9-dbfail") "owner/vandv-race-dbfail" "run-race-dbfail" "feat/race-dbfail" 2000
  let ridDbFail ← expectOk "t9-rid-dbfail" (RunId.parse "run-race-dbfail")
  let dbPath4 := home4 ++ "/" ++ defaultDbFileName
  let walPath4 := dbPath4 ++ "-wal"
  let shmPath4 := dbPath4 ++ "-shm"
  let fired4 ← IO.mkRef false
  let hookDbFail : IO Unit := do
    if !(← fired4.get) then
      fired4.set true
      runExternal "chmod" #["0400", dbPath4]
      if ← pathExists walPath4 then
        runExternal "chmod" #["0400", walPath4]
      if ← pathExists shmPath4 then
        runExternal "chmod" #["0400", shmPath4]
  let dbFailRes ← runGCWithBeforeOrphanCommitHook home4 10000 { retentionMs := 5000, repoContext := some gcCtx4 } (some hookDbFail)
  runExternal "chmod" #["0600", dbPath4]
  if ← pathExists walPath4 then
    runExternal "chmod" #["0600", walPath4]
  if ← pathExists shmPath4 then
    runExternal "chmod" #["0600", shmPath4]
  requireTrue "t9 dbfail hook fired" (← fired4.get)
  match dbFailRes with
  | .error (.store _) => pure ()
  | other => throw (IO.userError s!"t9 expected store error on read-only db, got {reprStr other}")
  requireTrue "t9 worktree preserved untouched on disk when SQLite RW commit fails" (← pathExists wt4)
  let probeDbFail ← expectOk "t9-probe-dbfail" (← probeRunLiveness home4 repo4 ridDbFail)
  requireTrue "t9 run remains non-terminal dead when SQLite RW commit fails" (probeDbFail.observed == .dead)

  let recRecovered ← expectOk "t9-gc-recovered"
    (← runGC home4 10000 { retentionMs := 5000, repoContext := some gcCtx4 })
  requireTrue "t9 run reaped cleanly after DB restored"
    (recRecovered.reapedOrphanRuns.any fun r => r.runId == "run-race-dbfail" && r.trigger == "dead-past-retention" && r.worktreeRemoved)
  requireTrue "t9 worktree removed after DB restored and commit succeeded" (!(← pathExists wt4))
  match recRecovered.reapedOrphanRuns.find? (fun r => r.runId == "run-race-dbfail") with
  | some r =>
    match r.archiveRef with
    | some ref =>
      let target ← expectOk "t9-arch-target" (← VandVShell.Git.directRefTarget {} bare4 ref)
      requireTrue "t9 recovered archive ref points to exact submittedHead" (target == some h4)
    | none => throw (IO.userError "t9 recovered run missing archiveRef")
  | none => throw (IO.userError "t9 recovered run missing")

public def main (args : List String) : IO UInt32 := do
  match args with
  | "worker" :: rest => runWorker rest
  | [base] =>
    testFailFastAndBlockingRespond base
    testParallelDistinctBranches base
    testImmediateDeadAfterSigkill base
    testColdProbeAndColdGc base
    testGcReapingAndSafety base
    testSecurityKeysSymlinksAndTraversal base
    testZeroFalseDeadStartupAndRespond base
    testGcOrphanArchiveAndReap base
    testGcOrphanReapConcurrentReopenAndCommitSafety base
    IO.println "vandv-locks-test (multi-process OS locks, O_RDONLY probes, archive-before-reap orphan & terminal GC): all checks passed"
    return 0
  | _ =>
    IO.eprintln "Usage: vandv-locks-test <temp-dir>"
    return 2
