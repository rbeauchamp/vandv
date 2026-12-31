module

public import VandVShell.Custody
public import VandVShell.Locks
import Std.Data.HashMap

open VandVCore
open VandVShell.Posix
open VandVShell.Store
open VandVShell.Store.Codec
open VandVShell.Locks

public section

namespace VandVShell.GC

def defaultRetentionMs : Nat := 7 * millisPerDay

structure GCRepoContext where
  repoId : RepoId
  repoDir : String
  remoteName : String := "origin"
  remoteConfigured : Bool := false
  transports : List VandVShell.Git.TrustedTransport := []
  gitConfig : VandVShell.Git.GitExecConfig := {}
  deriving @[expose] DecidableEq

structure GCConfig where
  retentionMs : Nat := defaultRetentionMs
  dbRelName : String := VandVShell.Store.defaultDbFileName
  repoContext : Option GCRepoContext := none
  deriving @[expose] DecidableEq

inductive GCError where
  | lock (err : LockError)
  | store (err : StoreError)
  | posix (err : PosixError)
  | ioError (detail : String)
  deriving @[expose] DecidableEq, @[expose] Repr

structure ReapedOrphanRun where
  repo : String
  runId : String
  branch : String
  trigger : String
  reason : String
  archiveRef : Option String
  worktreeRemoved : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure GCReceipt where
  skippedContended : Bool
  coldMissingHome : Bool
  scannedKeys : Nat
  reapedLockFiles : List String
  reapedArtifacts : List String
  reapedOrphanRuns : List ReapedOrphanRun
  skippedLiveHeld : List String
  skippedNonTerminal : List String
  skippedActiveBranch : List String
  skippedUnverifiable : List String
  skippedDirtyOrMoved : List String
  skippedWithinRetention : List String
  skippedUnknown : List String
  skippedUnsafe : List String
  deriving @[expose] DecidableEq, @[expose] Repr

def emptyReceipt (skippedContended : Bool := false) (coldMissingHome : Bool := false) : GCReceipt :=
  { skippedContended
    coldMissingHome
    scannedKeys := 0
    reapedLockFiles := []
    reapedArtifacts := []
    reapedOrphanRuns := []
    skippedLiveHeld := []
    skippedNonTerminal := []
    skippedActiveBranch := []
    skippedUnverifiable := []
    skippedDirtyOrMoved := []
    skippedWithinRetention := []
    skippedUnknown := []
    skippedUnsafe := [] }

structure CandidateRun where
  runKey : String
  lockFileName : Option String
  artifactNames : List String
  deriving DecidableEq

inductive CandidateDbDecision where
  | eligible (repo : RepoId) (runId : RunId)
  | nonTerminal
  | withinRetention
  | unknown
  deriving DecidableEq

def cellOptNat (label : String) (row : Array SqlCell) (idx : Nat) : Except StoreError (Option Nat) :=
  match row[idx]? with
  | some .null => .ok none
  | some (.int n) =>
    if n.toInt >= 0 then .ok (some n.toInt.toNat)
    else .error (.schemaMismatch s!"negative INTEGER column at index {idx} for {label}")
  | _ => .error (.schemaMismatch s!"expected nullable INTEGER column at index {idx} for {label}")

def inspectOptionalSubdir (resolvedHome : String) (subName : String) :
    IO (Except GCError (Option String)) := do
  let rawPath := joinPath resolvedHome subName
  match ← lstatPath rawPath with
  | .error .notFound => return .ok none
  | .error e => return .error (.posix e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posix .symlinkRefused)
    else if st.kind != .dir then
      return .error (.posix .modeMismatch)
    else
      match ← checkLocalFs rawPath with
      | .error e => return .error (.posix e)
      | .ok () =>
        match ← resolveConfined resolvedHome rawPath with
        | .error e => return .error (.posix e)
        | .ok resolved => return .ok (some resolved)

def listDirNamesSorted (dirPath : String) : IO (Except GCError (List String)) := do
  try
    let entries ← (System.FilePath.mk dirPath).readDir
    let names := (entries.toList.map (·.fileName)).mergeSort (· <= ·)
    return .ok names
  catch ex =>
    return .error (.ioError s!"failed to read directory {dirPath}: {ex}")

def insertCandidateLock (cands : List CandidateRun) (key fileName : String) : List CandidateRun :=
  if cands.any (fun c => c.runKey == key) then
    cands.map fun c => if c.runKey == key then { c with lockFileName := some fileName } else c
  else
    cands ++ [{ runKey := key, lockFileName := some fileName, artifactNames := [] }]

def insertCandidateArtifact (cands : List CandidateRun) (key entryName : String) : List CandidateRun :=
  if cands.any (fun c => c.runKey == key) then
    cands.map fun c =>
      if c.runKey == key then
        { c with artifactNames := (c.artifactNames ++ [entryName]).eraseDups }
      else c
  else
    cands ++ [{ runKey := key, lockFileName := none, artifactNames := [entryName] }]

def collectCandidates
    (resolvedLocksDir : String)
    (resolvedArtifactsDir? : Option String) : IO (Except GCError (List CandidateRun × List String)) := do
  let lockNames ← match ← listDirNamesSorted resolvedLocksDir with
    | .ok ns => pure ns
    | .error e => return .error e
  let mut cands : List CandidateRun := []
  let mut unsafeEntries : List String := []
  for name in lockNames do
    match parseRunLockKeyFromFileName? name with
    | none => pure ()
    | some key =>
      let full := joinPath resolvedLocksDir name
      match ← lstatPath full with
      | .error .notFound => pure ()
      | .error e => return .error (.posix e)
      | .ok st =>
        if st.kind == .symlink then
          return .error (.posix .symlinkRefused)
        else if st.kind != .file then
          unsafeEntries := unsafeEntries ++ [name]
        else
          cands := insertCandidateLock cands key name
  match resolvedArtifactsDir? with
  | none => pure ()
  | some artDir =>
    let artNames ← match ← listDirNamesSorted artDir with
      | .ok ns => pure ns
      | .error e => return .error e
    for name in artNames do
      match parseRunArtifactKeyFromEntryName? name with
      | none => pure ()
      | some key =>
        let full := joinPath artDir name
        match ← lstatPath full with
        | .error .notFound => pure ()
        | .error e => return .error (.posix e)
        | .ok st =>
          if st.kind == .symlink then
            return .error (.posix .symlinkRefused)
          else if st.kind == .file || st.kind == .dir then
            cands := insertCandidateArtifact cands key name
          else
            unsafeEntries := unsafeEntries ++ [name]
  let sorted := cands.mergeSort (fun a b => a.runKey <= b.runKey)
  return .ok (sorted, unsafeEntries)

private inductive CandidateStepOutcome where
  | skippedLive
  | skippedNonTerminal
  | skippedWithinRetention
  | skippedUnknown
  | reaped (lockFile? : Option String) (artifacts : List String)

private structure OrphanPassSummary where
  reaped : List ReapedOrphanRun := []
  skippedLiveHeld : List String := []
  skippedActiveBranch : List String := []
  skippedUnverifiable : List String := []
  skippedDirtyOrMoved : List String := []

private inductive OrphanSingleOutcome where
  | ignored
  | reaped (rec : ReapedOrphanRun)
  | skippedLive (runKey : String)
  | skippedActive (runId : String)
  | skippedUnverifiable (runId : String)
  | skippedDirtyOrMoved (runId : String)

private def orphanTriggerWire : OrphanReapTrigger → String
  | .branchDeleted => "branch-deleted"
  | .deadPastRetention => "dead-past-retention"

private def orphanReapReason (branch : BranchRef) (retentionMs : Nat) : OrphanReapTrigger → String
  | .branchDeleted =>
    s!"orphan GC: source branch '{branch.branch}' verified absent locally and on remote"
  | .deadPastRetention =>
    s!"orphan GC: dead run exceeded retention window ({retentionMs}ms)"

private def probeBranchForOrphanGC
    (repoCtx? : Option GCRepoContext)
    (repo : RepoId)
    (branch : BranchRef) : IO OrphanBranchObservation := do
  match repoCtx? with
  | none => return .unverifiable
  | some ctx =>
    if ctx.repoId != repo then
      return .unverifiable
    else
      let fullRef := "refs/heads/" ++ branch.branch
      if !VandVShell.Git.isValidRefName fullRef then
        return .unverifiable
      else
        match ← VandVShell.Git.directRefTarget ctx.gitConfig ctx.repoDir fullRef with
        | .error _ => return .unverifiable
        | .ok (some _) => return .present
        | .ok none =>
          if !ctx.remoteConfigured then
            return .unverifiable
          else
            match ← VandVShell.Git.lsRemoteExact ctx.gitConfig ctx.repoDir ctx.remoteName fullRef ctx.transports with
            | .error _ => return .unverifiable
            | .ok (some _) => return .present
            | .ok none => return .verifiedAbsentLocallyAndRemote

private inductive WorktreeDiskProbe where
  | absent
  | presentClean (wtParentDir : String) (confinedWt : String) (observedHead : CommitSha)
  | dirtyOrMovedOrUnreadable

private def probeOrphanWorktreeOnDisk
    (gitCfg : VandVShell.Git.GitExecConfig)
    (resolvedHome : String)
    (repoKey : String)
    (runKey : String)
    (wtId? : Option String) : IO WorktreeDiskProbe := do
  let worktreesRoot := joinPath resolvedHome "worktrees"
  let wtParent := joinPath worktreesRoot repoKey
  let wtName := wtId?.getD ("wt-" ++ runKey)
  if !isSafeRelFileName wtName then
    return .dirtyOrMovedOrUnreadable
  match ← lstatPath worktreesRoot with
  | .error .notFound => return .absent
  | .error _ => return .dirtyOrMovedOrUnreadable
  | .ok stRoot =>
    if stRoot.kind != .dir then
      return .dirtyOrMovedOrUnreadable
    match ← resolveConfined resolvedHome worktreesRoot with
    | .error _ => return .dirtyOrMovedOrUnreadable
    | .ok confinedRoot =>
      match ← lstatPath wtParent with
      | .error .notFound => return .absent
      | .error _ => return .dirtyOrMovedOrUnreadable
      | .ok stParent =>
        if stParent.kind != .dir then
          return .dirtyOrMovedOrUnreadable
        match ← resolveConfined confinedRoot wtParent with
        | .error _ => return .dirtyOrMovedOrUnreadable
        | .ok confinedParent =>
          let rawWt := joinPath confinedParent wtName
          match ← lstatPath rawWt with
          | .error .notFound => return .absent
          | .error _ => return .dirtyOrMovedOrUnreadable
          | .ok stWt =>
            if stWt.kind != .dir then
              return .dirtyOrMovedOrUnreadable
            match ← resolveConfined confinedParent rawWt with
            | .error _ => return .dirtyOrMovedOrUnreadable
            | .ok confinedWt =>
              match ← VandVShell.Git.revParseCommit gitCfg confinedWt "HEAD" with
              | .error _ => return .dirtyOrMovedOrUnreadable
              | .ok headSha =>
                match ← VandVShell.Git.probeWorktreeCleanliness gitCfg confinedWt with
                | .error _ => return .dirtyOrMovedOrUnreadable
                | .ok .clean => return .presentClean confinedParent confinedWt headSha
                | .ok _ => return .dirtyOrMovedOrUnreadable

private def resolveConfinedBareGateDir? (resolvedHome : String) (repoKey : String) :
    IO (Option String) := do
  let reposDir := joinPath resolvedHome "repos"
  match ← lstatPath reposDir with
  | .ok st =>
    if st.kind != .dir then return none
    match ← resolveConfined resolvedHome reposDir with
    | .error _ => return none
    | .ok confinedRepos =>
      let rawBare := joinPath confinedRepos (repoKey ++ ".git")
      match ← lstatPath rawBare with
      | .ok stB =>
        if stB.kind != .dir then return none
        match ← resolveConfined confinedRepos rawBare with
        | .ok confinedBare => return some confinedBare
        | .error _ => return none
      | .error _ => return none
  | .error _ => return none

private def archiveOrphanCommitUnderRepoLock
    (gcLease : GcLease)
    (gitCfg : VandVShell.Git.GitExecConfig)
    (repo : RepoId)
    (bareGateDir? : Option String)
    (fallbackRepoDir? : Option String)
    (archiveRef : String)
    (submittedHead : CommitSha) : IO (Except String Bool) := do
  let resRef ← IO.mkRef (Except.ok false : Except String Bool)
  match ← withRepoCommitLeaseOnGc gcLease repo (fun _ => do
    match bareGateDir? with
    | some bareDir =>
      match ← VandVShell.Custody.ensureArchiveRef gitCfg bareDir archiveRef submittedHead with
      | .ok () =>
        resRef.set (.ok true)
        return .ok ()
      | .error errBare =>
        match fallbackRepoDir? with
        | some srcDir =>
          match ← VandVShell.Custody.ensureArchiveRef gitCfg srcDir archiveRef submittedHead with
          | .ok () =>
            resRef.set (.ok true)
            return .ok ()
          | .error errSrc =>
            resRef.set (.error s!"archive failed in bare ({reprStr errBare}) and repo ({reprStr errSrc})")
            return .ok ()
        | none =>
          resRef.set (.error s!"archive failed in bare repo: {reprStr errBare}")
          return .ok ()
    | none =>
      match fallbackRepoDir? with
      | some srcDir =>
        match ← VandVShell.Custody.ensureArchiveRef gitCfg srcDir archiveRef submittedHead with
        | .ok () =>
          resRef.set (.ok true)
          return .ok ()
        | .error errSrc =>
          resRef.set (.error s!"archive failed in repo: {reprStr errSrc}")
          return .ok ()
      | none =>
        resRef.set (.ok false)
        return .ok ()) with
  | .error e => return .error s!"repo lock error during archive: {reprStr e}"
  | .ok () => resRef.get

private def reapSingleOrphanCandidate
    (gcLease : GcLease)
    (repo : RepoId)
    (runId : RunId)
    (branchName : String)
    (nowMs : Nat)
    (config : GCConfig) : IO (Except GCError OrphanSingleOutcome) := do
  let resolvedHome := gcLease.root.vandvHome
  let repoKey ← match repoLockKey repo with
    | .ok k => pure k
    | .error e => return .error (.lock e)
  let runKey ← match runLockKey repo runId with
    | .ok k => pure k
    | .error e => return .error (.lock e)
  let outcomeRef ← IO.mkRef (Except.ok OrphanSingleOutcome.ignored : Except GCError OrphanSingleOutcome)
  let lockRes ← withGcBranchAndOptionalRunLock gcLease repo branchName runId (do
    let precheckRes ← withReadOnlyStore resolvedHome config.dbRelName fun ro => do
      match ← ro.inferPersistedOwnership repo with
      | .error e => return .error e
      | .ok none => return .ok none
      | .ok (some ownership) =>
        match ← rehydrateRepoStateReadOnly ro ownership with
        | .error e => return .error e
        | .ok state =>
          return .ok (some (ownership, projectOrphanReapPrecheck state runId))
    match precheckRes with
    | .error .notFound =>
      outcomeRef.set (.ok .ignored)
      return .ok ()
    | .error e =>
      outcomeRef.set (.error (.store e))
      return .ok ()
    | .ok none =>
      outcomeRef.set (.ok .ignored)
      return .ok ()
    | .ok (some (_, .notEligibleTerminalOrPublished)) =>
      outcomeRef.set (.ok .ignored)
      return .ok ()
    | .ok (some (_, .dirtyOrMovedCustody)) =>
      outcomeRef.set (.ok (.skippedDirtyOrMoved runId.value))
      return .ok ()
    | .ok (some (ownership, .eligibleCandidate kind branch submittedHead wtId? reqArch lastActivityAtMs)) =>
      let branchObs ← probeBranchForOrphanGC config.repoContext repo branch
      match orphanReapTrigger? kind branchObs lastActivityAtMs nowMs config.retentionMs with
      | none =>
        if branchObs == .present then
          outcomeRef.set (.ok (.skippedActive runId.value))
        else
          outcomeRef.set (.ok (.skippedUnverifiable runId.value))
        return .ok ()
      | some trigger =>
        let gitCfg :=
          match config.repoContext with
          | some ctx => ctx.gitConfig
          | none => {}
        let diskProbe ← probeOrphanWorktreeOnDisk gitCfg resolvedHome repoKey runKey wtId?
        let (wtOnDisk?, wtHeadOk) :=
          match diskProbe with
          | .absent => (none, true)
          | .presentClean wtParent confinedWt obsHead =>
            (some (wtParent, confinedWt), obsHead == submittedHead)
          | .dirtyOrMovedOrUnreadable => (none, false)
        if !wtHeadOk then
          outcomeRef.set (.ok (.skippedDirtyOrMoved runId.value))
          return .ok ()
        let scopeSeg := "gc-" ++ runKey
        let archRef ← match VandVShell.Custody.mkArchiveRef branch scopeSeg submittedHead with
          | .ok r => pure r
          | .error _ =>
            outcomeRef.set (.ok (.skippedUnverifiable runId.value))
            return .ok ()
        let bareGateDir? ← resolveConfinedBareGateDir? resolvedHome repoKey
        let fallbackRepoDir? :=
          match config.repoContext with
          | some ctx =>
            if ctx.repoId == repo && wtOnDisk?.isNone then some ctx.repoDir else none
          | none => none
        let needArchive := wtOnDisk?.isSome || reqArch
        let archivedRef? ←
          match ← archiveOrphanCommitUnderRepoLock gcLease gitCfg repo bareGateDir? fallbackRepoDir? archRef submittedHead with
          | .ok true => pure (some archRef)
          | .ok false =>
            if needArchive then
              outcomeRef.set (.ok (.skippedUnverifiable runId.value))
              return .ok ()
            else
              pure none
          | .error _ =>
            if needArchive then
              outcomeRef.set (.ok (.skippedUnverifiable runId.value))
              return .ok ()
            else
              pure none
        let wtObs : OrphanWorktreeObservation ←
          match wtOnDisk?, archivedRef? with
          | some (wtParent, confinedWt), some validArch =>
            match bareGateDir? with
            | none =>
              outcomeRef.set (.ok (.skippedUnverifiable runId.value))
              return .ok ()
            | some bareDir =>
              match ← VandVShell.Git.removeDetachedWorktree gitCfg bareDir wtParent confinedWt with
              | .error _ =>
                outcomeRef.set (.ok (.skippedUnverifiable runId.value))
                return .ok ()
              | .ok () =>
                pure (.presentClean submittedHead validArch)
          | some _, none =>
            outcomeRef.set (.ok (.skippedUnverifiable runId.value))
            return .ok ()
          | none, optArch =>
            pure (.absent optArch)
        let reason := orphanReapReason branch config.retentionMs trigger
        let commitRes ← withRepoCommitLeaseOnGc gcLease repo (fun _ => do
          match ← VandVShell.Store.openReadWrite resolvedHome config.dbRelName {} with
          | .error e =>
            outcomeRef.set (.error (.store e))
            return .ok ()
          | .ok store =>
            try
              match ← rehydrateRepoState store ownership with
              | .error e =>
                outcomeRef.set (.error (.store e))
                return .ok ()
              | .ok state2 =>
                let stepNowMs := max nowMs state2.lastTimestampMs
                let req : OrphanReapRequest :=
                  { runId := runId
                    lockState := .unlockedOrMissing
                    branchState := branchObs
                    worktreeState := wtObs
                    retentionMs := config.retentionMs
                    reason := reason }
                match VandVCore.step state2 stepNowMs (.reapOrphanRun req) with
                | .error _ =>
                  outcomeRef.set (.ok (.skippedUnverifiable runId.value))
                  return .ok ()
                | .ok disp =>
                  match ← commitStepDisposition store stepNowMs (.reapOrphanRun req) disp (some state2) with
                  | .error e =>
                    outcomeRef.set (.error (.store e))
                    return .ok ()
                  | .ok _ =>
                    outcomeRef.set (.ok (.reaped
                      { repo := repo.value
                        runId := runId.value
                        branch := branch.branch
                        trigger := orphanTriggerWire trigger
                        reason := reason
                        archiveRef := archivedRef?
                        worktreeRemoved := wtOnDisk?.isSome }))
                    return .ok ()
            finally
              let _ ← store.close)
        match commitRes with
        | .error e => return .error e
        | .ok () => return .ok ())
  match lockRes with
  | .error e => return .error (.lock e)
  | .ok none => return .ok (.skippedLive runKey)
  | .ok (some ()) => outcomeRef.get

private def runOrphanReapPass
    (gcLease : GcLease)
    (nowMs : Nat)
    (config : GCConfig) : IO (Except GCError OrphanPassSummary) := do
  let nonTermRes ← withReadOnlyStore gcLease.root.vandvHome config.dbRelName fun ro =>
    ro.listNonTerminalRuns none
  let nonTermRuns ← match nonTermRes with
    | .error .notFound => return .ok {}
    | .error e => return .error (.store e)
    | .ok rs => pure rs
  let mut summary : OrphanPassSummary := {}
  for row in nonTermRuns do
    match ← reapSingleOrphanCandidate gcLease row.repo row.runId row.branchName nowMs config with
    | .error e => return .error e
    | .ok .ignored => pure ()
    | .ok (.reaped rec) =>
      summary := { summary with reaped := summary.reaped ++ [rec] }
    | .ok (.skippedLive rk) =>
      summary := { summary with skippedLiveHeld := (summary.skippedLiveHeld ++ [rk]).eraseDups }
    | .ok (.skippedActive rid) =>
      summary := { summary with skippedActiveBranch := (summary.skippedActiveBranch ++ [rid]).eraseDups }
    | .ok (.skippedUnverifiable rid) =>
      summary := { summary with skippedUnverifiable := (summary.skippedUnverifiable ++ [rid]).eraseDups }
    | .ok (.skippedDirtyOrMoved rid) =>
      summary := { summary with skippedDirtyOrMoved := (summary.skippedDirtyOrMoved ++ [rid]).eraseDups }
  return .ok summary

private def buildRunKeyIndex (ro : ReadOnlyStore) :
    IO (Except GCError (Std.HashMap String (List (RepoId × RunId)))) := do
  let rows ← match ← querySql ro.db
      "SELECT repo, run_id FROM run_status_index"
      #[] with
    | .ok rs => pure rs
    | .error e => return .error (.store e)
  let mut idx : Std.HashMap String (List (RepoId × RunId)) := {}
  for row in rows do
    let repoStr ← match cellText "run_status_index.repo" row 0 with
      | .ok s => pure s
      | .error e => return .error (.store e)
    let runIdStr ← match cellText "run_status_index.run_id" row 1 with
      | .ok s => pure s
      | .error e => return .error (.store e)
    match RepoId.parse repoStr, RunId.parse runIdStr with
    | .ok repo, .ok rid =>
      match runLockKey repo rid with
      | .ok k =>
        let existing := idx.getD k []
        idx := idx.insert k (existing ++ [(repo, rid)])
      | .error _ => pure ()
    | _, _ => pure ()
  return .ok idx

private def evaluateCandidateInDb
    (ro : ReadOnlyStore)
    (runKeyIndex : Std.HashMap String (List (RepoId × RunId)))
    (runKey : String)
    (nowMs : Nat)
    (retentionMs : Nat) : IO (Except GCError CandidateDbDecision) := do
  match runKeyIndex.getD runKey [] with
  | [(repo, rid)] =>
    let rows ← match ← querySql ro.db
        "SELECT liveness, last_activity_at_ms, status_json FROM run_status_index WHERE repo = ?1 AND run_id = ?2"
        #[.text repo.value, .text rid.value] with
      | .ok rs => pure rs
      | .error e => return .error (.store e)
    match rows[0]? with
    | none => return .ok .unknown
    | some row =>
      let liveStr ← match cellText "run_status_index.liveness" row 0 with
        | .ok s => pure s
        | .error e => return .error (.store e)
      let lastAct? ← match cellOptNat "run_status_index.last_activity_at_ms" row 1 with
        | .ok v => pure v
        | .error e => return .error (.store e)
      let statusJson ← match cellText "run_status_index.status_json" row 2 with
        | .ok s => pure s
        | .error e => return .error (.store e)
      let view ← match decodeRunStatusViewJson statusJson with
        | .ok v => pure v
        | .error e => return .error (.store (.codec e))
      let pendRows ← match ← querySql ro.db
          "SELECT COUNT(*) FROM pending_effects WHERE repo = ?1 AND run_id = ?2"
          #[.text repo.value, .text rid.value] with
        | .ok rs => pure rs
        | .error e => return .error (.store e)
      let pendCount ← match pendRows[0]? with
        | none => pure 0
        | some prow =>
          match cellNat "pending_effects.count" prow 0 with
          | .ok n => pure n
          | .error e => return .error (.store e)
      let brRows ← match ← querySql ro.db
          "SELECT liveness FROM branch_status_index WHERE repo = ?1 AND run_id = ?2"
          #[.text repo.value, .text rid.value] with
        | .ok rs => pure rs
        | .error e => return .error (.store e)
      let mut branchConsistentTerminal := true
      for brow in brRows do
        let bLive ← match cellText "branch_status_index.liveness" brow 0 with
          | .ok s => pure s
          | .error e => return .error (.store e)
        if bLive != "terminal" then
          branchConsistentTerminal := false
      let isTerminal :=
        liveStr == "terminal" &&
        view.liveness == .terminal &&
        !view.parked &&
        pendCount == 0 &&
        branchConsistentTerminal
      if !isTerminal then
        return .ok .nonTerminal
      else
        let effectiveTs? :=
          match view.lastActivityAtMs, lastAct? with
          | some a, _ => some a
          | none, some b => some b
          | none, none => none
        match effectiveTs? with
        | none => return .ok .withinRetention
        | some termMs =>
          if nowMs >= termMs && (nowMs - termMs) >= retentionMs then
            return .ok (.eligible repo rid)
          else
            return .ok .withinRetention
  | _ =>
    return .ok .unknown

def removeConfinedTreeAux (rootDir : String) (targetPath : String) : Nat → IO (Except GCError Unit)
  | 0 => return .error (.ioError s!"artifact removal depth limit exceeded under {targetPath}")
  | fuel + 1 => do
    match ← lstatPath targetPath with
    | .error .notFound => return .ok ()
    | .error e => return .error (.posix e)
    | .ok st =>
      if st.kind == .symlink then
        return .error (.posix .symlinkRefused)
      else
        match ← resolveConfined rootDir targetPath with
        | .error .notFound => return .ok ()
        | .error e => return .error (.posix e)
        | .ok confined =>
          if st.kind == .file then
            try
              IO.FS.removeFile (System.FilePath.mk confined)
              return .ok ()
            catch ex =>
              return .error (.ioError s!"failed to remove file {confined}: {ex}")
          else if st.kind == .dir then
            let names ← match ← listDirNamesSorted confined with
              | .ok ns => pure ns
              | .error e => return .error e
            for child in names do
              let childPath := joinPath confined child
              match ← removeConfinedTreeAux rootDir childPath fuel with
              | .error e => return .error e
              | .ok () => pure ()
            try
              IO.FS.removeDir (System.FilePath.mk confined)
              return .ok ()
            catch ex =>
              return .error (.ioError s!"failed to remove directory {confined}: {ex}")
          else
            return .error (.posix .modeMismatch)

private def unlinkVerifiedLockFile (lockFileName : String) (fd : Fd) (confinedPath : String) :
    IO (Except GCError Unit) := do
  match parseRunLockKeyFromFileName? lockFileName with
  | none =>
    return .error (.lock (.invalidKey "lock_file" s!"refusing to unlink non-run lock file: {lockFileName}"))
  | some _ =>
    match ← verifyRegularFileInode fd confinedPath with
    | .error e => return .error (.lock e)
    | .ok () =>
      try
        IO.FS.removeFile (System.FilePath.mk confinedPath)
        return .ok ()
      catch ex =>
        return .error (.ioError s!"failed to unlink run lock {confinedPath}: {ex}")

private def removeCandidateArtifacts
    (resolvedArtifactsDir? : Option String)
    (artifactNames : List String) : IO (Except GCError (List String)) := do
  match resolvedArtifactsDir? with
  | none => return .ok []
  | some artDir =>
    let mut reaped : List String := []
    for artName in artifactNames do
      let artPath := joinPath artDir artName
      match ← removeConfinedTreeAux artDir artPath 64 with
      | .error e => return .error e
      | .ok () => reaped := reaped ++ [artName]
    return .ok reaped

private def processAcquiredCandidate
    (ro? : Option ReadOnlyStore)
    (runKeyIndex : Std.HashMap String (List (RepoId × RunId)))
    (resolvedArtifactsDir? : Option String)
    (cand : CandidateRun)
    (lockName : String)
    (fd : Fd)
    (confinedPath : String)
    (nowMs : Nat)
    (retentionMs : Nat) : IO (Except GCError CandidateStepOutcome) := do
  let decisionRes ←
    match ro? with
    | none => pure (.ok CandidateDbDecision.unknown)
    | some ro => evaluateCandidateInDb ro runKeyIndex cand.runKey nowMs retentionMs
  match decisionRes with
  | .error e => return .error e
  | .ok .nonTerminal => return .ok .skippedNonTerminal
  | .ok .withinRetention => return .ok .skippedWithinRetention
  | .ok .unknown => return .ok .skippedUnknown
  | .ok (.eligible _ _) =>
    match ← flockFd fd .exclusive true with
    | .error .wouldBlock => return .ok .skippedLive
    | .error e => return .error (.posix e)
    | .ok () =>
      match ← verifyRegularFileInode fd confinedPath with
      | .error e => return .error (.lock e)
      | .ok () =>
        let recheckRes ←
          match ro? with
          | none => pure (.ok CandidateDbDecision.unknown)
          | some ro => evaluateCandidateInDb ro runKeyIndex cand.runKey nowMs retentionMs
        match recheckRes with
        | .error e => return .error e
        | .ok .nonTerminal => return .ok .skippedNonTerminal
        | .ok .withinRetention => return .ok .skippedWithinRetention
        | .ok .unknown => return .ok .skippedUnknown
        | .ok (.eligible _ _) =>
          match ← unlinkVerifiedLockFile lockName fd confinedPath with
          | .error e => return .error e
          | .ok () =>
            match ← removeCandidateArtifacts resolvedArtifactsDir? cand.artifactNames with
            | .error e => return .error e
            | .ok arts => return .ok (.reaped (some lockName) arts)

def processCandidatesUnderGcLease
    (gcLease : GcLease)
    (resolvedArtifactsDir? : Option String)
    (nowMs : Nat)
    (config : GCConfig) : IO (Except GCError GCReceipt) := do
  let resolvedHome := gcLease.root.vandvHome
  let resolvedLocksDir := gcLease.root.locksDir
  let orphanSummary ← match ← runOrphanReapPass gcLease nowMs config with
    | .ok s => pure s
    | .error e => return .error e
  let (cands, unsafeEntries) ← match ← collectCandidates resolvedLocksDir resolvedArtifactsDir? with
    | .ok res => pure res
    | .error e => return .error e
  if cands.isEmpty then
    return .ok
      { emptyReceipt false false with
        reapedOrphanRuns := orphanSummary.reaped
        skippedLiveHeld := orphanSummary.skippedLiveHeld
        skippedActiveBranch := orphanSummary.skippedActiveBranch
        skippedUnverifiable := orphanSummary.skippedUnverifiable
        skippedDirtyOrMoved := orphanSummary.skippedDirtyOrMoved
        skippedUnsafe := unsafeEntries }
  let ro? ← match ← VandVShell.Store.openReadOnly resolvedHome config.dbRelName with
    | .ok ro => pure (some ro)
    | .error .notFound => pure none
    | .error e => return .error (.store e)
  try
    let runKeyIndex ←
      match ro? with
      | none => pure ({} : Std.HashMap String (List (RepoId × RunId)))
      | some ro =>
        match ← buildRunKeyIndex ro with
        | .ok idx => pure idx
        | .error e => return .error e
    let mut reapedLocks : List String := []
    let mut reapedArts : List String := []
    let mut skippedLive : List String := orphanSummary.skippedLiveHeld
    let mut skippedNonTerm : List String := []
    let mut skippedRet : List String := []
    let mut skippedUnk : List String := []
    for cand in cands do
      let lockName := cand.lockFileName.getD ("run-" ++ cand.runKey ++ ".lock")
      let probeRes ← probeLockFileReadOnly resolvedHome lockName
      match probeRes with
      | .error e => return .error (.lock e)
      | .ok .wouldBlock =>
        skippedLive := (skippedLive ++ [cand.runKey]).eraseDups
      | .ok (.acquiredSh fd confinedPath) =>
        let stepRes ←
          try
            processAcquiredCandidate ro? runKeyIndex resolvedArtifactsDir? cand lockName fd confinedPath nowMs config.retentionMs
          finally
            releaseLockFd fd
        match stepRes with
        | .error e => return .error e
        | .ok .skippedLive =>
          skippedLive := (skippedLive ++ [cand.runKey]).eraseDups
        | .ok .skippedNonTerminal =>
          skippedNonTerm := skippedNonTerm ++ [cand.runKey]
        | .ok .skippedWithinRetention =>
          skippedRet := skippedRet ++ [cand.runKey]
        | .ok .skippedUnknown =>
          skippedUnk := skippedUnk ++ [cand.runKey]
        | .ok (.reaped lf? arts) =>
          match lf? with
          | some lf => reapedLocks := reapedLocks ++ [lf]
          | none => pure ()
          reapedArts := reapedArts ++ arts
      | .ok .notFound =>
        let decisionRes ←
          match ro? with
          | none => pure (.ok CandidateDbDecision.unknown)
          | some ro => evaluateCandidateInDb ro runKeyIndex cand.runKey nowMs config.retentionMs
        match decisionRes with
        | .error e => return .error e
        | .ok .nonTerminal =>
          skippedNonTerm := skippedNonTerm ++ [cand.runKey]
        | .ok .withinRetention =>
          skippedRet := skippedRet ++ [cand.runKey]
        | .ok .unknown =>
          skippedUnk := skippedUnk ++ [cand.runKey]
        | .ok (.eligible _ _) =>
          match ← removeCandidateArtifacts resolvedArtifactsDir? cand.artifactNames with
          | .error e => return .error e
          | .ok arts => reapedArts := reapedArts ++ arts
    return .ok
      { skippedContended := false
        coldMissingHome := false
        scannedKeys := cands.length
        reapedLockFiles := reapedLocks
        reapedArtifacts := reapedArts
        reapedOrphanRuns := orphanSummary.reaped
        skippedLiveHeld := skippedLive
        skippedNonTerminal := skippedNonTerm
        skippedActiveBranch := orphanSummary.skippedActiveBranch
        skippedUnverifiable := orphanSummary.skippedUnverifiable
        skippedDirtyOrMoved := orphanSummary.skippedDirtyOrMoved
        skippedWithinRetention := skippedRet
        skippedUnknown := skippedUnk
        skippedUnsafe := unsafeEntries }
  finally
    match ro? with
    | some ro => let _ ← ro.close
    | none => pure ()

def runGC
    (vandvHome : String)
    (nowMs : Nat)
    (config : GCConfig := {}) : IO (Except GCError GCReceipt) := do
  if !isSafeRelFileName config.dbRelName then
    return .error (.lock (.invalidPath s!"invalid dbRelName '{config.dbRelName}'"))
  match ← inspectReadOnlyHome vandvHome with
  | .error e => return .error (.lock e)
  | .ok none =>
    return .ok (emptyReceipt false true)
  | .ok (some resolvedHome) =>
    let locksDir? ← match ← inspectOptionalSubdir resolvedHome locksDirName with
      | .ok v => pure v
      | .error e => return .error e
    let artifactsDir? ← match ← inspectOptionalSubdir resolvedHome artifactsDirName with
      | .ok v => pure v
      | .error e => return .error e
    let dbExists ← match ← lstatPath (joinPath resolvedHome config.dbRelName) with
      | .ok _ => pure true
      | .error .notFound => pure false
      | .error e => return .error (.posix e)
    if locksDir?.isNone && artifactsDir?.isNone && !dbExists then
      return .ok (emptyReceipt false false)
    let innerRef ← IO.mkRef (Except.ok (emptyReceipt false false) : Except GCError GCReceipt)
    match ← withGcLease resolvedHome (fun gcLease => do
      let res ← processCandidatesUnderGcLease gcLease artifactsDir? nowMs config
      innerRef.set res
      return .ok ()) with
    | .error e => return .error (.lock e)
    | .ok none => return .ok (emptyReceipt true false)
    | .ok (some ()) => innerRef.get

end VandVShell.GC
