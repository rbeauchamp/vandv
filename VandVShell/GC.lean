module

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

structure GCConfig where
  retentionMs : Nat := defaultRetentionMs
  dbRelName : String := VandVShell.Store.defaultDbFileName
  deriving @[expose] DecidableEq, @[expose] Repr

inductive GCError where
  | lock (err : LockError)
  | store (err : StoreError)
  | posix (err : PosixError)
  | ioError (detail : String)
  deriving @[expose] DecidableEq, @[expose] Repr

structure GCReceipt where
  skippedContended : Bool
  coldMissingHome : Bool
  scannedKeys : Nat
  reapedLockFiles : List String
  reapedArtifacts : List String
  skippedLiveHeld : List String
  skippedNonTerminal : List String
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
    skippedLiveHeld := []
    skippedNonTerminal := []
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
    (resolvedHome : String)
    (resolvedLocksDir : String)
    (resolvedArtifactsDir? : Option String)
    (nowMs : Nat)
    (config : GCConfig) : IO (Except GCError GCReceipt) := do
  let (cands, unsafeEntries) ← match ← collectCandidates resolvedLocksDir resolvedArtifactsDir? with
    | .ok res => pure res
    | .error e => return .error e
  if cands.isEmpty then
    return .ok { emptyReceipt false false with skippedUnsafe := unsafeEntries }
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
    let mut skippedLive : List String := []
    let mut skippedNonTerm : List String := []
    let mut skippedRet : List String := []
    let mut skippedUnk : List String := []
    for cand in cands do
      let lockName := cand.lockFileName.getD ("run-" ++ cand.runKey ++ ".lock")
      let probeRes ← probeLockFileReadOnly resolvedHome lockName
      match probeRes with
      | .error e => return .error (.lock e)
      | .ok .wouldBlock =>
        skippedLive := skippedLive ++ [cand.runKey]
      | .ok (.acquiredSh fd confinedPath) =>
        let stepRes ←
          try
            processAcquiredCandidate ro? runKeyIndex resolvedArtifactsDir? cand lockName fd confinedPath nowMs config.retentionMs
          finally
            releaseLockFd fd
        match stepRes with
        | .error e => return .error e
        | .ok .skippedLive =>
          skippedLive := skippedLive ++ [cand.runKey]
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
        skippedLiveHeld := skippedLive
        skippedNonTerminal := skippedNonTerm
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
    if locksDir?.isNone && artifactsDir?.isNone then
      return .ok (emptyReceipt false false)
    let innerRef ← IO.mkRef (Except.ok (emptyReceipt false false) : Except GCError GCReceipt)
    match ← withGcLease resolvedHome (fun gcLease => do
      let res ← processCandidatesUnderGcLease
        gcLease.root.vandvHome gcLease.root.locksDir artifactsDir? nowMs config
      innerRef.set res
      return .ok ()) with
    | .error e => return .error (.lock e)
    | .ok none => return .ok (emptyReceipt true false)
    | .ok (some ()) => innerRef.get

end VandVShell.GC
