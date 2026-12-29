module

public import VandVShell.Git
public import VandVShell.Locks

open VandVCore
open VandVShell.Posix
open VandVShell.Store
open VandVShell.Store.Codec

public section

namespace VandVShell.Migrate

inductive MigrateError where
  | invalidPath (detail : String)
  | posix (err : PosixError)
  | store (err : StoreError)
  | lock (err : Locks.LockError)
  | corruptSource (detail : String)
  | backupFailed (detail : String)
  | parityMismatch (detail : String)
  | configError (detail : String)
  | unsupportedConfigKey (key : String) (guidance : String)
  | ioError (detail : String)
  deriving @[expose] DecidableEq, @[expose] Repr

def MigrateError.describe : MigrateError → String
  | .invalidPath d => s!"invalid migration path: {d}"
  | .posix e => s!"POSIX error during migration: {reprStr e}"
  | .store e => s!"store error during migration: {reprStr e}"
  | .lock e => s!"lock error during migration: {reprStr e}"
  | .corruptSource d => s!"corrupt v1 source database refused fail-closed: {d}"
  | .backupFailed d => s!"pre-migration backup failed: {d}"
  | .parityMismatch d => s!"migration parity check failed: {d}"
  | .configError d => s!"config migration error: {d}"
  | .unsupportedConfigKey k g => s!"unsupported config key '{k}' refused fail-closed: {g}"
  | .ioError d => s!"I/O error during migration: {d}"

def maxBackupFileBytes : UInt64 := 268435456
def maxConfigFileBytes : UInt64 := 1048576

structure DbBackupInfo where
  backupPath : String
  backupSha256 : String
  backupBytes : Nat
  walBackupPath : Option String := none
  walBackupSha256 : Option String := none
  deriving @[expose] DecidableEq, @[expose] Repr

def removeFileBestEffort (path : String) : IO Unit := do
  try
    IO.FS.removeFile (System.FilePath.mk path)
  catch _ =>
    pure ()

def writeTempFile0600Verified
    (mkErr : String → MigrateError)
    (tmpPath : String)
    (payload : ByteArray) : IO (Except MigrateError Unit) := do
  match ← openFile0600 tmpPath true true with
  | .error e => return .error (mkErr s!"cannot create temp file '{tmpPath}': {reprStr e}")
  | .ok fd =>
    let writeRes : Except MigrateError Unit ←
      try
        IO.FS.writeBinFile (System.FilePath.mk tmpPath) payload
        pure (.ok ())
      catch e =>
        pure (.error (mkErr s!"write failed for '{tmpPath}': {e}"))
    match writeRes with
    | .error err =>
      let _ ← closeFd fd
      removeFileBestEffort tmpPath
      return .error err
    | .ok () =>
      match ← verifyFdInode fd tmpPath with
      | .error e =>
        let _ ← closeFd fd
        removeFileBestEffort tmpPath
        return .error (mkErr s!"inode verification failed for '{tmpPath}': {reprStr e}")
      | .ok () =>
        match ← fsyncFd fd with
        | .error e =>
          let _ ← closeFd fd
          removeFileBestEffort tmpPath
          return .error (mkErr s!"fsync failed for '{tmpPath}': {reprStr e}")
        | .ok () =>
          let _ ← closeFd fd
          return .ok ()

def writeBytesAtomicVerified0600 (srcBytes : ByteArray) (backupsDir destName : String) :
    IO (Except MigrateError (String × String × Nat)) := do
  let expectedSha := Locks.sha256BytesHex srcBytes
  let pid ← getPid
  let rnd ← IO.rand 0 0xFFFFFF
  let tmpPath := joinPath backupsDir s!".{destName}.tmp.{pid}.{rnd}"
  let finalPath := joinPath backupsDir destName
  match ← writeTempFile0600Verified MigrateError.backupFailed tmpPath srcBytes with
  | .error e => return .error e
  | .ok () =>
    let readBack ← match ← Git.readFileNoFollowBounded tmpPath maxBackupFileBytes with
      | .ok bs => pure bs
      | .error e =>
        removeFileBestEffort tmpPath
        return .error (.backupFailed s!"read-back verification failed for '{tmpPath}': {reprStr e}")
    if readBack != srcBytes || Locks.sha256BytesHex readBack != expectedSha then
      removeFileBestEffort tmpPath
      return .error (.backupFailed s!"byte-for-byte backup verification mismatch for '{destName}'")
    match ← lstatPath tmpPath with
    | .error e =>
      removeFileBestEffort tmpPath
      return .error (.backupFailed s!"lstat failed on temp backup '{tmpPath}': {reprStr e}")
    | .ok st =>
      if st.kind != .file || (st.mode &&& 0o777) != 0o600 then
        removeFileBestEffort tmpPath
        return .error (.backupFailed s!"temp backup mode mismatch on '{tmpPath}'")
      let renameRes : Except MigrateError Unit ←
        try
          IO.FS.rename (System.FilePath.mk tmpPath) (System.FilePath.mk finalPath)
          pure (.ok ())
        catch e =>
          pure (.error (.backupFailed s!"atomic rename failed for '{finalPath}': {e}"))
      match renameRes with
      | .error err =>
        removeFileBestEffort tmpPath
        return .error err
      | .ok () =>
        match ← fsyncDir backupsDir with
        | .error e => return .error (.backupFailed s!"fsync backups dir failed: {reprStr e}")
        | .ok () =>
          match ← lstatPath finalPath with
          | .error e => return .error (.backupFailed s!"final backup stat failed: {reprStr e}")
          | .ok finSt =>
            if finSt.kind != .file || (finSt.mode &&& 0o777) != 0o600 then
              return .error (.backupFailed s!"final backup mode mismatch on '{finalPath}'")
            return .ok (finalPath, expectedSha, srcBytes.size)

def copyFileAtomicVerified0600 (srcPath backupsDir destName : String) :
    IO (Except MigrateError (String × String × Nat)) := do
  let srcBytes ← match ← Git.readFileNoFollowBounded srcPath maxBackupFileBytes with
    | .ok bs => pure bs
    | .error e => return .error (.backupFailed s!"cannot read '{srcPath}': {reprStr e}")
  writeBytesAtomicVerified0600 srcBytes backupsDir destName

def ensureBackupsDir (resolvedHome : String) : IO (Except MigrateError String) := do
  let rawDir := joinPath resolvedHome "backups"
  match ← mkdir0700 rawDir true with
  | .error e => return .error (.backupFailed s!"cannot create backups directory: {reprStr e}")
  | .ok () =>
    match ← checkLocalFs rawDir with
    | .error e => return .error (.backupFailed s!"backups directory non-local fs: {reprStr e}")
    | .ok () =>
      match ← resolveConfined resolvedHome rawDir with
      | .error e => return .error (.backupFailed s!"backups directory confinement failed: {reprStr e}")
      | .ok confined => return .ok confined

def createPreMigrationBackup
    (resolvedHome dbRelName : String)
    (sourceDbBytes : ByteArray)
    (sourceWalBytes? : Option ByteArray)
    (nowMs : Nat) : IO (Except MigrateError DbBackupInfo) := do
  let rawDbPath := joinPath resolvedHome dbRelName
  match ← lstatPath rawDbPath with
  | .error .notFound =>
    let backupsDir ← match ← ensureBackupsDir resolvedHome with
      | .ok d => pure d
      | .error e => return .error e
    let pid ← getPid
    let rnd ← IO.rand 0 0xFFFF
    let baseName := s!"{dbRelName}.pre-migrate-source-{nowMs}-{pid}-{rnd}.bak"
    let (bakPath, bakSha, bakBytes) ←
      match ← writeBytesAtomicVerified0600 sourceDbBytes backupsDir baseName with
      | .ok t => pure t
      | .error e => return .error e
    let (walBakPath?, walBakSha?) ←
      match sourceWalBytes? with
      | none => pure (none, none)
      | some wbs =>
        if wbs.isEmpty then
          pure (none, none)
        else
          match ← writeBytesAtomicVerified0600 wbs backupsDir (baseName ++ "-wal") with
          | .ok (wp, ws, _) => pure (some wp, some ws)
          | .error e => return .error e
    return .ok
      { backupPath := bakPath
        backupSha256 := bakSha
        backupBytes := bakBytes
        walBackupPath := walBakPath?
        walBackupSha256 := walBakSha? }
  | .error e => return .error (.posix e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posix .symlinkRefused)
    else if st.kind != .file then
      return .error (.posix .modeMismatch)
    else
      let confinedDb ← match ← resolveConfined resolvedHome rawDbPath with
        | .ok p => pure p
        | .error e => return .error (.posix e)
      let backupsDir ← match ← ensureBackupsDir resolvedHome with
        | .ok d => pure d
        | .error e => return .error e
      let pid ← getPid
      let rnd ← IO.rand 0 0xFFFF
      let baseName := s!"{dbRelName}.pre-migrate-{nowMs}-{pid}-{rnd}.bak"
      let (bakPath, bakSha, bakBytes) ←
        match ← copyFileAtomicVerified0600 confinedDb backupsDir baseName with
        | .ok t => pure t
        | .error e => return .error e
      let walPath := confinedDb ++ "-wal"
      let (walBakPath?, walBakSha?) ←
        match ← lstatPath walPath with
        | .error .notFound => pure (none, none)
        | .error e => return .error (.posix e)
        | .ok wst =>
          if wst.kind == .symlink then
            return .error (.posix .symlinkRefused)
          else if wst.kind != .file then
            return .error (.posix .modeMismatch)
          else if wst.size == 0 then
            pure (none, none)
          else
            match ← copyFileAtomicVerified0600 walPath backupsDir (baseName ++ "-wal") with
            | .ok (wp, ws, _) => pure (some wp, some ws)
            | .error e => return .error e
      return .ok
        { backupPath := bakPath
          backupSha256 := bakSha
          backupBytes := bakBytes
          walBackupPath := walBakPath?
          walBackupSha256 := walBakSha? }

structure MigrateDbRequest where
  vandvHome : String
  sourceDbPath : String
  dryRun : Bool := false
  extraOwners : List ActorId := []
  fallbackOwner : ActorId
  nowMs : Nat
  asOfMsOverride : Option Nat := none
  dbRelName : String := defaultDbFileName
  deriving @[expose] DecidableEq

structure RepoParityReceipt where
  repo : RepoId
  owners : List ActorId
  sourceCounts : V1TableCounts
  destinationCounts : V1TableCounts
  sourceFV : V1PerChangeFVTelemetry
  destinationFV : V1PerChangeFVTelemetry
  deriving @[expose] DecidableEq, @[expose] Repr

structure MigrateDbReceipt where
  dryRun : Bool
  sourcePath : String
  sourceSha256 : String
  destinationDbPath : String
  backup : Option DbBackupInfo
  idempotentReplay : Bool
  parityOk : Bool
  asOfMs : Nat
  repoCount : Nat
  repos : List RepoId
  droppedYamlConfigBlobs : Nat
  sourceCounts : V1TableCounts
  destinationCounts : V1TableCounts
  perRepo : List RepoParityReceipt
  deriving @[expose] DecidableEq, @[expose] Repr

def directDumpCounts (dump : V1DatabaseDump) : V1TableCounts :=
  { domainChangeSets := dump.changeSets.length
    domainChanges := dump.changes.length
    domainRunSweptChanges := dump.runSweptChanges.length
    domainChangeDefects := dump.changeDefects.length
    domainChangeDefectAttributions := dump.defectAttributions.length
    domainTwoPartClosures := dump.twoPartClosures.length
    domainStandingClosures := dump.standingClosures.length
    domainChurnWatermarks := dump.churnWatermarks.length
    domainGateEscapes := dump.gateEscapes.length
    domainGateEscapeChanges := dump.gateEscapeChanges.length }

def fingerprintSourceBytes (dbBytes : ByteArray) (walBytes? : Option ByteArray) : String × String :=
  let dbSha := Locks.sha256BytesHex dbBytes
  match walBytes? with
  | none => (dbSha, dbSha)
  | some walBytes =>
    let walSha := Locks.sha256BytesHex walBytes
    (dbSha, Locks.sha256Hex (dbSha ++ ":" ++ walSha))

def isCoordinatedLockFileName (nm : String) : Bool :=
  isSafeRelFileName nm &&
  nm.endsWith ".lock" &&
  (nm.startsWith "repo-" || nm.startsWith "branch-" || nm.startsWith "run-")

def collectMigrationLockNames
    (lockRoot : Locks.LockRoot)
    (plans : List V1RepoMigrationPlan) : IO (Except MigrateError (List String)) := do
  let mut names : List String := []
  for plan in plans do
    match Locks.repoLockFileName plan.repo with
    | .ok nm => names := names ++ [nm]
    | .error e => return .error (.lock e)
  let existingRes : Except MigrateError (List String) ←
    try
      let es ← (System.FilePath.mk lockRoot.locksDir).readDir
      pure (.ok ((es.toList.map (·.fileName)).filter isCoordinatedLockFileName))
    catch e =>
      pure (.error (.ioError s!"cannot scan locks dir '{lockRoot.locksDir}': {e}"))
  match existingRes with
  | .error e => return .error e
  | .ok existing =>
    let allSorted := ((names ++ existing).mergeSort (· <= ·)).eraseDups
    return .ok allSorted

def releaseMigrationLocks (fds : List Fd) : IO Unit := do
  for fd in fds.reverse do
    Locks.releaseLockFd fd

def acquireMigrationLocks
    (lockRoot : Locks.LockRoot)
    (plans : List V1RepoMigrationPlan) : IO (Except MigrateError (List Fd)) := do
  let mut held : List Fd := []
  for baseName in [Locks.gcLockFileName, "migrate.lock"] do
    match ← Locks.acquireExclusiveFd lockRoot baseName true with
    | .ok (fd, _) => held := held ++ [fd]
    | .error e =>
      releaseMigrationLocks held
      return .error (.lock e)
  let lockNames ← match ← collectMigrationLockNames lockRoot plans with
    | .ok ns => pure ns
    | .error e =>
      releaseMigrationLocks held
      return .error e
  for nm in lockNames do
    match ← Locks.acquireExclusiveFd lockRoot nm true with
    | .ok (fd, _) => held := held ++ [fd]
    | .error e =>
      releaseMigrationLocks held
      return .error (.lock e)
  return .ok held

def buildAllV1MigrationPlans
    (dump : V1DatabaseDump)
    (extraOwners : List ActorId)
    (fallbackOwner : ActorId)
    (asOfMs : Nat) : Except MigrateError (List V1RepoMigrationPlan × V1TableCounts) := do
  let groupedRepos ← match collectGroupedV1RepoIds dump with
    | .ok gs => .ok gs
    | .error msg => .error (.corruptSource msg)
  let mut plans : List V1RepoMigrationPlan := []
  let mut seenRepos : List RepoId := []
  let mut sumCounts : V1TableCounts := {}
  for (canonicalRepo, rawRepoIds) in groupedRepos do
    match buildV1RepoMigrationPlan Locks.sha256Hex dump canonicalRepo rawRepoIds extraOwners fallbackOwner asOfMs with
    | .error msg => return ← .error (.corruptSource msg)
    | .ok plan =>
      if seenRepos.contains plan.repo then
        return ← .error (.corruptSource s!"duplicate canonical repo id '{plan.repo.value}' across migration plans")
      seenRepos := seenRepos ++ [plan.repo]
      plans := plans ++ [plan]
      sumCounts := V1TableCounts.add sumCounts plan.tableCounts
  let direct := directDumpCounts dump
  if sumCounts != direct then
    .error (.parityMismatch "partitioned per-repo row counts do not sum to total source table counts")
  else
    .ok (plans, sumCounts)

def verifyPerRepoParity
    (plans : List V1RepoMigrationPlan)
    (commitRes : V1MigrationCommitResult) : Except MigrateError (List RepoParityReceipt) := do
  let mut out : List RepoParityReceipt := []
  for plan in plans do
    let destCounts ← match commitRes.perRepoDestCounts.find? (fun p => p.1 == plan.repo) with
      | some (_, c) => .ok c
      | none => .error (.parityMismatch s!"missing destination counts for repo '{plan.repo.value}'")
    let destFV ← match commitRes.perRepoDestFV.find? (fun p => p.1 == plan.repo) with
      | some (_, fv) => .ok fv
      | none => .error (.parityMismatch s!"missing destination FV telemetry for repo '{plan.repo.value}'")
    if destCounts != plan.tableCounts then
      return ← .error (.parityMismatch s!"table count mismatch for repo '{plan.repo.value}'")
    if destFV != plan.perChangeFV then
      return ← .error (.parityMismatch s!"rolling 7d/30d FV telemetry mismatch for repo '{plan.repo.value}'")
    out := out ++
      [{ repo := plan.repo
         owners := plan.ownership.owners.toList
         sourceCounts := plan.tableCounts
         destinationCounts := destCounts
         sourceFV := plan.perChangeFV
         destinationFV := destFV }]
  .ok out

def runMigrateDbWithHook
    (req : MigrateDbRequest)
    (beforeVerifyHook : Option (IO (Except StoreError Unit)) := none) :
    IO (Except MigrateError MigrateDbReceipt) := do
  if !isSafeRelFileName req.dbRelName then
    return .error (.invalidPath s!"unsafe destination dbRelName '{req.dbRelName}'")
  if req.vandvHome.isEmpty || req.vandvHome.toList.contains (Char.ofNat 0) then
    return .error (.invalidPath "VANDV_HOME must be non-empty without NUL bytes")
  let (confinedSource, dump, dbBytes, walBytes?) ←
    match ← loadV1DatabaseWithBytesReadOnly req.sourceDbPath with
    | .ok quad => pure quad
    | .error e => return .error (.store e)
  let (sourceSha256, sourceFingerprint) := fingerprintSourceBytes dbBytes walBytes?
  let asOfMs := req.asOfMsOverride.getD req.nowMs
  let (plans, sourceCounts) ←
    match buildAllV1MigrationPlans dump req.extraOwners req.fallbackOwner asOfMs with
    | .ok pair => pure pair
    | .error e => return .error e
  let destDbPath := joinPath req.vandvHome req.dbRelName
  if req.dryRun then
    let perRepo := plans.map fun p =>
      { repo := p.repo
        owners := p.ownership.owners.toList
        sourceCounts := p.tableCounts
        destinationCounts := p.tableCounts
        sourceFV := p.perChangeFV
        destinationFV := p.perChangeFV }
    return .ok
      { dryRun := true
        sourcePath := confinedSource
        sourceSha256
        destinationDbPath := destDbPath
        backup := none
        idempotentReplay := false
        parityOk := true
        asOfMs
        repoCount := plans.length
        repos := plans.map (·.repo)
        droppedYamlConfigBlobs := dump.droppedYamlBlobCount
        sourceCounts
        destinationCounts := sourceCounts
        perRepo }
  let lockRoot ← match ← Locks.ensureLockRoot req.vandvHome with
    | .ok r => pure r
    | .error e => return .error (.lock e)
  let heldLocks ← match ← acquireMigrationLocks lockRoot plans with
    | .ok fds => pure fds
    | .error e => return .error e
  try
    let backup ← match ← createPreMigrationBackup lockRoot.vandvHome req.dbRelName dbBytes walBytes? req.nowMs with
      | .ok b => pure b
      | .error e => return .error e
    let commitRes ←
      match ← commitV1MigrationAtomicWithHook lockRoot.vandvHome sourceFingerprint sourceCounts
          plans dump.droppedYamlBlobCount req.nowMs req.dbRelName beforeVerifyHook with
      | .ok r => pure r
      | .error e => return .error (.store e)
    if commitRes.destinationCounts != sourceCounts then
      return .error (.parityMismatch "aggregate source vs destination 10-table counts differ")
    let perRepo ← match verifyPerRepoParity plans commitRes with
      | .ok rs => pure rs
      | .error e => return .error e
    return .ok
      { dryRun := false
        sourcePath := confinedSource
        sourceSha256
        destinationDbPath := joinPath lockRoot.vandvHome req.dbRelName
        backup := some backup
        idempotentReplay := commitRes.idempotentReplay
        parityOk := true
        asOfMs
        repoCount := plans.length
        repos := plans.map (·.repo)
        droppedYamlConfigBlobs := dump.droppedYamlBlobCount
        sourceCounts
        destinationCounts := commitRes.destinationCounts
        perRepo }
  finally
    releaseMigrationLocks heldLocks

def runMigrateDb (req : MigrateDbRequest) : IO (Except MigrateError MigrateDbReceipt) :=
  runMigrateDbWithHook req none

def encodeDbBackupInfo (b : DbBackupInfo) : JsonValue :=
  .obj
    [ ("path", .str b.backupPath)
    , ("sha256", .str b.backupSha256)
    , ("bytes", JsonValue.ofNat b.backupBytes)
    , ("mode", .str "0600")
    , ("wal_path", match b.walBackupPath with | some p => .str p | none => .null)
    , ("wal_sha256", match b.walBackupSha256 with | some s => .str s | none => .null) ]

def encodeRepoParityReceipt (r : RepoParityReceipt) : JsonValue :=
  .obj
    [ ("repo", .str r.repo.value)
    , ("owners", .arr (r.owners.map fun a => .str a.value))
    , ("counts_match", .bool (r.sourceCounts == r.destinationCounts))
    , ("fv_match", .bool (r.sourceFV == r.destinationFV))
    , ("source_counts", encodeV1TableCounts r.sourceCounts)
    , ("destination_counts", encodeV1TableCounts r.destinationCounts)
    , ("source_fv", encodeV1PerChangeFVTelemetry r.sourceFV)
    , ("destination_fv", encodeV1PerChangeFVTelemetry r.destinationFV) ]

def encodeMigrateDbReceipt (r : MigrateDbReceipt) : JsonValue :=
  .obj
    [ ("ok", .bool true)
    , ("command", .str "migrate db")
    , ("dry_run", .bool r.dryRun)
    , ("parity_ok", .bool r.parityOk)
    , ("idempotent_replay", .bool r.idempotentReplay)
    , ("source_path", .str r.sourcePath)
    , ("source_sha256", .str r.sourceSha256)
    , ("destination_db_path", .str r.destinationDbPath)
    , ("backup", match r.backup with | some b => encodeDbBackupInfo b | none => .null)
    , ("as_of_ms", JsonValue.ofNat r.asOfMs)
    , ("repo_count", JsonValue.ofNat r.repoCount)
    , ("repos", .arr (r.repos.map fun id => .str id.value))
    , ("dropped_yaml_config_blobs", JsonValue.ofNat r.droppedYamlConfigBlobs)
    , ("source_counts", encodeV1TableCounts r.sourceCounts)
    , ("destination_counts", encodeV1TableCounts r.destinationCounts)
    , ("per_repo", .arr (r.perRepo.map encodeRepoParityReceipt)) ]

structure ConfigChangeEntry where
  fromKey : String
  toKey : String
  detail : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure ConfigGuidanceEntry where
  key : String
  category : String
  guidance : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure ConfigTranslateAcc where
  renames : List ConfigChangeEntry := []
  retired : List ConfigGuidanceEntry := []
  notes : List ConfigGuidanceEntry := []
  deriving @[expose] DecidableEq, @[expose] Repr

def ConfigTranslateAcc.addRename (acc : ConfigTranslateAcc) (fromKey toKey detail : String) :
    ConfigTranslateAcc :=
  { acc with renames := acc.renames ++ [{ fromKey, toKey, detail }] }

def ConfigTranslateAcc.addRetired (acc : ConfigTranslateAcc) (key guidance : String) :
    ConfigTranslateAcc :=
  { acc with retired := acc.retired ++ [{ key, category := "retired", guidance }] }

def ConfigTranslateAcc.addNote (acc : ConfigTranslateAcc) (key guidance : String) :
    ConfigTranslateAcc :=
  { acc with notes := acc.notes ++ [{ key, category := "note", guidance }] }

def upsertMapEntry (entries : List (String × YamlValue)) (k : String) (v : YamlValue) :
    List (String × YamlValue) :=
  if entries.any (fun p => p.1 == k) then
    entries.map fun p => if p.1 == k then (k, v) else p
  else
    entries ++ [(k, v)]

def isEmptyOptionalYaml : YamlValue → Bool
  | .null => true
  | .seq [] => true
  | .map [] => true
  | _ => false

def isEmptyOptionalStringYaml : YamlValue → Bool
  | .null => true
  | .str s => (trimStr s).isEmpty
  | _ => false

def parseGoDurationLoop (field raw : String) : Nat → List Char → Nat → Nat → Except MigrateError Nat
  | 0, _, _, _ => .error (.configError s!"duration too long for '{field}': '{raw}'")
  | _ + 1, [], _, acc =>
    if acc > 0 then .ok acc
    else .error (.configError s!"duration must be positive for '{field}': '{raw}'")
  | fuel + 1, cs, prevRank, acc =>
    let (digits, tail) := splitLeadingDigits cs
    if digits.isEmpty then
      .error (.configError s!"invalid duration syntax for '{field}': '{raw}'")
    else
      match parseYamlAsciiDigits digits 0, tail with
      | some n, 'h' :: rest =>
        if prevRank > 3 then parseGoDurationLoop field raw fuel rest 3 (acc + n * 3600)
        else .error (.configError s!"out-of-order or duplicate hour unit in '{field}': '{raw}'")
      | some _, 'm' :: 's' :: _ =>
        .error (.configError s!"sub-second unit unsupported for '{field}': '{raw}'")
      | some n, 'm' :: rest =>
        if prevRank > 2 then parseGoDurationLoop field raw fuel rest 2 (acc + n * 60)
        else .error (.configError s!"out-of-order or duplicate minute unit in '{field}': '{raw}'")
      | some n, 's' :: rest =>
        if prevRank > 1 then parseGoDurationLoop field raw fuel rest 1 (acc + n)
        else .error (.configError s!"out-of-order or duplicate second unit in '{field}': '{raw}'")
      | _, _ =>
        .error (.configError s!"unsupported duration unit for '{field}': '{raw}' (expected h/m/s)")

def parseGoDurationToSec (field raw : String) : Except MigrateError Nat :=
  let t := trimStr raw
  if t.isEmpty || hasForbiddenControl t false then
    .error (.configError s!"invalid duration for '{field}': '{raw}'")
  else
    parseGoDurationLoop field raw (t.length + 1) t.toList 4 0

def translateCommandsSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let hasTest := entries.any (fun p => p.1 == "test" && !isEmptyOptionalStringYaml p.2)
    let hasVerify := entries.any (fun p => p.1 == "verify" && !isEmptyOptionalStringYaml p.2)
    if hasTest && hasVerify then
      return ← .error (.configError "conflicting keys 'commands.test' and 'commands.verify' cannot both be set")
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "prepare" | "verify" | "lint" | "format" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out k val
      | "test" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out "verify" val
          curAcc := curAcc.addRename "commands.test" "commands.verify"
            "renamed legacy commands.test to canonical commands.verify"
      | other =>
        return ← .error (.unsupportedConfigKey ("commands." ++ other)
          "unknown commands key refused fail-closed; supported keys are prepare, verify, lint, format")
    let ordered := ["prepare", "verify", "lint", "format"].filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (if ordered.isEmpty then none else some (.map ordered), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'commands'")

def translatePathInstructionItem (item : YamlValue) : Except MigrateError YamlValue := do
  match item with
  | .map entries =>
    let mut pathVal? : Option YamlValue := none
    let mut instrVal? : Option YamlValue := none
    for (k, val) in entries do
      match k with
      | "path" => pathVal? := some val
      | "instructions" => instrVal? := some val
      | "verify_fast_path" =>
        return ← .error (.unsupportedConfigKey "review.path_instructions[].verify_fast_path"
          "v1 per-path verify_fast_path is replaced by explicit verify.no_surface_fast_path (mode: exhaustive-deterministic, allow_paths, require_reason: true); configure verify.no_surface_fast_path explicitly rather than silently dropping a verification rule")
      | other =>
        return ← .error (.unsupportedConfigKey ("review.path_instructions[]." ++ other)
          "unknown path_instructions key refused fail-closed; supported keys are path and instructions")
    match pathVal?, instrVal? with
    | some p, some i => .ok (.map [("path", p), ("instructions", i)])
    | none, _ => .error (.configError "review.path_instructions entry missing required 'path'")
    | _, none => .error (.configError "review.path_instructions entry missing required 'instructions'")
  | _ => .error (.configError "expected YAML mapping in review.path_instructions")

def translateReviewSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "max_fix_rounds" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out "max_fix_rounds" val
      | "path_instructions" =>
        match val with
        | .null => pure ()
        | .seq items =>
          let translated ← mapExcept translatePathInstructionItem items
          if !translated.isEmpty then
            out := upsertMapEntry out "path_instructions" (.seq translated)
        | _ => return ← .error (.configError "expected YAML sequence for 'review.path_instructions'")
      | "agent_timeout" =>
        curAcc := curAcc.addRetired "review.agent_timeout"
          "step timeouts are configured via ~/.vandv/config.yaml heavy_work.default_timeout or heavy_steps.<step>.timeout"
      | "lenses" =>
        curAcc := curAcc.addRetired "review.lenses"
          "v1 review.lenses is retired; move targeted review guidance into review.path_instructions"
      | other =>
        return ← .error (.unsupportedConfigKey ("review." ++ other)
          "unknown review key refused fail-closed; supported keys are max_fix_rounds and path_instructions")
    let ordered := ["max_fix_rounds", "path_instructions"].filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (if ordered.isEmpty then none else some (.map ordered), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'review'")

def translateDocumentSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    for (k, val) in entries do
      match k with
      | "instructions" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out "instructions" val
      | other =>
        return ← .error (.unsupportedConfigKey ("document." ++ other)
          "unknown document key refused fail-closed; supported key is instructions")
    .ok (if out.isEmpty then none else some (.map out), acc)
  | _ => .error (.configError "expected YAML mapping for 'document'")

def translateTestsAsEvidenceSection (prefixKey : String) (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let hasDur := entries.any (fun p => p.1 == "list_timeout" && !isEmptyOptionalStringYaml p.2)
    let hasSec := entries.any (fun p => p.1 == "list_timeout_sec" && !isEmptyOptionalYaml p.2)
    if hasDur && hasSec then
      return ← .error (.configError s!"conflicting keys '{prefixKey}.list_timeout' and '{prefixKey}.list_timeout_sec'")
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "policy" | "list_command" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out k val
      | "list_timeout_sec" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out k val
      | "list_timeout" =>
        match val with
        | .null => pure ()
        | .str rawDur =>
          if !(trimStr rawDur).isEmpty then
            let sec ← parseGoDurationToSec (prefixKey ++ ".list_timeout") rawDur
            out := upsertMapEntry out "list_timeout_sec" (.int (Int.ofNat sec))
            curAcc := curAcc.addRename (prefixKey ++ ".list_timeout")
              "verify.tests_as_evidence.list_timeout_sec"
              s!"converted duration '{rawDur}' to {sec} seconds"
        | .int (Int.ofNat sec) =>
          out := upsertMapEntry out "list_timeout_sec" (.int (Int.ofNat sec))
          curAcc := curAcc.addRename (prefixKey ++ ".list_timeout")
            "verify.tests_as_evidence.list_timeout_sec"
            s!"renamed integer timeout to list_timeout_sec={sec}"
        | _ =>
          return ← .error (.configError s!"expected duration string or integer for '{prefixKey}.list_timeout'")
      | "list_reads_build_outputs" =>
        curAcc := curAcc.addRetired (prefixKey ++ ".list_reads_build_outputs")
          "v1 buildseed build_outputs is retired; run prerequisite setup in commands.prepare"
      | other =>
        return ← .error (.unsupportedConfigKey (prefixKey ++ "." ++ other)
          "unknown tests_as_evidence key refused fail-closed; supported keys are policy, list_command, list_timeout_sec")
    let ordered := ["policy", "list_command", "list_timeout_sec"].filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (if ordered.isEmpty then none else some (.map ordered), curAcc)
  | _ => .error (.configError s!"expected YAML mapping for '{prefixKey}'")

def isExplicitFalsyPolicyToken (s : String) : Bool :=
  match asciiLower (trimStr s) with
  | "false" | "no" | "off" | "0" | "disabled" | "never" => true
  | _ => false

def translateFastPathSection (srcSection : String) (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map fpEntries =>
    for (fk, _) in fpEntries do
      if !["mode", "allow_paths", "require_reason"].contains fk then
        return ← .error (.unsupportedConfigKey (srcSection ++ ".no_surface_fast_path." ++ fk)
          "unknown no_surface_fast_path key refused fail-closed")
    let modeLower : String :=
      match fpEntries.find? (fun p => p.1 == "mode") with
      | some (_, .str m) =>
        let tm := asciiLower (trimStr m)
        if tm.isEmpty then "off" else tm
      | _ => "off"
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (fk, fv) in fpEntries do
      match fk with
      | "mode" =>
        if !isEmptyOptionalStringYaml fv then
          out := upsertMapEntry out "mode" fv
      | "allow_paths" =>
        if !isEmptyOptionalYaml fv then
          out := upsertMapEntry out "allow_paths" fv
      | "require_reason" =>
        match fv with
        | .null => pure ()
        | .bool b =>
          if modeLower == "off" && !b then pure ()
          else out := upsertMapEntry out "require_reason" (.bool b)
        | .str raw =>
          let trimmed := trimStr raw
          if trimmed.isEmpty then
            if modeLower != "off" then
              return ← .error (.configError s!"{srcSection}.no_surface_fast_path.require_reason must not be empty under '{modeLower}' mode")
          else if isExplicitFalsyPolicyToken trimmed then
            if modeLower != "off" then
              out := upsertMapEntry out "require_reason" (.bool false)
            curAcc := curAcc.addRename (srcSection ++ ".no_surface_fast_path.require_reason")
              "verify.no_surface_fast_path.require_reason"
              s!"translated legacy falsy string '{trimmed}' to canonical boolean false"
          else
            out := upsertMapEntry out "require_reason" (.bool true)
            curAcc := curAcc.addRename (srcSection ++ ".no_surface_fast_path.require_reason")
              "verify.no_surface_fast_path.require_reason"
              "translated legacy string require_reason to canonical boolean true"
            curAcc := curAcc.addNote "verify.no_surface_fast_path.require_reason"
              s!"v2 verify.no_surface_fast_path.require_reason is boolean true; previous rationale text was: {trimmed}"
        | other =>
          out := upsertMapEntry out "require_reason" other
      | _ => pure ()
    let orderedFp := ["mode", "allow_paths", "require_reason"].filterMap fun fk =>
      (out.find? (fun p => p.1 == fk)).map fun p => (fk, p.2)
    .ok (if orderedFp.isEmpty then none else some (.map orderedFp), curAcc)
  | _ => .error (.configError s!"expected YAML mapping for '{srcSection}.no_surface_fast_path'")

def translateVerifySection (srcSection : String) (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "instructions" | "no_surface" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out k val
      | "max_fix_rounds" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out k val
      | "no_surface_fast_path" =>
        let (fp?, acc') ← translateFastPathSection srcSection val curAcc
        curAcc := acc'
        match fp? with
        | some fv => out := upsertMapEntry out "no_surface_fast_path" fv
        | none => pure ()
      | "open_claims" =>
        match val with
        | .null => pure ()
        | .str raw =>
          if !(trimStr raw).isEmpty then
            match asciiLower (trimStr raw) with
            | "report" =>
              out := upsertMapEntry out "open_claims" (.str "allow")
              curAcc := curAcc.addRename (srcSection ++ ".open_claims=report") "verify.open_claims=allow"
                "mapped legacy open_claims value 'report' to canonical 'allow'"
            | _ =>
              out := upsertMapEntry out "open_claims" val
        | _ =>
          out := upsertMapEntry out "open_claims" val
      | "allow_approve_over_failure" =>
        match val with
        | .null => pure ()
        | .bool b => out := upsertMapEntry out "allow_approve_over_failure" (.bool b)
        | .str raw =>
          let trimmed := trimStr raw
          let enabled := !trimmed.isEmpty && !isExplicitFalsyPolicyToken trimmed
          out := upsertMapEntry out "allow_approve_over_failure" (.bool enabled)
          curAcc := curAcc.addRename (srcSection ++ ".allow_approve_over_failure")
            "verify.allow_approve_over_failure"
            s!"translated legacy string value to canonical boolean {enabled}"
        | _ =>
          return ← .error (.configError s!"expected boolean or string for '{srcSection}.allow_approve_over_failure'")
      | "tests_as_evidence" =>
        let (tae?, acc') ← translateTestsAsEvidenceSection (srcSection ++ ".tests_as_evidence") val curAcc
        curAcc := acc'
        match tae? with
        | some tv => out := upsertMapEntry out "tests_as_evidence" tv
        | none => pure ()
      | "prepare" =>
        curAcc := curAcc.addRetired (srcSection ++ ".prepare")
          "move verification preparation into top-level commands.prepare"
      | "base_attribution" =>
        curAcc := curAcc.addRetired (srcSection ++ ".base_attribution")
          "v1 base_attribution is retired; vandv tracks per-Change attribution natively"
      | "evidence" =>
        curAcc := curAcc.addRetired (srcSection ++ ".evidence")
          "v1 verify/test evidence mode knob is retired; vandv enforces structured verification evidence"
      | other =>
        return ← .error (.unsupportedConfigKey (srcSection ++ "." ++ other)
          "unknown verify key refused fail-closed")
    let keyOrder :=
      ["instructions", "max_fix_rounds", "no_surface", "no_surface_fast_path",
       "open_claims", "allow_approve_over_failure", "tests_as_evidence"]
    let ordered := keyOrder.filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (if ordered.isEmpty then none else some (.map ordered), curAcc)
  | _ => .error (.configError s!"expected YAML mapping for '{srcSection}'")

def translateLintSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let hasOld := entries.any (fun p => p.1 == "covered_by_test")
    let hasNew := entries.any (fun p => p.1 == "covered_by_verify")
    if hasOld && hasNew then
      return ← .error (.configError "conflicting keys 'lint.covered_by_test' and 'lint.covered_by_verify'")
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "covered_by_verify" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out "covered_by_verify" val
      | "covered_by_test" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out "covered_by_verify" val
        curAcc := curAcc.addRename "lint.covered_by_test" "lint.covered_by_verify"
          "renamed legacy lint.covered_by_test to canonical lint.covered_by_verify"
      | other =>
        return ← .error (.unsupportedConfigKey ("lint." ++ other)
          "unknown lint key refused fail-closed; supported key is covered_by_verify")
    .ok (if out.isEmpty then none else some (.map out), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'lint'")

def translatePrSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "template" | "base_branch" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out k val
      | "publish_intent" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out k val
      | "appendix" =>
        match val with
        | .null => pure ()
        | .str raw =>
          let trimmed := trimStr raw
          if !trimmed.isEmpty then
            if asciiLower trimmed == "collapsed" then
              out := upsertMapEntry out "appendix" (.str "full")
              curAcc := curAcc.addRename "pr.appendix=collapsed" "pr.appendix=full"
                "translated legacy pr.appendix 'collapsed' to non-weakening canonical 'full'"
              curAcc := curAcc.addNote "pr.appendix"
                "v2 supports pr.appendix values 'full' or 'minimal'; set 'minimal' manually if you prefer a compact appendix"
            else
              out := upsertMapEntry out "appendix" val
        | _ =>
          out := upsertMapEntry out "appendix" val
      | "title_format" =>
        curAcc := curAcc.addRetired "pr.title_format"
          "v1 pr.title_format is retired; vandv derives PR titles from ChangeSet intent or --title"
      | other =>
        return ← .error (.unsupportedConfigKey ("pr." ++ other)
          "unknown pr key refused fail-closed; supported keys are template, base_branch, publish_intent, appendix")
    let ordered := ["template", "base_branch", "publish_intent", "appendix"].filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (if ordered.isEmpty then none else some (.map ordered), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'pr'")

def translateRebaseSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    for (k, val) in entries do
      match k with
      | "strategy" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out "strategy" val
      | other =>
        return ← .error (.unsupportedConfigKey ("rebase." ++ other)
          "unknown rebase key refused fail-closed; supported key is strategy")
    .ok (if out.isEmpty then none else some (.map out), acc)
  | _ => .error (.configError "expected YAML mapping for 'rebase'")

def translateAutoFixSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let hasOld := entries.any (fun p => p.1 == "test")
    let hasNew := entries.any (fun p => p.1 == "verify")
    if hasOld && hasNew then
      return ← .error (.configError "conflicting keys 'auto_fix.test' and 'auto_fix.verify'")
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "review" | "verify" | "lint" | "document" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out k val
      | "ci" =>
        curAcc := curAcc.addRetired "auto_fix.ci"
          "v1 auto_fix.ci is retired; blocking forge CI always parks fail-closed as forgeCIBlocking"
      | "test" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out "verify" val
        curAcc := curAcc.addRename "auto_fix.test" "auto_fix.verify"
          "renamed legacy auto_fix.test to canonical auto_fix.verify"
      | "rebase" =>
        curAcc := curAcc.addRetired "auto_fix.rebase"
          "v1 auto_fix.rebase is retired; rebase conflicts park cleanly for vandv sync/respond"
      | "gates" =>
        return ← .error (.unsupportedConfigKey "auto_fix.gates"
          "v1 custom gates and auto_fix.gates cannot be silently dropped; fold custom gate checks into commands.verify or commands.lint and configure auto_fix.verify/auto_fix.lint")
      | other =>
        return ← .error (.unsupportedConfigKey ("auto_fix." ++ other)
          "unknown auto_fix key refused fail-closed; supported keys are review, verify, lint, document")
    let ordered := ["review", "verify", "lint", "document"].filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (if ordered.isEmpty then none else some (.map ordered), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'auto_fix'")

def translateHeavyStepsSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let hasOld := entries.any (fun p => trimStr p.1 == "test")
    let hasNew := entries.any (fun p => trimStr p.1 == "verify")
    if hasOld && hasNew then
      return ← .error (.configError "conflicting keys 'heavy_steps.test' and 'heavy_steps.verify'")
    let mut out : List (String × YamlValue) := []
    let mut seenSteps : List String := []
    let mut curAcc := acc
    for (rawStep, val) in entries do
      let step := trimStr rawStep
      let targetStep :=
        if step == "test" then "verify" else step
      if seenSteps.contains targetStep then
        return ← .error (.configError s!"duplicate heavy_steps key '{targetStep}' after normalization")
      seenSteps := seenSteps ++ [targetStep]
      if step == "test" then
        curAcc := curAcc.addRename "heavy_steps.test" "heavy_steps.verify"
          "renamed legacy heavy_steps.test to canonical heavy_steps.verify"
      match val with
      | .map stepEntries =>
        for (sk, _) in stepEntries do
          if !["memory", "limit", "timeout"].contains sk then
            return ← .error (.unsupportedConfigKey ("heavy_steps." ++ step ++ "." ++ sk)
              "unknown heavy_steps field refused fail-closed; supported keys are memory, limit, timeout")
        let mut stepOut : List (String × YamlValue) := []
        for (sk, sv) in stepEntries do
          match sk with
          | "memory" | "limit" =>
            if !isEmptyOptionalYaml sv then
              stepOut := upsertMapEntry stepOut sk sv
          | "timeout" =>
            match sv with
            | .null => pure ()
            | .str rawDur =>
              let trimmed := trimStr rawDur
              if !trimmed.isEmpty then
                match parseDurationSec ("heavy_steps." ++ targetStep ++ ".timeout") trimmed with
                | .ok _ => stepOut := upsertMapEntry stepOut "timeout" (.str trimmed)
                | .error _ =>
                  let sec ← parseGoDurationToSec ("heavy_steps." ++ step ++ ".timeout") trimmed
                  stepOut := upsertMapEntry stepOut "timeout" (.str s!"{sec}s")
                  curAcc := curAcc.addRename ("heavy_steps." ++ step ++ ".timeout")
                    ("heavy_steps." ++ targetStep ++ ".timeout")
                    s!"normalized compound Go duration '{trimmed}' to canonical '{sec}s'"
            | other =>
              stepOut := upsertMapEntry stepOut "timeout" other
          | _ => pure ()
        let orderedStep := ["memory", "limit", "timeout"].filterMap fun sk =>
          (stepOut.find? (fun p => p.1 == sk)).map fun p => (sk, p.2)
        if orderedStep.isEmpty then
          return ← .error (.configError s!"heavy_steps.{step} is missing required 'memory' and 'limit' fields")
        out := out ++ [(targetStep, .map orderedStep)]
      | _ =>
        return ← .error (.configError s!"expected YAML mapping for 'heavy_steps.{step}'")
    .ok (if out.isEmpty then none else some (.map out), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'heavy_steps'")

def retiredTopLevelGuidance? (key : String) (val : YamlValue) : Option String :=
  if key == "build_outputs" then
    some "v1 build_outputs (buildseed) is retired; move build caching or artifact preparation into commands.prepare"
  else if key == "ci" then
    match val with
    | .map ciEntries =>
      if ciEntries.any (fun p => p.1 == "release_after_checks_pass") then
        some "ci.release_after_checks_pass and ci.* babysitting are retired because zero-daemon vandv always exits cleanly at checks-passed"
      else
        some "v1 ci.* polling/babysitting config is retired in zero-daemon vandv (exits cleanly at checks-passed; use no_ci: true only for 0-workflow repos)"
    | _ =>
      some "v1 ci.* polling/babysitting config is retired in zero-daemon vandv (exits cleanly at checks-passed)"
  else if key == "daemon" || strStartsWith key "daemon_" || key == "ipc" || strStartsWith key "ipc_" then
    some "v1 daemon/IPC settings are retired in zero-daemon vandv"
  else if key == "update" then
    some "v1 self-update settings are retired; manage pinned vandv release upgrades externally"
  else if key == "jev" then
    some "v1 jev settings are retired; structured verification runs natively in the verify step"
  else if key == "fv" then
    some "v1 fv.* metadata is retired; vandv computes FV metrics natively and configures churn via chronic_churn_threshold"
  else if key == "agent" || key == "providers" then
    some "v1 per-repo agent/providers settings are retired; configure harness/model globally in ~/.vandv/config.yaml"
  else if key == "commit" then
    some "v1 commit.* settings are retired; vandv manages repair commits with explicit actor attribution"
  else if key == "worktree" then
    some "v1 worktree.* settings are retired; vandv manages isolated gate worktrees automatically under VANDV_HOME"
  else
    none

def translateTopLevelEntry
    (k : String)
    (val : YamlValue)
    (out : List (String × YamlValue))
    (acc : ConfigTranslateAcc) : Except MigrateError (List (String × YamlValue) × ConfigTranslateAcc) := do
  match k with
  | "allow_repo_commands" | "disable_project_settings" | "no_ci"
  | "ignore_patterns" | "protected_paths" | "chronic_churn_threshold" =>
    if isEmptyOptionalYaml val then .ok (out, acc)
    else .ok (upsertMapEntry out k val, acc)
  | "commands" =>
    let (v?, acc') ← translateCommandsSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "commands" tv | none => out, acc')
  | "review" =>
    let (v?, acc') ← translateReviewSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "review" tv | none => out, acc')
  | "document" =>
    let (v?, acc') ← translateDocumentSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "document" tv | none => out, acc')
  | "verify" =>
    let (v?, acc') ← translateVerifySection "verify" val acc
    .ok (match v? with | some tv => upsertMapEntry out "verify" tv | none => out, acc')
  | "test" =>
    let acc1 := acc.addRename "test" "verify" "renamed legacy top-level test section to canonical verify"
    let (v?, acc') ← translateVerifySection "test" val acc1
    .ok (match v? with | some tv => upsertMapEntry out "verify" tv | none => out, acc')
  | "lint" =>
    let (v?, acc') ← translateLintSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "lint" tv | none => out, acc')
  | "pr" =>
    let (v?, acc') ← translatePrSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "pr" tv | none => out, acc')
  | "rebase" =>
    let (v?, acc') ← translateRebaseSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "rebase" tv | none => out, acc')
  | "auto_fix" =>
    let (v?, acc') ← translateAutoFixSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "auto_fix" tv | none => out, acc')
  | "heavy_steps" =>
    let (v?, acc') ← translateHeavyStepsSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "heavy_steps" tv | none => out, acc')
  | "gates" =>
    .error (.unsupportedConfigKey "gates"
      "v1 custom 'gates' enforce repo-specific checks and cannot be silently dropped; fold required commands into commands.verify or commands.lint")
  | other =>
    match retiredTopLevelGuidance? other val with
    | some guidance => .ok (out, acc.addRetired other guidance)
    | none =>
      .error (.unsupportedConfigKey other
        s!"unknown or security-sensitive top-level key '{other}' refused fail-closed; review whether it enforces policy constraints before mapping or removing")

def translateRepoConfigAst (doc : YamlValue) :
    Except MigrateError (List (String × YamlValue) × ConfigTranslateAcc) := do
  match doc with
  | .null => .ok ([], {})
  | .map entries =>
    let hasTest := entries.any (fun p => p.1 == "test")
    let hasVerify := entries.any (fun p => p.1 == "verify")
    if hasTest && hasVerify then
      return ← .error (.configError "conflicting top-level keys 'test' and 'verify' cannot both be set")
    let mut out : List (String × YamlValue) := []
    let mut acc : ConfigTranslateAcc := {}
    for (k, val) in entries do
      let (out', acc') ← translateTopLevelEntry k val out acc
      out := out'
      acc := acc'
    let hasCommands := out.any (fun p => p.1 == "commands")
    let allowsRepoCmds :=
      match out.find? (fun p => p.1 == "allow_repo_commands") with
      | some (_, .bool true) => true
      | _ => false
    if hasCommands && !allowsRepoCmds then
      acc := acc.addNote "allow_repo_commands"
        "commands.* are configured while allow_repo_commands is unset/false; vandv strips repo commands unless allow_repo_commands: true is explicitly opted in on the trusted default branch"
    let ordered := repoConfigAllowedTopKeys.filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (ordered, acc)
  | _ => .error (.configError "top-level config document must be a YAML mapping")

def globalConfigFileName : String := "config.yaml"

inductive ConfigMigrationKind where
  | repoConfig
  | globalConfig
  deriving @[expose] DecidableEq, @[expose] Repr

def retiredGlobalTopLevelGuidance? (key : String) (val : YamlValue) : Option String :=
  if key == "log_level" then
    some "retired global key 'log_level' is removed in vandv; no runtime log-level framework exists"
  else if key == "auto_fix" then
    some "retired global key 'auto_fix' is removed in vandv; configure auto_fix.{review,verify,lint,document} in trusted default-branch .vandv.yaml instead"
  else if key == "review" then
    some "retired global key 'review' is removed in vandv; configure review.max_fix_rounds in trusted default-branch .vandv.yaml instead"
  else if key == "verify" then
    some "retired global key 'verify' is removed in vandv; configure verify.max_fix_rounds in trusted default-branch .vandv.yaml instead"
  else if key == "rebase" then
    some "retired global key 'rebase' is removed in vandv; configure rebase.strategy in trusted default-branch .vandv.yaml instead"
  else if key == "daemon" || strStartsWith key "daemon_" || key == "ipc" || strStartsWith key "ipc_" then
    some "v1 daemon/IPC settings are retired in zero-daemon vandv"
  else if key == "jev" then
    some "v1 jev settings are retired; structured verification runs natively in the verify step"
  else if key == "ci" then
    match val with
    | .map ciEntries =>
      if ciEntries.any (fun p => p.1 == "release_after_checks_pass") then
        some "ci.release_after_checks_pass and ci.* babysitting are retired because zero-daemon vandv always exits cleanly at checks-passed"
      else
        some "v1 ci.* global configuration is retired in zero-daemon vandv"
    | _ =>
      some "v1 ci.* global configuration is retired in zero-daemon vandv"
  else if key == "test" then
    some "v1 global 'test' configuration is retired; configure 'verify' in trusted default-branch .vandv.yaml"
  else if key == "build_outputs" || key == "update" || key == "eval" ||
          key == "quota_routing" || key == "acpx_path" || key == "acp_registry_overrides" ||
          key == "forgejo_axi_path" || key == "forge_profiles" || key == "provider_plugins" ||
          key == "gate_reconcile_interval" || key == "gate_reconcile_timeout" || key == "ci_timeout" then
    some s!"v1 global key '{key}' is retired in vandv"
  else
    none

def translateGlobalAgentConfigSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map acEntries =>
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in acEntries do
      match k with
      | "antigravity" =>
        match val with
        | .null => pure ()
        | .map agEntries =>
          let mut agOut : List (String × YamlValue) := []
          for (ak, av) in agEntries do
            match ak with
            | "model" | "effort" =>
              if !isEmptyOptionalStringYaml av then
                agOut := upsertMapEntry agOut ak av
            | "quota_provider" =>
              curAcc := curAcc.addRetired "agent_config.antigravity.quota_provider"
                "v1 agent_config.antigravity.quota_provider is retired in vandv"
            | other =>
              return ← .error (.unsupportedConfigKey ("agent_config.antigravity." ++ other)
                "unknown agent_config.antigravity key refused fail-closed; supported keys are model and effort")
          let orderedAg := ["model", "effort"].filterMap fun fk =>
            (agOut.find? (fun p => p.1 == fk)).map fun p => (fk, p.2)
          if !orderedAg.isEmpty then
            out := upsertMapEntry out "antigravity" (.map orderedAg)
        | _ =>
          return ← .error (.configError "expected YAML mapping for 'agent_config.antigravity'")
      | other =>
        return ← .error (.unsupportedConfigKey ("agent_config." ++ other)
          "unknown agent_config key refused fail-closed; supported key is antigravity")
    .ok (if out.isEmpty then none else some (.map out), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'agent_config'")

def translateGlobalPathOverrideSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    for (k, val) in entries do
      match k with
      | "antigravity" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out k val
      | other =>
        return ← .error (.unsupportedConfigKey ("agent_path_override." ++ other)
          "unknown agent_path_override key refused fail-closed; supported key is antigravity")
    .ok (if out.isEmpty then none else some (.map out), acc)
  | _ => .error (.configError "expected YAML mapping for 'agent_path_override'")

def translateGlobalArgsOverrideSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    for (k, val) in entries do
      match k with
      | "antigravity" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out k val
      | other =>
        return ← .error (.unsupportedConfigKey ("agent_args_override." ++ other)
          "unknown agent_args_override key refused fail-closed; supported key is antigravity")
    .ok (if out.isEmpty then none else some (.map out), acc)
  | _ => .error (.configError "expected YAML mapping for 'agent_args_override'")

def translateGlobalIntentSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "publish_intent" =>
        if !isEmptyOptionalYaml val then
          out := upsertMapEntry out k val
      | "enabled" | "threshold" | "slack_days" | "disabled_readers" =>
        curAcc := curAcc.addRetired ("intent." ++ k)
          s!"retired transcript-intent key 'intent.{k}' is removed in vandv; only 'intent.publish_intent' is supported"
      | other =>
        return ← .error (.unsupportedConfigKey ("intent." ++ other)
          "unknown intent key refused fail-closed; supported key is publish_intent")
    .ok (if out.isEmpty then none else some (.map out), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'intent'")

def translateGlobalHeavyWorkSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    let mut curAcc := acc
    for (k, val) in entries do
      match k with
      | "memory_reserve" =>
        if !isEmptyOptionalStringYaml val then
          out := upsertMapEntry out k val
      | "default_timeout" =>
        match val with
        | .null => pure ()
        | .str rawDur =>
          let trimmed := trimStr rawDur
          if !trimmed.isEmpty then
            match parseDurationSec "heavy_work.default_timeout" trimmed with
            | .ok _ => out := upsertMapEntry out "default_timeout" (.str trimmed)
            | .error _ =>
              let sec ← parseGoDurationToSec "heavy_work.default_timeout" trimmed
              out := upsertMapEntry out "default_timeout" (.str s!"{sec}s")
              curAcc := curAcc.addRename "heavy_work.default_timeout" "heavy_work.default_timeout"
                s!"normalized compound Go duration '{trimmed}' to canonical '{sec}s'"
        | other =>
          out := upsertMapEntry out "default_timeout" other
      | other =>
        return ← .error (.unsupportedConfigKey ("heavy_work." ++ other)
          "unknown heavy_work key refused fail-closed; supported keys are memory_reserve and default_timeout")
    let ordered := ["memory_reserve", "default_timeout"].filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (if ordered.isEmpty then none else some (.map ordered), curAcc)
  | _ => .error (.configError "expected YAML mapping for 'heavy_work'")

def translateGlobalProvidersSection (v : YamlValue) (acc : ConfigTranslateAcc) :
    Except MigrateError (Option YamlValue × ConfigTranslateAcc) := do
  match v with
  | .null => .ok (none, acc)
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    for (k, val) in entries do
      match k with
      | "github" =>
        match val with
        | .null => pure ()
        | .map ghEntries =>
          let mut ghOut : List (String × YamlValue) := []
          for (gk, gv) in ghEntries do
            match gk with
            | "draft_pull_requests" =>
              if !isEmptyOptionalYaml gv then
                ghOut := upsertMapEntry ghOut gk gv
            | other =>
              return ← .error (.unsupportedConfigKey ("providers.github." ++ other)
                "unknown providers.github key refused fail-closed; supported key is draft_pull_requests")
          if !ghOut.isEmpty then
            out := upsertMapEntry out "github" (.map ghOut)
        | _ =>
          return ← .error (.configError "expected YAML mapping for 'providers.github'")
      | other =>
        return ← .error (.unsupportedConfigKey ("providers." ++ other)
          "unknown providers key refused fail-closed; supported key is github")
    .ok (if out.isEmpty then none else some (.map out), acc)
  | _ => .error (.configError "expected YAML mapping for 'providers'")

def translateGlobalTopLevelEntry
    (k : String)
    (val : YamlValue)
    (out : List (String × YamlValue))
    (acc : ConfigTranslateAcc) : Except MigrateError (List (String × YamlValue) × ConfigTranslateAcc) := do
  match k with
  | "agent" =>
    if isEmptyOptionalStringYaml val then .ok (out, acc)
    else .ok (upsertMapEntry out k val, acc)
  | "agent_config" =>
    let (v?, acc') ← translateGlobalAgentConfigSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "agent_config" tv | none => out, acc')
  | "agent_path_override" =>
    let (v?, acc') ← translateGlobalPathOverrideSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "agent_path_override" tv | none => out, acc')
  | "agent_args_override" =>
    let (v?, acc') ← translateGlobalArgsOverrideSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "agent_args_override" tv | none => out, acc')
  | "intent" =>
    let (v?, acc') ← translateGlobalIntentSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "intent" tv | none => out, acc')
  | "heavy_work" =>
    let (v?, acc') ← translateGlobalHeavyWorkSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "heavy_work" tv | none => out, acc')
  | "providers" =>
    let (v?, acc') ← translateGlobalProvidersSection val acc
    .ok (match v? with | some tv => upsertMapEntry out "providers" tv | none => out, acc')
  | other =>
    match retiredGlobalTopLevelGuidance? other val with
    | some guidance => .ok (out, acc.addRetired other guidance)
    | none =>
      .error (.unsupportedConfigKey other
        s!"unknown global config key '{other}' refused fail-closed")

def translateGlobalConfigAst (doc : YamlValue) :
    Except MigrateError (List (String × YamlValue) × ConfigTranslateAcc) := do
  match doc with
  | .null => .ok ([], {})
  | .map entries =>
    let mut out : List (String × YamlValue) := []
    let mut acc : ConfigTranslateAcc := {}
    for (k, val) in entries do
      let (out', acc') ← translateGlobalTopLevelEntry k val out acc
      out := out'
      acc := acc'
    let ordered := globalConfigAllowedTopKeys.filterMap fun key =>
      (out.find? (fun p => p.1 == key)).map fun p => (key, p.2)
    .ok (ordered, acc)
  | _ => .error (.configError "top-level global config document must be a YAML mapping")

def yamlEscapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | other =>
    if other.toNat < 32 || other.toNat == 127 then
      let hexHi := Locks.hexDigitChar ((other.toNat / 16).toUInt32)
      let hexLo := Locks.hexDigitChar ((other.toNat % 16).toUInt32)
      String.ofList ['\\', 'x', hexHi, hexLo]
    else
      String.singleton other

def renderYamlDoubleQuoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map yamlEscapeChar) ++ "\""

def yamlPlainScalarSafe (s : String) : Bool :=
  if s.isEmpty || s == "null" || s == "~" || s == "true" || s == "false" || s == "..." then
    false
  else if s.startsWith "... " then
    false
  else if parseYamlPlainInt? s.toList |>.isSome then
    false
  else
    match s.toList with
    | [] => false
    | first :: _ =>
      if first == ' ' || first == '\t' || first == '-' || first == '?' || first == ':' ||
         first == '&' || first == '*' || first == '!' || first == '%' || first == '#' ||
         first == '"' || first == '\'' || first == '|' || first == '>' ||
         isYamlFlowChar first then
        false
      else
        match s.toList.reverse with
        | ' ' :: _ | '\t' :: _ | ':' :: _ => false
        | _ =>
          !(s.toList.any fun c =>
            c == '\n' || c == '\r' || c == '\t' || c.toNat < 32 || c.toNat == 127 ||
            isYamlFlowChar c || c == '#' || c == '"') &&
          (s.splitOn ": ").length == 1

def renderYamlSingleLineString (s : String) : String :=
  if yamlPlainScalarSafe s then s else renderYamlDoubleQuoted s

def canUseYamlBlockLiteral (s : String) : Bool :=
  s.toList.contains '\n' &&
  !(s.toList.any fun c => c == '\r' || c == '\t' || (c.toNat < 32 && c != '\n') || c.toNat == 127) &&
  !s.endsWith "\n\n" &&
  let body := if s.endsWith "\n" then String.ofList (s.toList.take (s.length - 1)) else s
  let lines := body.splitOn "\n"
  match lines.find? (fun ln => !ln.isEmpty) with
  | some firstNonEmpty => !firstNonEmpty.startsWith " "
  | none => false

def renderYamlBlockLiteralLines (indent : Nat) (s : String) : List String :=
  let hasTrailingNl := s.endsWith "\n"
  let header := if hasTrailingNl then "|" else "|-"
  let body := if hasTrailingNl then String.ofList (s.toList.take (s.length - 1)) else s
  let pad := String.ofList (List.replicate indent ' ')
  header :: (body.splitOn "\n").map fun ln => if ln.isEmpty then "" else pad ++ ln

def renderYamlKey (k : String) : String :=
  if yamlPlainScalarSafe k then k else renderYamlDoubleQuoted k

def yamlIndent (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

def renderYamlScalarInline : YamlValue → Option String
  | .null => some "null"
  | .bool true => some "true"
  | .bool false => some "false"
  | .int n => some (toString n)
  | .str s => if canUseYamlBlockLiteral s then none else some (renderYamlSingleLineString s)
  | .seq _ | .map _ => none

def renderYamlValueLines (indent : Nat) : Nat → YamlValue → List String
  | 0, _ => []
  | fuel + 1, .map entries =>
    entries.flatMap fun (k, v) =>
      let prefixStr := yamlIndent indent ++ renderYamlKey k ++ ":"
      match renderYamlScalarInline v with
      | some sc => [prefixStr ++ " " ++ sc]
      | none =>
        match v with
        | .str s =>
          match renderYamlBlockLiteralLines (indent + 2) s with
          | hdr :: bodyLines => (prefixStr ++ " " ++ hdr) :: bodyLines
          | [] => [prefixStr ++ " " ++ renderYamlDoubleQuoted s]
        | .seq items =>
          prefixStr :: renderYamlValueLines (indent + 2) fuel (.seq items)
        | .map sub =>
          prefixStr :: renderYamlValueLines (indent + 2) fuel (.map sub)
        | _ => [prefixStr]
  | fuel + 1, .seq items =>
    items.flatMap fun it =>
      match renderYamlScalarInline it with
      | some sc => [yamlIndent indent ++ "- " ++ sc]
      | none =>
        match it with
        | .str s =>
          match renderYamlBlockLiteralLines (indent + 2) s with
          | hdr :: bodyLines => (yamlIndent indent ++ "- " ++ hdr) :: bodyLines
          | [] => [yamlIndent indent ++ "- " ++ renderYamlDoubleQuoted s]
        | .map sub =>
          match renderYamlValueLines (indent + 2) fuel (.map sub) with
          | [] => []
          | first :: rest =>
            let stripped := (first.dropPrefix (yamlIndent (indent + 2))).toString
            (yamlIndent indent ++ "- " ++ stripped) :: rest
        | .seq sub =>
          (yamlIndent indent ++ "-") :: renderYamlValueLines (indent + 2) fuel (.seq sub)
        | _ => []
  | _, other =>
    match renderYamlScalarInline other with
    | some sc => [yamlIndent indent ++ sc]
    | none => []

def renderCanonicalYaml (entries : List (String × YamlValue)) : String :=
  if entries.isEmpty then
    ""
  else
    String.intercalate "\n" (renderYamlValueLines 0 16 (.map entries)) ++ "\n"

def validateOptionalLocalPrTemplate (baseDir : String) (entries : List (String × YamlValue)) :
    IO (Except MigrateError Bool) := do
  match yamlFindEntry entries "pr" with
  | some (.map prEntries) =>
    match yamlFindEntry prEntries "template" with
    | some (.str rawTpl) =>
      let tpl := trimStr rawTpl
      if !isValidRepoBlobPath tpl then
        return .error (.configError s!"invalid pr.template path '{rawTpl}'")
      let fullPath := joinPath baseDir tpl
      match ← lstatPath fullPath with
      | .error .notFound => return .ok true
      | .error e => return .error (.posix e)
      | .ok st =>
        if st.kind == .symlink then
          return .error (.configError s!"pr.template '{tpl}' must not be a symlink")
        else if st.kind != .file then
          return .error (.configError s!"pr.template '{tpl}' must be a regular file")
        else
          match ← resolveConfined baseDir fullPath with
          | .error e => return .error (.posix e)
          | .ok _ => return .ok true
    | _ => return .ok false
  | _ => return .ok false

def validateCanonicalConfigYaml (baseDir : String) (canonicalYaml : String) :
    IO (Except MigrateError PolicyDigest) := do
  let reparsed ← match parseYaml canonicalYaml with
    | .ok doc => pure doc
    | .error err =>
      return .error (.configError s!"generated .vandv.yaml failed VandVCore.parseYaml: {err.format}")
  let entries :=
    match reparsed with
    | .map es => es
    | _ => []
  let prTplOk ← match ← validateOptionalLocalPrTemplate baseDir entries with
    | .ok b => pure b
    | .error e => return .error e
  let repoId ← match RepoId.parse "local/migrate-config-check" with
    | .ok r => pure r
    | .error e => return .error (.configError (reprStr e))
  let commitSha ← match CommitSha.parse "1111111111111111111111111111111111111111" with
    | .ok s => pure s
    | .error e => return .error (.configError (reprStr e))
  let digest ← match PolicyDigest.parse (Locks.sha256Hex canonicalYaml) with
    | .ok d => pure d
    | .error e => return .error (.configError (reprStr e))
  let ctx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo := repoId
      trustedDefaultBranch := "main"
      trustedCommitSha := commitSha
      configDigest := digest
      prTemplateRegularBlob := prTplOk }
  match decodeRepoConfigYaml ctx (.content canonicalYaml) with
  | .ok _ => return .ok digest
  | .error err =>
    return .error (.configError s!"generated .vandv.yaml rejected by VandVCore.decodeRepoConfigYaml: {reprStr err}")

def validateCanonicalGlobalConfigYaml (canonicalYaml : String) :
    IO (Except MigrateError PolicyDigest) := do
  match parseYaml canonicalYaml with
  | .error err =>
    return .error (.configError s!"generated config.yaml failed VandVCore.parseYaml: {err.format}")
  | .ok _ =>
    let digest ← match PolicyDigest.parse (Locks.sha256Hex canonicalYaml) with
      | .ok d => pure d
      | .error e => return .error (.configError (reprStr e))
    match decodeGlobalConfigYaml (.content canonicalYaml) with
    | .ok _ => return .ok digest
    | .error err =>
      return .error (.configError s!"generated config.yaml rejected by VandVCore.decodeGlobalConfigYaml: {reprStr err}")

def validateSafeConfigInputPath (rawPath : String) : Except MigrateError String :=
  let t := trimStr rawPath
  if t.isEmpty || t.toList.contains (Char.ofNat 0) || hasForbiddenControl t false then
    .error (.invalidPath s!"unsafe --from path '{rawPath}'")
  else if (t.splitOn "/").contains ".." then
    .error (.invalidPath s!"path traversal '..' refused in --from '{rawPath}'")
  else
    let stripped := Git.stripTrailingSlashes t
    if stripped.isEmpty then .ok "/" else .ok stripped

def pathBaseName (p : String) : String :=
  let clean := Git.stripTrailingSlashes p
  match (clean.splitOn "/").reverse with
  | b :: _ => b
  | [] => clean

def resolveConfigSourceAndTarget (rawFrom : String) :
    IO (Except MigrateError (ConfigMigrationKind × String × String × String × Bool)) := do
  let cleanFrom ← match validateSafeConfigInputPath rawFrom with
    | .ok p => pure p
    | .error e => return .error e
  match ← lstatPath cleanFrom with
  | .error .notFound => return .error (.invalidPath s!"source path not found: '{cleanFrom}'")
  | .error e => return .error (.posix e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posix .symlinkRefused)
    else if st.kind == .dir then
      let resolvedDir ← match ← resolveConfined cleanFrom cleanFrom with
        | .ok d => pure d
        | .error e => return .error (.posix e)
      let legacyPath := joinPath resolvedDir ".no-mistakes.yaml"
      let canonPath := joinPath resolvedDir repoConfigFileName
      let globalPath := joinPath resolvedDir globalConfigFileName
      match ← lstatPath legacyPath with
      | .ok lst =>
        if lst.kind == .symlink then return .error (.posix .symlinkRefused)
        else if lst.kind != .file then return .error (.posix .modeMismatch)
        else
          let confinedLegacy ← match ← resolveConfined resolvedDir legacyPath with
            | .ok p => pure p
            | .error e => return .error (.posix e)
          return .ok (.repoConfig, confinedLegacy, resolvedDir, canonPath, false)
      | .error .notFound =>
        match ← lstatPath canonPath with
        | .ok cst =>
          if cst.kind == .symlink then return .error (.posix .symlinkRefused)
          else if cst.kind != .file then return .error (.posix .modeMismatch)
          else
            let confinedCanon ← match ← resolveConfined resolvedDir canonPath with
              | .ok p => pure p
              | .error e => return .error (.posix e)
            return .ok (.repoConfig, confinedCanon, resolvedDir, canonPath, true)
        | .error .notFound =>
          match ← lstatPath globalPath with
          | .ok gst =>
            if gst.kind == .symlink then return .error (.posix .symlinkRefused)
            else if gst.kind != .file then return .error (.posix .modeMismatch)
            else
              let confinedGlobal ← match ← resolveConfined resolvedDir globalPath with
                | .ok p => pure p
                | .error e => return .error (.posix e)
              return .ok (.globalConfig, confinedGlobal, resolvedDir, globalPath, true)
          | .error .notFound =>
            return .error (.invalidPath s!"neither .no-mistakes.yaml, .vandv.yaml, nor config.yaml found in '{resolvedDir}'")
          | .error e => return .error (.posix e)
        | .error e => return .error (.posix e)
      | .error e => return .error (.posix e)
    else if st.kind == .file then
      let parent := parentDirOf cleanFrom
      match ← lstatPath parent with
      | .error e => return .error (.posix e)
      | .ok pst =>
        if pst.kind == .symlink then return .error (.posix .symlinkRefused)
        else if pst.kind != .dir then return .error (.posix .modeMismatch)
        else
          let resolvedParent ← match ← resolveConfined parent parent with
            | .ok d => pure d
            | .error e => return .error (.posix e)
          let confinedSrc ← match ← resolveConfined resolvedParent cleanFrom with
            | .ok p => pure p
            | .error e => return .error (.posix e)
          if pathBaseName confinedSrc == globalConfigFileName then
            let targetPath := joinPath resolvedParent globalConfigFileName
            return .ok (.globalConfig, confinedSrc, resolvedParent, targetPath, confinedSrc == targetPath)
          else
            let targetPath := joinPath resolvedParent repoConfigFileName
            let wasCanonical := confinedSrc == targetPath
            return .ok (.repoConfig, confinedSrc, resolvedParent, targetPath, wasCanonical)
    else
      return .error (.posix .modeMismatch)

def writeConfigAtomic0600 (baseDir targetPath content : String) :
    IO (Except MigrateError (Bool × Bool)) := do
  match ← lstatPath targetPath with
  | .error .notFound => pure ()
  | .error e => return .error (.posix e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posix .symlinkRefused)
    else if st.kind != .file then
      return .error (.posix .modeMismatch)
    else
      match ← Git.readUtf8FileNoFollowBounded targetPath maxConfigFileBytes with
      | .error e => return .error (.ioError s!"cannot read existing target '{targetPath}': {reprStr e}")
      | .ok existing =>
        if existing == content && (st.mode &&& 0o777) == 0o600 then
          return .ok (false, true)
  let pid ← getPid
  let rnd ← IO.rand 0 0xFFFFFF
  let tmpPath := joinPath baseDir s!".config.yaml.migrate.{pid}.{rnd}.tmp"
  match ← writeTempFile0600Verified MigrateError.ioError tmpPath content.toUTF8 with
  | .error e => return .error e
  | .ok () =>
    let renRes : Except MigrateError Unit ←
      try
        IO.FS.rename (System.FilePath.mk tmpPath) (System.FilePath.mk targetPath)
        pure (.ok ())
      catch e =>
        pure (.error (.ioError s!"atomic rename to '{targetPath}' failed: {e}"))
    match renRes with
    | .error err =>
      removeFileBestEffort tmpPath
      return .error err
    | .ok () =>
      match ← fsyncDir baseDir with
      | .error e => return .error (.posix e)
      | .ok () => return .ok (true, false)

def writeConfigAtomic0644 (baseDir targetPath content : String) :
    IO (Except MigrateError (Bool × Bool)) := do
  match ← lstatPath targetPath with
  | .error .notFound => pure ()
  | .error e => return .error (.posix e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posix .symlinkRefused)
    else if st.kind != .file then
      return .error (.posix .modeMismatch)
    else
      match ← Git.readUtf8FileNoFollowBounded targetPath maxConfigFileBytes with
      | .error e => return .error (.ioError s!"cannot read existing target '{targetPath}': {reprStr e}")
      | .ok existing =>
        if existing == content then
          return .ok (false, true)
  let pid ← getPid
  let rnd ← IO.rand 0 0xFFFFFF
  let tmpPath := joinPath baseDir s!".vandv.yaml.migrate.{pid}.{rnd}.tmp"
  match ← writeTempFile0600Verified MigrateError.ioError tmpPath content.toUTF8 with
  | .error e => return .error e
  | .ok () =>
    let modeRes : Except MigrateError Unit ←
      try
        IO.setAccessRights (System.FilePath.mk tmpPath)
          { user := { read := true, write := true }
            group := { read := true }
            other := { read := true } }
        pure (.ok ())
      catch e =>
        pure (.error (.ioError s!"cannot set permissions on '{tmpPath}': {e}"))
    match modeRes with
    | .error err =>
      removeFileBestEffort tmpPath
      return .error err
    | .ok () =>
      let renRes : Except MigrateError Unit ←
        try
          IO.FS.rename (System.FilePath.mk tmpPath) (System.FilePath.mk targetPath)
          pure (.ok ())
        catch e =>
          pure (.error (.ioError s!"atomic rename to '{targetPath}' failed: {e}"))
      match renRes with
      | .error err =>
        removeFileBestEffort tmpPath
        return .error err
      | .ok () =>
        match ← fsyncDir baseDir with
        | .error e => return .error (.posix e)
        | .ok () => return .ok (true, false)

structure MigrateConfigRequest where
  fromPath : String
  write : Bool := false
  deriving @[expose] DecidableEq, @[expose] Repr

structure MigrateConfigReceipt where
  sourcePath : String
  targetPath : String
  sourceWasCanonical : Bool
  written : Bool
  alreadyCanonical : Bool
  canonicalYaml : String
  policyDigest : PolicyDigest
  renames : List ConfigChangeEntry
  retired : List ConfigGuidanceEntry
  notes : List ConfigGuidanceEntry
  deriving @[expose] DecidableEq, @[expose] Repr

def runMigrateConfig (req : MigrateConfigRequest) :
    IO (Except MigrateError MigrateConfigReceipt) := do
  let (kind, sourcePath, baseDir, targetPath, sourceWasCanonical) ←
    match ← resolveConfigSourceAndTarget req.fromPath with
    | .ok quint => pure quint
    | .error e => return .error e
  let rawContent ← match ← Git.readUtf8FileNoFollowBounded sourcePath maxConfigFileBytes with
    | .ok txt => pure txt
    | .error e => return .error (.ioError s!"cannot read config '{sourcePath}': {reprStr e}")
  let parsed ← match parseYaml rawContent with
    | .ok doc => pure doc
    | .error err => return .error (.configError s!"YAML parse error in '{sourcePath}': {err.format}")
  let (canonEntries, acc) ←
    match kind with
    | .repoConfig =>
      match translateRepoConfigAst parsed with
      | .ok pair => pure pair
      | .error e => return .error e
    | .globalConfig =>
      match translateGlobalConfigAst parsed with
      | .ok pair => pure pair
      | .error e => return .error e
  let canonicalYaml := renderCanonicalYaml canonEntries
  let digest ←
    match kind with
    | .repoConfig =>
      match ← validateCanonicalConfigYaml baseDir canonicalYaml with
      | .ok d => pure d
      | .error e => return .error e
    | .globalConfig =>
      match ← validateCanonicalGlobalConfigYaml canonicalYaml with
      | .ok d => pure d
      | .error e => return .error e
  let (written, alreadyCanonical) ←
    if req.write then
      match kind with
      | .repoConfig =>
        match ← writeConfigAtomic0644 baseDir targetPath canonicalYaml with
        | .ok pair => pure pair
        | .error e => return .error e
      | .globalConfig =>
        match ← writeConfigAtomic0600 baseDir targetPath canonicalYaml with
        | .ok pair => pure pair
        | .error e => return .error e
    else
      pure (false, sourceWasCanonical && rawContent == canonicalYaml)
  return .ok
    { sourcePath
      targetPath
      sourceWasCanonical
      written
      alreadyCanonical
      canonicalYaml
      policyDigest := digest
      renames := acc.renames
      retired := acc.retired
      notes := acc.notes }

def encodeConfigChangeEntry (e : ConfigChangeEntry) : JsonValue :=
  .obj
    [ ("from", .str e.fromKey)
    , ("to", .str e.toKey)
    , ("detail", .str e.detail) ]

def encodeConfigGuidanceEntry (e : ConfigGuidanceEntry) : JsonValue :=
  .obj
    [ ("key", .str e.key)
    , ("category", .str e.category)
    , ("guidance", .str e.guidance) ]

def encodeMigrateConfigReceipt (r : MigrateConfigReceipt) : JsonValue :=
  .obj
    [ ("ok", .bool true)
    , ("command", .str "migrate config")
    , ("source_path", .str r.sourcePath)
    , ("target_path", .str r.targetPath)
    , ("source_was_canonical", .bool r.sourceWasCanonical)
    , ("written", .bool r.written)
    , ("already_canonical", .bool r.alreadyCanonical)
    , ("policy_digest", .str r.policyDigest.value)
    , ("renames", .arr (r.renames.map encodeConfigChangeEntry))
    , ("retired", .arr (r.retired.map encodeConfigGuidanceEntry))
    , ("notes", .arr (r.notes.map encodeConfigGuidanceEntry))
    , ("canonical_yaml", .str r.canonicalYaml) ]

end VandVShell.Migrate
