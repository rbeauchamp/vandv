module

public import VandVShell.Posix
public import VandVShell.Store.Codec
public import VandVFFI.Sqlite

open VandVCore
open VandVShell.Posix
open VandVShell.Store.Codec

public section

namespace VandVShell.Store

def defaultDbFileName : String := "state.sqlite3"
def defaultSnapshotInterval : Nat := 16
def defaultMaxSnapshotsPerRepo : Nat := 4

structure StoreConfig where
  snapshotInterval : Nat := defaultSnapshotInterval
  maxSnapshotsPerRepo : Nat := defaultMaxSnapshotsPerRepo
  deriving @[expose] DecidableEq, @[expose] Repr

inductive StoreError where
  | notFound
  | posix (err : PosixError)
  | sqlite (code : UInt32) (subCode : UInt32) (detail : String)
  | busy (detail : String)
  | constraint (detail : String)
  | pragmaFailed (detail : String)
  | closed
  | invalidArg (detail : String)
  | codec (err : DecodeError)
  | rehydration (err : RehydrationError)
  | schemaMismatch (detail : String)
  | faultInjected (detail : String)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive SqlParam where
  | null
  | int (v : Int64)
  | text (s : String)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive SqlCell where
  | null
  | int (v : Int64)
  | text (s : String)
  deriving @[expose] DecidableEq, @[expose] Repr

structure StoreHandle where
  private mk ::
  db : VandVFFI.Sqlite.DbHandle
  vandvHome : String
  dbPath : String
  config : StoreConfig

structure ReadOnlyStore where
  private mk ::
  db : VandVFFI.Sqlite.DbHandle
  vandvHome : String
  dbPath : String

structure PersistedFVSummary where
  updatedSeqNo : Nat
  computedAtMs : Nat
  lifetime : FVMetricsView
  rolling : Option RollingFVMetricsView
  deriving @[expose] DecidableEq, @[expose] Repr

structure NonTerminalRunRow where
  repo : RepoId
  runId : RunId
  branchName : String
  deriving @[expose] DecidableEq, @[expose] Repr

def isSafeRelFileName (name : String) : Bool :=
  !name.isEmpty &&
  name != "." &&
  name != ".." &&
  !name.toList.contains '/' &&
  !name.toList.contains '\\' &&
  !name.toList.contains (Char.ofNat 0) &&
  !hasForbiddenControl name false

def joinPath (dir name : String) : String :=
  if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

def decodeFfiStatus (packed : UInt64) (detail : String) : Except StoreError Unit :=
  let code : UInt32 := (packed >>> 32).toUInt32
  let sub : UInt32 := packed.toUInt32
  match code with
  | 0 => .ok ()
  | 1 => .error .notFound
  | 2 => .error (.posix .symlinkRefused)
  | 3 => .error (.posix .modeMismatch)
  | 4 => .error (.busy detail)
  | 5 => .error (.constraint detail)
  | 6 => .error (.pragmaFailed detail)
  | 7 => .error .closed
  | 8 => .error (.invalidArg detail)
  | 10 => .error (.posix (.osError sub))
  | _ => .error (.sqlite code sub detail)

def sqlNat (n : Nat) : SqlParam :=
  .int (Int64.ofInt (Int.ofNat n))

def sqlBool (b : Bool) : SqlParam :=
  .int (if b then 1 else 0)

def sqlOptStr : Option String → SqlParam
  | none => .null
  | some s => .text s

def sqlOptNat : Option Nat → SqlParam
  | none => .null
  | some n => sqlNat n

def packParams (params : Array SqlParam) : Array UInt64 × Array UInt64 × Array String := Id.run do
  let mut ks : Array UInt64 := Array.mkEmpty params.size
  let mut is : Array UInt64 := Array.mkEmpty params.size
  let mut ts : Array String := Array.mkEmpty params.size
  for p in params do
    match p with
    | .null =>
      ks := ks.push 0
      is := is.push 0
      ts := ts.push ""
    | .int v =>
      ks := ks.push 1
      is := is.push (UInt64.ofBitVec v.toBitVec)
      ts := ts.push ""
    | .text s =>
      ks := ks.push 2
      is := is.push 0
      ts := ts.push s
  (ks, is, ts)

def decodeCell (raw : UInt64 × UInt64 × String) : Except StoreError SqlCell :=
  match raw.1 with
  | 0 => .ok .null
  | 1 => .ok (.int (Int64.ofBitVec raw.2.1.toBitVec))
  | 2 => .ok (.text raw.2.2)
  | other => .error (.invalidArg s!"unexpected sqlite cell tag {other}")

def decodeRows (rawRows : Array (Array (UInt64 × UInt64 × String))) :
    Except StoreError (Array (Array SqlCell)) := do
  let mut out : Array (Array SqlCell) := Array.mkEmpty rawRows.size
  for row in rawRows do
    let mut cells : Array SqlCell := Array.mkEmpty row.size
    for cell in row do
      cells := cells.push (← decodeCell cell)
    out := out.push cells
  .ok out

def execSql (db : VandVFFI.Sqlite.DbHandle) (sql : String) (params : Array SqlParam) :
    IO (Except StoreError Unit) := do
  let (ks, is, ts) := packParams params
  let (packed, msg) ← VandVFFI.Sqlite.exec db sql ks is ts
  return decodeFfiStatus packed msg

def querySql (db : VandVFFI.Sqlite.DbHandle) (sql : String) (params : Array SqlParam) :
    IO (Except StoreError (Array (Array SqlCell))) := do
  let (ks, is, ts) := packParams params
  let (packed, msg, rawRows) ← VandVFFI.Sqlite.query db sql ks is ts
  match decodeFfiStatus packed msg with
  | .error e => return .error e
  | .ok () => return decodeRows rawRows

def hardenDbSidecars (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError Unit) := do
  let (packed, msg) ← VandVFFI.Sqlite.hardenSidecars db
  return decodeFfiStatus packed msg

def closeRawDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError Unit) := do
  let (packed, msg) ← VandVFFI.Sqlite.close db
  return decodeFfiStatus packed msg

def StoreHandle.close (store : StoreHandle) : IO (Except StoreError Unit) :=
  closeRawDb store.db

def ReadOnlyStore.close (store : ReadOnlyStore) : IO (Except StoreError Unit) :=
  closeRawDb store.db

def withImmediateTx {α : Type} (db : VandVFFI.Sqlite.DbHandle) (body : IO (Except StoreError α)) :
    IO (Except StoreError α) := do
  match ← execSql db "BEGIN IMMEDIATE" #[] with
  | .error e => return .error e
  | .ok () =>
    let res ←
      try
        body
      catch ex =>
        let _ ← execSql db "ROLLBACK" #[]
        return .error (.invalidArg s!"unexpected IO error inside write transaction: {ex}")
    match res with
    | .error e =>
      let _ ← execSql db "ROLLBACK" #[]
      return .error e
    | .ok val =>
      match ← execSql db "COMMIT" #[] with
      | .error e =>
        let _ ← execSql db "ROLLBACK" #[]
        return .error e
      | .ok () =>
        match ← hardenDbSidecars db with
        | .error e => return .error e
        | .ok () => return .ok val

def withReadTx {α : Type} (db : VandVFFI.Sqlite.DbHandle) (body : IO (Except StoreError α)) :
    IO (Except StoreError α) := do
  match ← execSql db "BEGIN" #[] with
  | .error e => return .error e
  | .ok () =>
    let res ←
      try
        body
      catch ex =>
        let _ ← execSql db "ROLLBACK" #[]
        return .error (.invalidArg s!"unexpected IO error inside read transaction: {ex}")
    let _ ← execSql db "COMMIT" #[]
    return res

def cellText (label : String) (row : Array SqlCell) (idx : Nat) : Except StoreError String :=
  match row[idx]? with
  | some (.text s) => .ok s
  | _ => .error (.schemaMismatch s!"expected TEXT column at index {idx} for {label}")

def cellOptText (label : String) (row : Array SqlCell) (idx : Nat) : Except StoreError (Option String) :=
  match row[idx]? with
  | some .null => .ok none
  | some (.text s) => .ok (some s)
  | _ => .error (.schemaMismatch s!"expected nullable TEXT column at index {idx} for {label}")

def cellNat (label : String) (row : Array SqlCell) (idx : Nat) : Except StoreError Nat :=
  match row[idx]? with
  | some (.int n) =>
    if n.toInt >= 0 then .ok n.toInt.toNat
    else .error (.schemaMismatch s!"negative INTEGER column at index {idx} for {label}")
  | _ => .error (.schemaMismatch s!"expected INTEGER column at index {idx} for {label}")

def ddlStatements : List String :=
  [ "CREATE TABLE IF NOT EXISTS schema_meta (key TEXT PRIMARY KEY NOT NULL, value TEXT NOT NULL) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS journal_entries (repo TEXT NOT NULL, seq_no INTEGER NOT NULL, timestamp_ms INTEGER NOT NULL, run_id TEXT, branch_name TEXT, event_kind TEXT NOT NULL, event_json TEXT NOT NULL, PRIMARY KEY (repo, seq_no)) WITHOUT ROWID"
  , "CREATE INDEX IF NOT EXISTS idx_journal_repo_ts ON journal_entries (repo, timestamp_ms, seq_no)"
  , "CREATE TRIGGER IF NOT EXISTS trg_journal_no_update BEFORE UPDATE ON journal_entries BEGIN SELECT RAISE(ABORT, 'journal_entries is append-only'); END"
  , "CREATE TRIGGER IF NOT EXISTS trg_journal_no_delete BEFORE DELETE ON journal_entries BEGIN SELECT RAISE(ABORT, 'journal_entries is append-only'); END"
  , "CREATE TABLE IF NOT EXISTS snapshots (repo TEXT NOT NULL, seq_no INTEGER NOT NULL, schema_version INTEGER NOT NULL, policy_digest TEXT, snapshot_json TEXT NOT NULL, created_at_ms INTEGER NOT NULL, PRIMARY KEY (repo, seq_no)) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS pending_effects (repo TEXT NOT NULL, run_id TEXT NOT NULL, idempotency_key TEXT NOT NULL, seq_no INTEGER NOT NULL, effect_tag TEXT NOT NULL, command_json TEXT NOT NULL, created_at_ms INTEGER NOT NULL, PRIMARY KEY (repo, run_id, idempotency_key), FOREIGN KEY (repo, seq_no) REFERENCES journal_entries (repo, seq_no) ON DELETE RESTRICT) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS run_status_index (repo TEXT NOT NULL, run_id TEXT NOT NULL, branch_name TEXT NOT NULL, changeset_id TEXT NOT NULL, liveness TEXT NOT NULL, parked INTEGER NOT NULL, awaiting_agent INTEGER NOT NULL, has_gate INTEGER NOT NULL, active_step TEXT, sweeps_completed INTEGER NOT NULL, repair_rounds INTEGER NOT NULL, fix_budget INTEGER NOT NULL, open_defect_count INTEGER NOT NULL, passed_with_override INTEGER NOT NULL, step_started_at_ms INTEGER, round_started_at_ms INTEGER, last_activity_at_ms INTEGER, awaiting_effect_key TEXT, status_json TEXT NOT NULL, updated_seq_no INTEGER NOT NULL, PRIMARY KEY (repo, run_id)) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS branch_status_index (repo TEXT NOT NULL, branch_name TEXT NOT NULL, run_id TEXT NOT NULL, changeset_id TEXT NOT NULL, liveness TEXT NOT NULL, parked INTEGER NOT NULL, awaiting_agent INTEGER NOT NULL, has_gate INTEGER NOT NULL, active_step TEXT, sweeps_completed INTEGER NOT NULL, repair_rounds INTEGER NOT NULL, fix_budget INTEGER NOT NULL, open_defect_count INTEGER NOT NULL, passed_with_override INTEGER NOT NULL, step_started_at_ms INTEGER, round_started_at_ms INTEGER, last_activity_at_ms INTEGER, awaiting_effect_key TEXT, status_json TEXT NOT NULL, updated_seq_no INTEGER NOT NULL, PRIMARY KEY (repo, branch_name)) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS fv_metrics_summary (repo TEXT PRIMARY KEY NOT NULL, updated_seq_no INTEGER NOT NULL, computed_at_ms INTEGER NOT NULL, total_passed_changesets INTEGER NOT NULL, pass1_clean_changesets INTEGER NOT NULL, total_changes_observed INTEGER NOT NULL, total_confirmed_defects INTEGER NOT NULL, total_fix_rework_rounds INTEGER NOT NULL, total_refuted_false_positives INTEGER NOT NULL, total_non_blocking_observations INTEGER NOT NULL, standing_eliminated INTEGER NOT NULL, standing_deferred_active INTEGER NOT NULL, standing_deferred_expired INTEGER NOT NULL, standing_falsified INTEGER NOT NULL, standing_accepted_risk INTEGER NOT NULL, gate_escape_count INTEGER NOT NULL, confirmed_defects_per_1000 INTEGER NOT NULL, fix_rework_per_1000 INTEGER NOT NULL, gate_escapes_per_1000 INTEGER NOT NULL, window7d_changes INTEGER, window7d_defects INTEGER, window7d_rework INTEGER, window7d_escapes INTEGER, window7d_defects_per_1000 INTEGER, window7d_rework_per_1000 INTEGER, window7d_escapes_per_1000 INTEGER, window30d_changes INTEGER, window30d_defects INTEGER, window30d_rework INTEGER, window30d_escapes INTEGER, window30d_defects_per_1000 INTEGER, window30d_rework_per_1000 INTEGER, window30d_escapes_per_1000 INTEGER, lifetime_json TEXT NOT NULL, rolling_json TEXT) WITHOUT ROWID" ]

def verifySchemaMeta (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError Unit) := do
  match ← querySql db "SELECT value FROM schema_meta WHERE key = ?1" #[.text "schema_version"] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .error (.schemaMismatch "missing schema_version row in schema_meta")
    | some row =>
      match cellText "schema_meta.value" row 0 with
      | .error e => return .error e
      | .ok ver =>
        if ver == toString currentSchemaVersion then return .ok ()
        else return .error (.schemaMismatch s!"unsupported store schema_version '{ver}', expected '{currentSchemaVersion}'")

def initSchema (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError Unit) :=
  withImmediateTx db do
    for stmt in ddlStatements do
      match ← execSql db stmt #[] with
      | .error e => return .error e
      | .ok () => pure ()
    match ← querySql db "SELECT value FROM schema_meta WHERE key = ?1" #[.text "schema_version"] with
    | .error e => return .error e
    | .ok rows =>
      match rows[0]? with
      | none =>
        match ← execSql db "INSERT INTO schema_meta (key, value) VALUES (?1, ?2)"
            #[.text "schema_version", .text (toString currentSchemaVersion)] with
        | .error e => return .error e
        | .ok () =>
          execSql db "INSERT OR REPLACE INTO schema_meta (key, value) VALUES (?1, ?2)"
            #[.text "store_format", .text "vandv-wal-v2"]
      | some row =>
        match cellText "schema_meta.value" row 0 with
        | .error e => return .error e
        | .ok ver =>
          if ver == toString currentSchemaVersion then return .ok ()
          else return .error (.schemaMismatch s!"unsupported store schema_version '{ver}', expected '{currentSchemaVersion}'")

def openReadWrite
    (vandvHome : String)
    (dbRelName : String := defaultDbFileName)
    (config : StoreConfig := {}) : IO (Except StoreError StoreHandle) := do
  if vandvHome.isEmpty || vandvHome.toList.contains (Char.ofNat 0) then
    return .error (.invalidArg "vandvHome must be non-empty without NUL bytes")
  if !isSafeRelFileName dbRelName then
    return .error (.invalidArg s!"invalid dbRelName '{dbRelName}'")
  match ← mkdir0700 vandvHome true with
  | .error e => return .error (.posix e)
  | .ok () =>
    match ← checkLocalFs vandvHome with
    | .error e => return .error (.posix e)
    | .ok () =>
      match ← resolveConfined vandvHome vandvHome with
      | .error e => return .error (.posix e)
      | .ok resolvedHome =>
        let rawDbPath := joinPath resolvedHome dbRelName
        let (packed, msg, handle?) ← VandVFFI.Sqlite.openRw rawDbPath
        match decodeFfiStatus packed msg, handle? with
        | .error e, _ => return .error e
        | .ok (), none => return .error (.sqlite 9 0 "openRw returned empty handle")
        | .ok (), some db =>
          match ← resolveConfined resolvedHome rawDbPath with
          | .error e =>
            let _ ← closeRawDb db
            return .error (.posix e)
          | .ok confinedDbPath =>
            match ← initSchema db with
            | .error e =>
              let _ ← closeRawDb db
              return .error e
            | .ok () =>
              match ← fsyncDir resolvedHome with
              | .error e =>
                let _ ← closeRawDb db
                return .error (.posix e)
              | .ok () =>
                return .ok ⟨db, resolvedHome, confinedDbPath, config⟩

def openReadOnly
    (vandvHome : String)
    (dbRelName : String := defaultDbFileName) : IO (Except StoreError ReadOnlyStore) := do
  if vandvHome.isEmpty || vandvHome.toList.contains (Char.ofNat 0) then
    return .error (.invalidArg "vandvHome must be non-empty without NUL bytes")
  if !isSafeRelFileName dbRelName then
    return .error (.invalidArg s!"invalid dbRelName '{dbRelName}'")
  match ← lstatPath vandvHome with
  | .error .notFound => return .error .notFound
  | .error e => return .error (.posix e)
  | .ok dirSt =>
    if dirSt.kind == .symlink then
      return .error (.posix .symlinkRefused)
    else if dirSt.kind != .dir then
      return .error (.posix .modeMismatch)
    else
      match ← checkLocalFs vandvHome with
      | .error e => return .error (.posix e)
      | .ok () =>
        match ← resolveConfined vandvHome vandvHome with
        | .error e => return .error (.posix e)
        | .ok resolvedHome =>
          let candidate := joinPath resolvedHome dbRelName
          match ← lstatPath candidate with
          | .error .notFound => return .error .notFound
          | .error e => return .error (.posix e)
          | .ok fileSt =>
            if fileSt.kind == .symlink then
              return .error (.posix .symlinkRefused)
            else if fileSt.kind != .file then
              return .error (.posix .modeMismatch)
            else
              match ← resolveConfined resolvedHome candidate with
              | .error e => return .error (.posix e)
              | .ok confinedDbPath =>
                let (packed, msg, handle?) ← VandVFFI.Sqlite.openRo confinedDbPath
                match decodeFfiStatus packed msg, handle? with
                | .error e, _ => return .error e
                | .ok (), none => return .error (.sqlite 9 0 "openRo returned empty handle")
                | .ok (), some db =>
                  match ← verifySchemaMeta db with
                  | .error e =>
                    let _ ← closeRawDb db
                    return .error e
                  | .ok () =>
                    return .ok ⟨db, resolvedHome, confinedDbPath⟩

def eventRunId? : PersistedEvent → Option RunId
  | .enterChangeSet req => some req.runId
  | .reviewStepReported rid _ => some rid
  | .verifyStepReported rid _ => some rid
  | .pass1AutoEditReported rid _ _ _ _ _ _ _ => some rid
  | .cleanStepCompleted rid _ _ => some rid
  | .submitClosureProposals rid _ => some rid
  | .ownerDecided rid? _ => rid?
  | .ejectChange rid _ _ => some rid
  | .effectCompleted key _ => some key.runId
  | .reconcilePendingEffect key _ => some key.runId
  | .resumeInterruptedStep rid _ _ => some rid
  | .authorResweep rid _ _ => some rid
  | .reapOrphanRun req => some req.runId
  | .forgeCIReported rid _ => some rid
  | .recordGateEscape _ => none

def eventBranchName? (s : KernelState) (ev : PersistedEvent) : Option String :=
  match ev with
  | .enterChangeSet req => some req.branch.branch
  | _ =>
    match eventRunId? ev with
    | none => none
    | some rid => (findBranchRunByRunId? s rid).map fun br => br.branch.branch

def reviewIgnoreHintForEvent (s : KernelState) (prev? : Option KernelState) (ev : PersistedEvent) : List String :=
  match ev with
  | .reviewStepReported rid _ =>
    let fromCurr := (findBranchRunByRunId? s rid).bind fun br => br.policy.map (·.ignorePatterns)
    match fromCurr with
    | some pats => pats
    | none =>
      match prev? with
      | some p => ((findBranchRunByRunId? p rid).bind fun br => br.policy.map (·.ignorePatterns)).getD []
      | none => []
  | _ => []

def latestPolicyDigestOf (s : KernelState) : Option PolicyDigest :=
  (s.branchRuns.reverse.filterMap fun br => br.policy.map (·.digest)).head?

def persistSnapshotInTx
    (db : VandVFFI.Sqlite.DbHandle)
    (s : KernelState)
    (nowMs : Nat)
    (maxSnapshots : Nat) : IO (Except StoreError Unit) := do
  let snap := takeSnapshot s
  let snapJson := encodeSnapshotJson snap
  let digest? := (latestPolicyDigestOf s).map (·.value)
  match ← execSql db
      "INSERT OR REPLACE INTO snapshots (repo, seq_no, schema_version, policy_digest, snapshot_json, created_at_ms) VALUES (?1, ?2, ?3, ?4, ?5, ?6)"
      #[.text snap.repo.value, sqlNat snap.snapshotSeq, sqlNat snap.schemaVersion, sqlOptStr digest?, .text snapJson, sqlNat nowMs] with
  | .error e => return .error e
  | .ok () =>
    let keep := if maxSnapshots == 0 then 1 else maxSnapshots
    execSql db
      "DELETE FROM snapshots WHERE repo = ?1 AND seq_no NOT IN (SELECT seq_no FROM snapshots WHERE repo = ?1 ORDER BY seq_no DESC LIMIT ?2)"
      #[.text snap.repo.value, sqlNat keep]

def changedBranchRuns (s : KernelState) (prev? : Option KernelState) : List BranchRunState :=
  match prev? with
  | none => s.branchRuns
  | some prev =>
    s.branchRuns.filter fun br =>
      match findBranchRunByBranch? prev br.branch.branch with
      | some oldBr => oldBr != br
      | none => true

def replacedRunIds (s : KernelState) (prev? : Option KernelState) : List RunId :=
  match prev? with
  | none => []
  | some prev =>
    prev.branchRuns.filterMap fun oldBr =>
      if s.branchRuns.any (fun br => br.runId == oldBr.runId) then none
      else some oldBr.runId

def syncPendingEffectsInTx
    (db : VandVFFI.Sqlite.DbHandle)
    (s : KernelState)
    (prev? : Option KernelState)
    (nowMs : Nat) : IO (Except StoreError Unit) := do
  let repo := s.ledger.repo.value
  for oldRid in replacedRunIds s prev? do
    match ← execSql db
        "DELETE FROM pending_effects WHERE repo = ?1 AND run_id = ?2"
        #[.text repo, .text oldRid.value] with
    | .error e => return .error e
    | .ok () => pure ()
  for br in changedBranchRuns s prev? do
    match projectPendingRecovery s br.runId with
    | .probePendingEffect pend =>
      let keyStr := pend.idempotencyKey.render
      match ← execSql db
          "DELETE FROM pending_effects WHERE repo = ?1 AND run_id = ?2 AND idempotency_key != ?3"
          #[.text repo, .text br.runId.value, .text keyStr] with
      | .error e => return .error e
      | .ok () =>
        let cmdJson := encodeEffectCommandJson pend.command
        match ← execSql db
            "INSERT OR IGNORE INTO pending_effects (repo, run_id, idempotency_key, seq_no, effect_tag, command_json, created_at_ms) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)"
            #[.text repo, .text br.runId.value, .text keyStr, sqlNat pend.idempotencyKey.seqNo,
              .text pend.idempotencyKey.tag.wireName, .text cmdJson, sqlNat nowMs] with
        | .error e => return .error e
        | .ok () => pure ()
    | .probeWorktreeAndResume | .noneRequired =>
      match ← execSql db
          "DELETE FROM pending_effects WHERE repo = ?1 AND run_id = ?2"
          #[.text repo, .text br.runId.value] with
      | .error e => return .error e
      | .ok () => pure ()
  return .ok ()

def statusIndexParams (repo : String) (seqNo : Nat) (v : RunStatusView) : Array SqlParam :=
  let branchName := (v.branch.map (·.branch)).getD ""
  let runId := (v.runId.map (·.value)).getD ""
  let csId := (v.changeSetId.map (·.value)).getD ""
  let activeStep := v.activeStep.map checkStepWireName
  let effectKey := v.awaitingEffectKey.map IdempotencyKey.render
  #[ .text repo
   , .text runId
   , .text branchName
   , .text csId
   , .text v.liveness.wireName
   , sqlBool v.parked
   , sqlBool v.awaitingAgent
   , sqlBool v.hasGate
   , sqlOptStr activeStep
   , sqlNat v.sweepsCompleted
   , sqlNat v.repairRounds
   , sqlNat v.fixBudget
   , sqlNat v.openDefectCount
   , sqlBool v.passedWithOverride
   , sqlOptNat v.stepStartedAtMs
   , sqlOptNat v.roundStartedAtMs
   , sqlOptNat v.lastActivityAtMs
   , sqlOptStr effectKey
   , .text (encodeRunStatusViewJson v)
   , sqlNat seqNo ]

def branchIndexParams (repo : String) (seqNo : Nat) (v : RunStatusView) : Array SqlParam :=
  let branchName := (v.branch.map (·.branch)).getD ""
  let runId := (v.runId.map (·.value)).getD ""
  let csId := (v.changeSetId.map (·.value)).getD ""
  let activeStep := v.activeStep.map checkStepWireName
  let effectKey := v.awaitingEffectKey.map IdempotencyKey.render
  #[ .text repo
   , .text branchName
   , .text runId
   , .text csId
   , .text v.liveness.wireName
   , sqlBool v.parked
   , sqlBool v.awaitingAgent
   , sqlBool v.hasGate
   , sqlOptStr activeStep
   , sqlNat v.sweepsCompleted
   , sqlNat v.repairRounds
   , sqlNat v.fixBudget
   , sqlNat v.openDefectCount
   , sqlBool v.passedWithOverride
   , sqlOptNat v.stepStartedAtMs
   , sqlOptNat v.roundStartedAtMs
   , sqlOptNat v.lastActivityAtMs
   , sqlOptStr effectKey
   , .text (encodeRunStatusViewJson v)
   , sqlNat seqNo ]

def syncStatusIndexesInTx
    (db : VandVFFI.Sqlite.DbHandle)
    (s : KernelState)
    (prev? : Option KernelState) : IO (Except StoreError Unit) := do
  let repo := s.ledger.repo.value
  for br in changedBranchRuns s prev? do
    let rv := projectRunStatus s br.runId
    match ← execSql db
        "INSERT OR REPLACE INTO run_status_index (repo, run_id, branch_name, changeset_id, liveness, parked, awaiting_agent, has_gate, active_step, sweeps_completed, repair_rounds, fix_budget, open_defect_count, passed_with_override, step_started_at_ms, round_started_at_ms, last_activity_at_ms, awaiting_effect_key, status_json, updated_seq_no) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14, ?15, ?16, ?17, ?18, ?19, ?20)"
        (statusIndexParams repo s.seqNo rv) with
    | .error e => return .error e
    | .ok () => pure ()
    let bv := projectBranchStatus s br.branch.branch
    match ← execSql db
        "INSERT OR REPLACE INTO branch_status_index (repo, branch_name, run_id, changeset_id, liveness, parked, awaiting_agent, has_gate, active_step, sweeps_completed, repair_rounds, fix_budget, open_defect_count, passed_with_override, step_started_at_ms, round_started_at_ms, last_activity_at_ms, awaiting_effect_key, status_json, updated_seq_no) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14, ?15, ?16, ?17, ?18, ?19, ?20)"
        (branchIndexParams repo s.seqNo bv) with
    | .error e => return .error e
    | .ok () => pure ()
  return .ok ()

def upsertLifetimeFVInTx (db : VandVFFI.Sqlite.DbHandle) (s : KernelState) (nowMs : Nat) :
    IO (Except StoreError Unit) := do
  let m := projectFVMetrics s
  let lifetimeJson := encodeFVMetricsViewJson m
  execSql db
    "INSERT INTO fv_metrics_summary (repo, updated_seq_no, computed_at_ms, total_passed_changesets, pass1_clean_changesets, total_changes_observed, total_confirmed_defects, total_fix_rework_rounds, total_refuted_false_positives, total_non_blocking_observations, standing_eliminated, standing_deferred_active, standing_deferred_expired, standing_falsified, standing_accepted_risk, gate_escape_count, confirmed_defects_per_1000, fix_rework_per_1000, gate_escapes_per_1000, lifetime_json) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14, ?15, ?16, ?17, ?18, ?19, ?20) ON CONFLICT(repo) DO UPDATE SET updated_seq_no=excluded.updated_seq_no, computed_at_ms=excluded.computed_at_ms, total_passed_changesets=excluded.total_passed_changesets, pass1_clean_changesets=excluded.pass1_clean_changesets, total_changes_observed=excluded.total_changes_observed, total_confirmed_defects=excluded.total_confirmed_defects, total_fix_rework_rounds=excluded.total_fix_rework_rounds, total_refuted_false_positives=excluded.total_refuted_false_positives, total_non_blocking_observations=excluded.total_non_blocking_observations, standing_eliminated=excluded.standing_eliminated, standing_deferred_active=excluded.standing_deferred_active, standing_deferred_expired=excluded.standing_deferred_expired, standing_falsified=excluded.standing_falsified, standing_accepted_risk=excluded.standing_accepted_risk, gate_escape_count=excluded.gate_escape_count, confirmed_defects_per_1000=excluded.confirmed_defects_per_1000, fix_rework_per_1000=excluded.fix_rework_per_1000, gate_escapes_per_1000=excluded.gate_escapes_per_1000, window7d_changes=NULL, window7d_defects=NULL, window7d_rework=NULL, window7d_escapes=NULL, window7d_defects_per_1000=NULL, window7d_rework_per_1000=NULL, window7d_escapes_per_1000=NULL, window30d_changes=NULL, window30d_defects=NULL, window30d_rework=NULL, window30d_escapes=NULL, window30d_defects_per_1000=NULL, window30d_rework_per_1000=NULL, window30d_escapes_per_1000=NULL, lifetime_json=excluded.lifetime_json, rolling_json=NULL WHERE excluded.updated_seq_no >= fv_metrics_summary.updated_seq_no"
    #[ .text m.repo.value
     , sqlNat s.seqNo
     , sqlNat nowMs
     , sqlNat m.totalPassedChangeSets
     , sqlNat m.pass1CleanChangeSets
     , sqlNat m.totalChangesObserved
     , sqlNat m.totalConfirmedDefectsObserved
     , sqlNat m.totalFixReworkRounds
     , sqlNat m.totalRefutedFalsePositives
     , sqlNat m.totalNonBlockingObservations
     , sqlNat m.standingEliminatedCount
     , sqlNat m.standingDeferredActiveCount
     , sqlNat m.standingDeferredExpiredCount
     , sqlNat m.standingFalsifiedCount
     , sqlNat m.standingAcceptedRiskCount
     , sqlNat m.gateEscapeCount
     , sqlNat m.confirmedDefectsPer1000Changes
     , sqlNat m.fixReworkPer1000Changes
     , sqlNat m.gateEscapesPer1000Changes
     , .text lifetimeJson ]

def upsertRollingFVInTx (db : VandVFFI.Sqlite.DbHandle) (s : KernelState) (r : RollingFVMetricsView) (nowMs : Nat) :
    IO (Except StoreError Unit) := do
  let m := r.lifetime
  let w7 := r.window7d
  let w30 := r.window30d
  execSql db
    "INSERT INTO fv_metrics_summary (repo, updated_seq_no, computed_at_ms, total_passed_changesets, pass1_clean_changesets, total_changes_observed, total_confirmed_defects, total_fix_rework_rounds, total_refuted_false_positives, total_non_blocking_observations, standing_eliminated, standing_deferred_active, standing_deferred_expired, standing_falsified, standing_accepted_risk, gate_escape_count, confirmed_defects_per_1000, fix_rework_per_1000, gate_escapes_per_1000, window7d_changes, window7d_defects, window7d_rework, window7d_escapes, window7d_defects_per_1000, window7d_rework_per_1000, window7d_escapes_per_1000, window30d_changes, window30d_defects, window30d_rework, window30d_escapes, window30d_defects_per_1000, window30d_rework_per_1000, window30d_escapes_per_1000, lifetime_json, rolling_json) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14, ?15, ?16, ?17, ?18, ?19, ?20, ?21, ?22, ?23, ?24, ?25, ?26, ?27, ?28, ?29, ?30, ?31, ?32, ?33, ?34, ?35) ON CONFLICT(repo) DO UPDATE SET updated_seq_no=excluded.updated_seq_no, computed_at_ms=excluded.computed_at_ms, total_passed_changesets=excluded.total_passed_changesets, pass1_clean_changesets=excluded.pass1_clean_changesets, total_changes_observed=excluded.total_changes_observed, total_confirmed_defects=excluded.total_confirmed_defects, total_fix_rework_rounds=excluded.total_fix_rework_rounds, total_refuted_false_positives=excluded.total_refuted_false_positives, total_non_blocking_observations=excluded.total_non_blocking_observations, standing_eliminated=excluded.standing_eliminated, standing_deferred_active=excluded.standing_deferred_active, standing_deferred_expired=excluded.standing_deferred_expired, standing_falsified=excluded.standing_falsified, standing_accepted_risk=excluded.standing_accepted_risk, gate_escape_count=excluded.gate_escape_count, confirmed_defects_per_1000=excluded.confirmed_defects_per_1000, fix_rework_per_1000=excluded.fix_rework_per_1000, gate_escapes_per_1000=excluded.gate_escapes_per_1000, window7d_changes=excluded.window7d_changes, window7d_defects=excluded.window7d_defects, window7d_rework=excluded.window7d_rework, window7d_escapes=excluded.window7d_escapes, window7d_defects_per_1000=excluded.window7d_defects_per_1000, window7d_rework_per_1000=excluded.window7d_rework_per_1000, window7d_escapes_per_1000=excluded.window7d_escapes_per_1000, window30d_changes=excluded.window30d_changes, window30d_defects=excluded.window30d_defects, window30d_rework=excluded.window30d_rework, window30d_escapes=excluded.window30d_escapes, window30d_defects_per_1000=excluded.window30d_defects_per_1000, window30d_rework_per_1000=excluded.window30d_rework_per_1000, window30d_escapes_per_1000=excluded.window30d_escapes_per_1000, lifetime_json=excluded.lifetime_json, rolling_json=excluded.rolling_json WHERE excluded.updated_seq_no >= fv_metrics_summary.updated_seq_no"
    #[ .text m.repo.value
     , sqlNat s.seqNo
     , sqlNat nowMs
     , sqlNat m.totalPassedChangeSets
     , sqlNat m.pass1CleanChangeSets
     , sqlNat m.totalChangesObserved
     , sqlNat m.totalConfirmedDefectsObserved
     , sqlNat m.totalFixReworkRounds
     , sqlNat m.totalRefutedFalsePositives
     , sqlNat m.totalNonBlockingObservations
     , sqlNat m.standingEliminatedCount
     , sqlNat m.standingDeferredActiveCount
     , sqlNat m.standingDeferredExpiredCount
     , sqlNat m.standingFalsifiedCount
     , sqlNat m.standingAcceptedRiskCount
     , sqlNat m.gateEscapeCount
     , sqlNat m.confirmedDefectsPer1000Changes
     , sqlNat m.fixReworkPer1000Changes
     , sqlNat m.gateEscapesPer1000Changes
     , sqlNat w7.changesEntered
     , sqlNat w7.confirmedDefectsObserved
     , sqlNat w7.fixReworkRounds
     , sqlNat w7.gateEscapes
     , sqlNat w7.confirmedDefectsPer1000Changes
     , sqlNat w7.fixReworkPer1000Changes
     , sqlNat w7.gateEscapesPer1000Changes
     , sqlNat w30.changesEntered
     , sqlNat w30.confirmedDefectsObserved
     , sqlNat w30.fixReworkRounds
     , sqlNat w30.gateEscapes
     , sqlNat w30.confirmedDefectsPer1000Changes
     , sqlNat w30.fixReworkPer1000Changes
     , sqlNat w30.gateEscapesPer1000Changes
     , .text (encodeFVMetricsViewJson m)
     , .text (encodeRollingFVMetricsViewJson r) ]

def commitStepDispositionWithHook
    (store : StoreHandle)
    (timestampMs : Nat)
    (ev : InputEvent)
    (disposition : StepJournalDisposition)
    (prevState? : Option KernelState := none)
    (forceSnapshot : Bool := false)
    (beforeCommitHook : Option (IO (Except StoreError Unit)) := none) :
    IO (Except StoreError (KernelState × List EffectCommand)) := do
  match disposition with
  | .idempotentNoOp s => return .ok (s, [])
  | .appended s' cmds =>
    let persistedEv := eraseToPersistedEvent ev
    let ignoreHint := reviewIgnoreHintForEvent s' prevState? persistedEv
    let evJson := encodePersistedEventJson persistedEv ignoreHint
    let evKind := persistedEventKind persistedEv
    let runId? := (eventRunId? persistedEv).map (·.value)
    let branchName? := eventBranchName? s' persistedEv
    let shouldSnap :=
      forceSnapshot ||
      (store.config.snapshotInterval > 0 && s'.seqNo % store.config.snapshotInterval == 0)
    match ← withImmediateTx store.db (do
      match ← execSql store.db
          "INSERT INTO journal_entries (repo, seq_no, timestamp_ms, run_id, branch_name, event_kind, event_json) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)"
          #[.text s'.ledger.repo.value, sqlNat s'.seqNo, sqlNat timestampMs,
            sqlOptStr runId?, sqlOptStr branchName?, .text evKind, .text evJson] with
      | .error e => return .error e
      | .ok () => pure ()
      match ← syncPendingEffectsInTx store.db s' prevState? timestampMs with
      | .error e => return .error e
      | .ok () => pure ()
      match ← syncStatusIndexesInTx store.db s' prevState? with
      | .error e => return .error e
      | .ok () => pure ()
      match ← upsertLifetimeFVInTx store.db s' timestampMs with
      | .error e => return .error e
      | .ok () => pure ()
      if shouldSnap then
        match ← persistSnapshotInTx store.db s' timestampMs store.config.maxSnapshotsPerRepo with
        | .error e => return .error e
        | .ok () => pure ()
      match beforeCommitHook with
      | none => return .ok ()
      | some hook => hook) with
    | .error e => return .error e
    | .ok () => return .ok (s', cmds)

def commitStepDisposition
    (store : StoreHandle)
    (timestampMs : Nat)
    (ev : InputEvent)
    (disposition : StepJournalDisposition)
    (prevState? : Option KernelState := none)
    (forceSnapshot : Bool := false) :
    IO (Except StoreError (KernelState × List EffectCommand)) :=
  commitStepDispositionWithHook store timestampMs ev disposition prevState? forceSnapshot none

def writeSnapshotCheckpoint (store : StoreHandle) (s : KernelState) (nowMs : Nat) :
    IO (Except StoreError Unit) :=
  withImmediateTx store.db (persistSnapshotInTx store.db s nowMs store.config.maxSnapshotsPerRepo)

def loadLatestSnapshotFromDb (db : VandVFFI.Sqlite.DbHandle) (repo : RepoId) :
    IO (Except StoreError (Option Snapshot)) := do
  match ← querySql db
      "SELECT snapshot_json FROM snapshots WHERE repo = ?1 ORDER BY seq_no DESC LIMIT 1"
      #[.text repo.value] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .ok none
    | some row =>
      match cellText "snapshots.snapshot_json" row 0 with
      | .error e => return .error e
      | .ok rawJson =>
        match decodeSnapshotJson rawJson with
        | .error e => return .error (.codec e)
        | .ok snap => return .ok (some snap)

def loadJournalEntriesFromDb (db : VandVFFI.Sqlite.DbHandle) (repo : RepoId) (afterSeqNo : Nat) :
    IO (Except StoreError (List JournalEntry)) := do
  match ← querySql db
      "SELECT seq_no, repo, timestamp_ms, event_json FROM journal_entries WHERE repo = ?1 AND seq_no > ?2 ORDER BY seq_no ASC"
      #[.text repo.value, sqlNat afterSeqNo] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List JournalEntry := []
    for row in rows do
      let seqNo ← match cellNat "journal_entries.seq_no" row 0 with
        | .ok n => pure n
        | .error e => return .error e
      let rowRepoRaw ← match cellText "journal_entries.repo" row 1 with
        | .ok s => pure s
        | .error e => return .error e
      let tsMs ← match cellNat "journal_entries.timestamp_ms" row 2 with
        | .ok n => pure n
        | .error e => return .error e
      let evJson ← match cellText "journal_entries.event_json" row 3 with
        | .ok s => pure s
        | .error e => return .error e
      let rowRepo ← match RepoId.parse rowRepoRaw with
        | .ok r => pure r
        | .error e => return .error (.codec e)
      let ev ← match decodePersistedEventJson evJson with
        | .ok e => pure e
        | .error e => return .error (.codec e)
      out := out ++ [{ seqNo, repo := rowRepo, timestampMs := tsMs, event := ev }]
    return .ok out

def loadAllJournalEntries (store : StoreHandle) (repo : RepoId) : IO (Except StoreError (List JournalEntry)) :=
  loadJournalEntriesFromDb store.db repo 0

def loadLatestSnapshot (store : StoreHandle) (repo : RepoId) : IO (Except StoreError (Option Snapshot)) :=
  loadLatestSnapshotFromDb store.db repo

def countSnapshots (store : StoreHandle) (repo : RepoId) : IO (Except StoreError Nat) := do
  match ← querySql store.db "SELECT COUNT(*) FROM snapshots WHERE repo = ?1" #[.text repo.value] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .ok 0
    | some row => return cellNat "snapshots.count" row 0

def loadPendingEffectsFromDb (db : VandVFFI.Sqlite.DbHandle) (repo : RepoId) :
    IO (Except StoreError (List PendingEffect)) := do
  match ← querySql db
      "SELECT repo, run_id, seq_no, effect_tag, command_json FROM pending_effects WHERE repo = ?1 ORDER BY seq_no ASC, run_id ASC"
      #[.text repo.value] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List PendingEffect := []
    for row in rows do
      let rRaw ← match cellText "pending_effects.repo" row 0 with
        | .ok s => pure s
        | .error e => return .error e
      let ridRaw ← match cellText "pending_effects.run_id" row 1 with
        | .ok s => pure s
        | .error e => return .error e
      let seqNo ← match cellNat "pending_effects.seq_no" row 2 with
        | .ok n => pure n
        | .error e => return .error e
      let tagRaw ← match cellText "pending_effects.effect_tag" row 3 with
        | .ok s => pure s
        | .error e => return .error e
      let cmdRaw ← match cellText "pending_effects.command_json" row 4 with
        | .ok s => pure s
        | .error e => return .error e
      let key ← match IdempotencyKey.decode rRaw ridRaw seqNo tagRaw with
        | .ok k => pure k
        | .error e => return .error (.codec e)
      let cmd ← match decodeEffectCommandJson cmdRaw with
        | .ok c => pure c
        | .error e => return .error (.codec e)
      out := out ++ [{ idempotencyKey := key, command := cmd }]
    return .ok out

def loadPendingEffects (store : StoreHandle) (repo : RepoId) : IO (Except StoreError (List PendingEffect)) :=
  loadPendingEffectsFromDb store.db repo

def rehydrateFromDb (db : VandVFFI.Sqlite.DbHandle) (expectedOwnership : RepoOwnership) :
    IO (Except StoreError KernelState) := do
  let loaded ← withReadTx db do
    match ← loadLatestSnapshotFromDb db expectedOwnership.repo with
    | .error e => return .error e
    | .ok none =>
      match ← loadJournalEntriesFromDb db expectedOwnership.repo 0 with
      | .error e => return .error e
      | .ok entries => return .ok (none, entries)
    | .ok (some snap) =>
      match ← loadJournalEntriesFromDb db expectedOwnership.repo snap.snapshotSeq with
      | .error e => return .error e
      | .ok tail => return .ok (some snap, tail)
  match loaded with
  | .error e => return .error e
  | .ok (some snap, tail) =>
    match replaySnapshot expectedOwnership snap tail with
    | .error e => return .error (.rehydration e)
    | .ok st => return .ok st
  | .ok (none, entries) =>
    match replayFull expectedOwnership entries with
    | .error e => return .error (.rehydration e)
    | .ok st => return .ok st

def rehydrateRepoState (store : StoreHandle) (expectedOwnership : RepoOwnership) :
    IO (Except StoreError KernelState) :=
  rehydrateFromDb store.db expectedOwnership

def rehydrateRepoStateReadOnly (ro : ReadOnlyStore) (expectedOwnership : RepoOwnership) :
    IO (Except StoreError KernelState) :=
  rehydrateFromDb ro.db expectedOwnership

def recoverPendingEffects (store : StoreHandle) (expectedOwnership : RepoOwnership) (runId : RunId) :
    IO (Except StoreError (KernelState × RecoveryProbePlan)) := do
  match ← rehydrateRepoState store expectedOwnership with
  | .error e => return .error e
  | .ok state => return .ok (state, projectPendingRecovery state runId)

def recoverAllPendingEffects (store : StoreHandle) (expectedOwnership : RepoOwnership) :
    IO (Except StoreError (KernelState × List (RunId × RecoveryProbePlan))) := do
  match ← rehydrateRepoState store expectedOwnership with
  | .error e => return .error e
  | .ok state =>
    let plans := state.branchRuns.map fun br => (br.runId, projectPendingRecovery state br.runId)
    return .ok (state, plans)

def refreshRollingFVMetrics (store : StoreHandle) (state : KernelState) (nowMs : Nat) :
    IO (Except StoreError RollingFVMetricsView) :=
  withImmediateTx store.db do
    let maxRows ← match ← querySql store.db
        "SELECT COALESCE(MAX(seq_no), 0) FROM journal_entries WHERE repo = ?1"
        #[.text state.ledger.repo.value] with
      | .ok rs => pure rs
      | .error e => return .error e
    let maxSeq ← match maxRows[0]? with
      | none => pure 0
      | some row =>
        match cellNat "journal_entries.max_seq_no" row 0 with
        | .ok n => pure n
        | .error e => return .error e
    if maxSeq != state.seqNo then
      return .error (.schemaMismatch s!"KernelState seqNo {state.seqNo} does not match committed journal max seq_no {maxSeq}")
    else
      let entries ← match ← loadJournalEntriesFromDb store.db state.ledger.repo 0 with
        | .ok es => pure es
        | .error e => return .error e
      let rolling := projectRollingFVMetrics state entries nowMs
      match ← upsertRollingFVInTx store.db state rolling nowMs with
      | .error e => return .error e
      | .ok () => return .ok rolling

def probeBranchStatusOnDb (db : VandVFFI.Sqlite.DbHandle) (repo : RepoId) (branchName : String) :
    IO (Except StoreError (Option RunStatusView)) := do
  let norm := BranchRef.stripHeadsPrefix (trimStr branchName)
  match ← querySql db
      "SELECT status_json FROM branch_status_index WHERE repo = ?1 AND branch_name = ?2"
      #[.text repo.value, .text norm] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .ok none
    | some row =>
      match cellText "branch_status_index.status_json" row 0 with
      | .error e => return .error e
      | .ok raw =>
        match decodeRunStatusViewJson raw with
        | .error e => return .error (.codec e)
        | .ok view => return .ok (some view)

def probeRunStatusOnDb (db : VandVFFI.Sqlite.DbHandle) (repo : RepoId) (runId : RunId) :
    IO (Except StoreError (Option RunStatusView)) := do
  match ← querySql db
      "SELECT liveness, status_json FROM run_status_index WHERE repo = ?1 AND run_id = ?2"
      #[.text repo.value, .text runId.value] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .ok none
    | some row =>
      let liveRaw ← match cellText "run_status_index.liveness" row 0 with
        | .ok s => pure s
        | .error e => return .error e
      let raw ← match cellText "run_status_index.status_json" row 1 with
        | .ok s => pure s
        | .error e => return .error e
      match decodeRunStatusViewJson raw with
      | .error e => return .error (.codec e)
      | .ok view =>
        if view.repo != repo || view.runId != some runId || liveRaw != view.liveness.wireName then
          return .error (.schemaMismatch s!"run_status_index view mismatch for repo '{repo.value}' run '{runId.value}'")
        else
          return .ok (some view)

def listNonTerminalRunsOnDb
    (db : VandVFFI.Sqlite.DbHandle)
    (repoFilter? : Option RepoId) : IO (Except StoreError (List NonTerminalRunRow)) := do
  let rowsRes ←
    match repoFilter? with
    | some repo =>
      querySql db
        "SELECT repo, run_id, branch_name, liveness FROM run_status_index WHERE repo = ?1 AND liveness != 'terminal' AND liveness != 'idle' ORDER BY repo ASC, branch_name ASC, run_id ASC"
        #[.text repo.value]
    | none =>
      querySql db
        "SELECT repo, run_id, branch_name, liveness FROM run_status_index WHERE liveness != 'terminal' AND liveness != 'idle' ORDER BY repo ASC, branch_name ASC, run_id ASC"
        #[]
  match rowsRes with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List NonTerminalRunRow := []
    for row in rows do
      let repoRaw ← match cellText "run_status_index.repo" row 0 with
        | .ok s => pure s
        | .error e => return .error e
      let runIdRaw ← match cellText "run_status_index.run_id" row 1 with
        | .ok s => pure s
        | .error e => return .error e
      let branchName ← match cellText "run_status_index.branch_name" row 2 with
        | .ok s => pure s
        | .error e => return .error e
      let liveRaw ← match cellText "run_status_index.liveness" row 3 with
        | .ok s => pure s
        | .error e => return .error e
      if liveRaw != "working" && liveRaw != "parked" then
        return .error (.schemaMismatch s!"unexpected non-terminal liveness '{liveRaw}' in run_status_index")
      let repo ← match RepoId.parse repoRaw with
        | .ok r => pure r
        | .error e => return .error (.codec e)
      let runId ← match RunId.parse runIdRaw with
        | .ok r => pure r
        | .error e => return .error (.codec e)
      match repoFilter? with
      | some expectedRepo =>
        if repo != expectedRepo then
          return .error (.schemaMismatch s!"run_status_index repo mismatch: expected '{expectedRepo.value}', got '{repo.value}'")
      | none => pure ()
      out := out ++ [{ repo, runId, branchName }]
    return .ok out

def probeRepoStatusOnDb (db : VandVFFI.Sqlite.DbHandle) (repo : RepoId) :
    IO (Except StoreError (List RunStatusView)) := do
  match ← querySql db
      "SELECT status_json FROM branch_status_index WHERE repo = ?1 ORDER BY branch_name ASC"
      #[.text repo.value] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List RunStatusView := []
    for row in rows do
      let raw ← match cellText "branch_status_index.status_json" row 0 with
        | .ok s => pure s
        | .error e => return .error e
      let view ← match decodeRunStatusViewJson raw with
        | .ok v => pure v
        | .error e => return .error (.codec e)
      out := out ++ [view]
    return .ok out

def probeFVMetricsOnDb (db : VandVFFI.Sqlite.DbHandle) (repo : RepoId) :
    IO (Except StoreError (Option PersistedFVSummary)) := do
  match ← querySql db
      "SELECT updated_seq_no, computed_at_ms, lifetime_json, rolling_json FROM fv_metrics_summary WHERE repo = ?1"
      #[.text repo.value] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .ok none
    | some row =>
      let seqNo ← match cellNat "fv_metrics_summary.updated_seq_no" row 0 with
        | .ok n => pure n
        | .error e => return .error e
      let computedAt ← match cellNat "fv_metrics_summary.computed_at_ms" row 1 with
        | .ok n => pure n
        | .error e => return .error e
      let lifeRaw ← match cellText "fv_metrics_summary.lifetime_json" row 2 with
        | .ok s => pure s
        | .error e => return .error e
      let rollRaw? ← match cellOptText "fv_metrics_summary.rolling_json" row 3 with
        | .ok s => pure s
        | .error e => return .error e
      let lifetime ← match decodeFVMetricsViewJson lifeRaw with
        | .ok m => pure m
        | .error e => return .error (.codec e)
      let rolling ← match rollRaw? with
        | none => pure none
        | some rRaw =>
          match decodeRollingFVMetricsViewJson rRaw with
          | .ok r => pure (some r)
          | .error e => return .error (.codec e)
      return .ok (some { updatedSeqNo := seqNo, computedAtMs := computedAt, lifetime, rolling })

def ReadOnlyStore.probeBranchStatus (ro : ReadOnlyStore) (repo : RepoId) (branchName : String) :
    IO (Except StoreError (Option RunStatusView)) :=
  probeBranchStatusOnDb ro.db repo branchName

def ReadOnlyStore.probeRunStatus (ro : ReadOnlyStore) (repo : RepoId) (runId : RunId) :
    IO (Except StoreError (Option RunStatusView)) :=
  probeRunStatusOnDb ro.db repo runId

def ReadOnlyStore.listNonTerminalRuns (ro : ReadOnlyStore) (repoFilter? : Option RepoId) :
    IO (Except StoreError (List NonTerminalRunRow)) :=
  listNonTerminalRunsOnDb ro.db repoFilter?

def ReadOnlyStore.probeRepoStatus (ro : ReadOnlyStore) (repo : RepoId) :
    IO (Except StoreError (List RunStatusView)) :=
  probeRepoStatusOnDb ro.db repo

def ReadOnlyStore.probeFVMetrics (ro : ReadOnlyStore) (repo : RepoId) :
    IO (Except StoreError (Option PersistedFVSummary)) :=
  probeFVMetricsOnDb ro.db repo

def inferPersistedOwnershipFromDb (db : VandVFFI.Sqlite.DbHandle) (repo : RepoId) :
    IO (Except StoreError (Option RepoOwnership)) := do
  match ← loadLatestSnapshotFromDb db repo with
  | .error e => return .error e
  | .ok (some snap) =>
    if snap.schemaVersion != currentSchemaVersion then
      return .error (.schemaMismatch s!"unsupported snapshot schema version {snap.schemaVersion}, expected {currentSchemaVersion}")
    else if snap.repo != repo || snap.state.ledger.repo != repo || snap.state.ledger.ownership.repo != repo then
      return .error (.schemaMismatch s!"persisted snapshot repo mismatch for '{repo.value}'")
    else
      return .ok (some snap.state.ledger.ownership)
  | .ok none =>
    match ← loadJournalEntriesFromDb db repo 0 with
    | .error e => return .error e
    | .ok entries =>
      match entries.findSome? fun e =>
        match e.event with
        | .enterChangeSet req => some (e.repo, req)
        | _ => none with
      | none => return .ok none
      | some (entryRepo, req) =>
        if entryRepo != repo || req.repo != repo || req.ownership.repo != repo then
          return .error (.schemaMismatch s!"persisted journal entry repo mismatch for '{repo.value}'")
        else
          return .ok (some req.ownership)

def ReadOnlyStore.inferPersistedOwnership (ro : ReadOnlyStore) (repo : RepoId) :
    IO (Except StoreError (Option RepoOwnership)) :=
  withReadTx ro.db (inferPersistedOwnershipFromDb ro.db repo)

def StoreHandle.inferPersistedOwnership (s : StoreHandle) (repo : RepoId) :
    IO (Except StoreError (Option RepoOwnership)) :=
  withReadTx s.db (inferPersistedOwnershipFromDb s.db repo)

def withReadOnlyStore {α : Type}
    (vandvHome : String)
    (dbRelName : String := defaultDbFileName)
    (action : ReadOnlyStore → IO (Except StoreError α)) : IO (Except StoreError α) := do
  match ← openReadOnly vandvHome dbRelName with
  | .error e => return .error e
  | .ok ro =>
    try
      action ro
    finally
      let _ ← ro.close

def probeBranchStatusReadOnly
    (vandvHome : String)
    (repo : RepoId)
    (branchName : String)
    (dbRelName : String := defaultDbFileName) : IO (Except StoreError (Option RunStatusView)) :=
  withReadOnlyStore vandvHome dbRelName fun ro => ro.probeBranchStatus repo branchName

def probeRunStatusReadOnly
    (vandvHome : String)
    (repo : RepoId)
    (runId : RunId)
    (dbRelName : String := defaultDbFileName) : IO (Except StoreError (Option RunStatusView)) :=
  withReadOnlyStore vandvHome dbRelName fun ro => ro.probeRunStatus repo runId

def probeRepoStatusReadOnly
    (vandvHome : String)
    (repo : RepoId)
    (dbRelName : String := defaultDbFileName) : IO (Except StoreError (List RunStatusView)) :=
  withReadOnlyStore vandvHome dbRelName fun ro => ro.probeRepoStatus repo

def probeFVMetricsReadOnly
    (vandvHome : String)
    (repo : RepoId)
    (dbRelName : String := defaultDbFileName) : IO (Except StoreError (Option PersistedFVSummary)) :=
  withReadOnlyStore vandvHome dbRelName fun ro => ro.probeFVMetrics repo

def cellOptNat (label : String) (row : Array SqlCell) (idx : Nat) : Except StoreError (Option Nat) :=
  match row[idx]? with
  | some .null => .ok none
  | some (.int n) =>
    if n.toInt >= 0 then .ok (some n.toInt.toNat)
    else .error (.schemaMismatch s!"negative INTEGER column at index {idx} for {label}")
  | _ => .error (.schemaMismatch s!"expected nullable INTEGER column at index {idx} for {label}")

def cellOptInt64 (label : String) (row : Array SqlCell) (idx : Nat) : Except StoreError (Option Int64) :=
  match row[idx]? with
  | some .null => .ok none
  | some (.int n) => .ok (some n)
  | _ => .error (.schemaMismatch s!"expected nullable INTEGER column at index {idx} for {label}")

def cellBoolInt (label : String) (row : Array SqlCell) (idx : Nat) : Except StoreError Bool :=
  match row[idx]? with
  | some (.int n) => .ok (n != 0)
  | _ => .error (.schemaMismatch s!"expected INTEGER boolean column at index {idx} for {label}")

def v1RequiredDomainTables : List String :=
  [ "domain_changesets"
  , "domain_changes"
  , "domain_run_swept_changes"
  , "domain_change_defects"
  , "domain_change_defect_attributions"
  , "domain_two_part_closures"
  , "domain_standing_closures"
  , "domain_churn_watermarks"
  , "domain_gate_escapes"
  , "domain_gate_escape_changes" ]

def v1MigrateDdlStatements : List String :=
  [ "CREATE TABLE IF NOT EXISTS migrated_domain_changesets (id TEXT PRIMARY KEY NOT NULL, repo_id TEXT NOT NULL, branch TEXT NOT NULL, default_branch TEXT NOT NULL, mode TEXT NOT NULL, pull_request TEXT, created_at INTEGER NOT NULL, updated_at INTEGER NOT NULL) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_changes (id TEXT PRIMARY KEY NOT NULL, repo_id TEXT NOT NULL, intent TEXT NOT NULL, authors_and_fixers_json TEXT NOT NULL, active_changeset_id TEXT, bundle_order INTEGER NOT NULL, created_at INTEGER NOT NULL, updated_at INTEGER NOT NULL) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_run_swept_changes (run_id TEXT NOT NULL, changeset_id TEXT NOT NULL, repo_id TEXT NOT NULL, change_id TEXT NOT NULL, PRIMARY KEY (run_id, change_id)) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_change_defects (id TEXT PRIMARY KEY NOT NULL, seq INTEGER NOT NULL, repo_id TEXT NOT NULL, defect_class TEXT NOT NULL, defect_scope TEXT NOT NULL, attributed_changes_json TEXT NOT NULL, origin_run_ids_json TEXT NOT NULL, root_causes_json TEXT NOT NULL, content_key TEXT NOT NULL, repair_introduced INTEGER NOT NULL, instance_closure_json TEXT, systemic_closure_json TEXT, settled INTEGER NOT NULL, created_at INTEGER NOT NULL, updated_at INTEGER NOT NULL) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_change_defect_attributions (defect_id TEXT NOT NULL, change_id TEXT NOT NULL, repo_id TEXT NOT NULL, PRIMARY KEY (defect_id, change_id)) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_two_part_closures (defect_id TEXT PRIMARY KEY NOT NULL, repo_id TEXT NOT NULL, defect_class TEXT NOT NULL, defect_scope TEXT NOT NULL, instance_closure_json TEXT NOT NULL, systemic_closure_json TEXT NOT NULL, created_at INTEGER NOT NULL, updated_at INTEGER NOT NULL) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_standing_closures (repo_id TEXT NOT NULL, defect_class TEXT NOT NULL, defect_scope TEXT NOT NULL, state TEXT NOT NULL, closure_json TEXT, seen_occurrences_json TEXT NOT NULL, watermark_json TEXT, churn_threshold INTEGER NOT NULL, clean_verifications INTEGER NOT NULL, last_reopen_rationale TEXT, updated_at INTEGER NOT NULL, PRIMARY KEY (repo_id, defect_class, defect_scope)) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_churn_watermarks (repo_id TEXT NOT NULL, defect_class TEXT NOT NULL, defect_scope TEXT NOT NULL, acknowledged_count INTEGER NOT NULL, acknowledged_by TEXT NOT NULL, rationale TEXT NOT NULL, updated_at INTEGER NOT NULL, PRIMARY KEY (repo_id, defect_class, defect_scope)) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_gate_escapes (id TEXT PRIMARY KEY NOT NULL, seq INTEGER NOT NULL, repo_id TEXT NOT NULL, changeset_id TEXT NOT NULL, defect_class TEXT NOT NULL, defect_scope TEXT NOT NULL, description TEXT NOT NULL, recorded_at INTEGER NOT NULL) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_domain_gate_escape_changes (escape_id TEXT NOT NULL, change_id TEXT NOT NULL, repo_id TEXT NOT NULL, PRIMARY KEY (escape_id, change_id)) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_v1_fv_telemetry (repo TEXT PRIMARY KEY NOT NULL, computed_at_ms INTEGER NOT NULL, dropped_yaml_blobs INTEGER NOT NULL, telemetry_json TEXT NOT NULL) WITHOUT ROWID"
  , "CREATE TABLE IF NOT EXISTS migrated_v1_receipts (source_fingerprint TEXT PRIMARY KEY NOT NULL, migrated_at_ms INTEGER NOT NULL, repo_count INTEGER NOT NULL, counts_json TEXT NOT NULL) WITHOUT ROWID" ]

def checkOptionalRoSidecar (path : String) : IO (Except StoreError Unit) := do
  match ← lstatPath path with
  | .error .notFound => return .ok ()
  | .error e => return .error (.posix e)
  | .ok st =>
    if st.kind == .symlink then return .error (.posix .symlinkRefused)
    else if st.kind != .file then return .error (.posix .modeMismatch)
    else return .ok ()

def validateV1SourceDbPath (rawPath : String) : IO (Except StoreError String) := do
  if rawPath.isEmpty || rawPath.endsWith "/" ||
     rawPath.toList.contains (Char.ofNat 0) || hasForbiddenControl rawPath false then
    return .error (.invalidArg s!"unsafe v1 source database path '{rawPath}'")
  if (rawPath.splitOn "/").contains ".." then
    return .error (.invalidArg s!"path traversal '..' refused in v1 source path '{rawPath}'")
  match ← lstatPath rawPath with
  | .error .notFound => return .error .notFound
  | .error e => return .error (.posix e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posix .symlinkRefused)
    else if st.kind != .file then
      return .error (.posix .modeMismatch)
    else
      let parent := parentDirOf rawPath
      match ← lstatPath parent with
      | .error e => return .error (.posix e)
      | .ok pSt =>
        if pSt.kind == .symlink then
          return .error (.posix .symlinkRefused)
        else if pSt.kind != .dir then
          return .error (.posix .modeMismatch)
        else
          match ← resolveConfined parent rawPath with
          | .error e => return .error (.posix e)
          | .ok confined =>
            match ← checkOptionalRoSidecar (confined ++ "-wal") with
            | .error e => return .error e
            | .ok () =>
              match ← checkOptionalRoSidecar (confined ++ "-shm") with
              | .error e => return .error e
              | .ok () => return .ok confined

def v1TableExists (db : VandVFFI.Sqlite.DbHandle) (tableName : String) : IO (Except StoreError Bool) := do
  match ← querySql db "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = ?1" #[.text tableName] with
  | .error e => return .error e
  | .ok rows => return .ok (!rows.isEmpty)

def v1TableColumns (db : VandVFFI.Sqlite.DbHandle) (tableName : String) : IO (Except StoreError (List String)) := do
  match ← querySql db ("PRAGMA table_info(" ++ tableName ++ ")") #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut cols : List String := []
    for row in rows do
      match cellText (tableName ++ ".col") row 1 with
      | .ok name => cols := cols ++ [name]
      | .error e => return .error e
    return .ok cols

def v1OptColExpr (cols : List String) (colName presentExpr missingExpr : String) : String :=
  if cols.contains colName then presentExpr else missingExpr ++ " AS " ++ colName

def loadV1ChangeSetsDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1ChangeSetRow)) := do
  match ← querySql db
      "SELECT id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at FROM domain_changesets ORDER BY repo_id ASC, created_at ASC, id ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1ChangeSetRow := []
    for r in rows do
      match cellText "cs.id" r 0, cellText "cs.repo_id" r 1, cellText "cs.branch" r 2,
            cellText "cs.default_branch" r 3, cellText "cs.mode" r 4, cellOptText "cs.pull_request" r 5,
            cellNat "cs.created_at" r 6, cellNat "cs.updated_at" r 7 with
      | .ok id, .ok repoId, .ok branch, .ok defaultBranch, .ok mode, .ok pullRequest, .ok createdAt, .ok updatedAt =>
        out := out ++ [{ id, repoId, branch, defaultBranch, mode, pullRequest, createdAt, updatedAt }]
      | .error e, _, _, _, _, _, _, _ | _, .error e, _, _, _, _, _, _
      | _, _, .error e, _, _, _, _, _ | _, _, _, .error e, _, _, _, _
      | _, _, _, _, .error e, _, _, _ | _, _, _, _, _, .error e, _, _
      | _, _, _, _, _, _, .error e, _ | _, _, _, _, _, _, _, .error e => return .error e
    return .ok out

def loadV1ChangesDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1ChangeRow)) := do
  match ← querySql db
      "SELECT id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at FROM domain_changes ORDER BY repo_id ASC, created_at ASC, id ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1ChangeRow := []
    for r in rows do
      match cellText "ch.id" r 0, cellText "ch.repo_id" r 1, cellText "ch.intent" r 2,
            cellText "ch.authors" r 3, cellOptText "ch.active_cs" r 4, cellNat "ch.bundle_order" r 5,
            cellNat "ch.created_at" r 6, cellNat "ch.updated_at" r 7 with
      | .ok id, .ok repoId, .ok intent, .ok authorsAndFixersJson, .ok activeChangeSetId, .ok bundleOrder, .ok createdAt, .ok updatedAt =>
        out := out ++ [{ id, repoId, intent, authorsAndFixersJson, activeChangeSetId, bundleOrder, createdAt, updatedAt }]
      | .error e, _, _, _, _, _, _, _ | _, .error e, _, _, _, _, _, _
      | _, _, .error e, _, _, _, _, _ | _, _, _, .error e, _, _, _, _
      | _, _, _, _, .error e, _, _, _ | _, _, _, _, _, .error e, _, _
      | _, _, _, _, _, _, .error e, _ | _, _, _, _, _, _, _, .error e => return .error e
    return .ok out

def loadV1RunSweptChangesDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1RunSweptChangeRow)) := do
  match ← querySql db
      "SELECT run_id, changeset_id, repo_id, change_id FROM domain_run_swept_changes ORDER BY repo_id ASC, run_id ASC, change_id ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1RunSweptChangeRow := []
    for r in rows do
      match cellText "sw.run_id" r 0, cellText "sw.changeset_id" r 1, cellText "sw.repo_id" r 2, cellText "sw.change_id" r 3 with
      | .ok runId, .ok changeSetId, .ok repoId, .ok changeId =>
        out := out ++ [{ runId, changeSetId, repoId, changeId }]
      | .error e, _, _, _ | _, .error e, _, _ | _, _, .error e, _ | _, _, _, .error e => return .error e
    return .ok out

def decodeV1DefectRowCells (r : Array SqlCell) : Except StoreError V1ChangeDefectRow := do
  let seq ← cellNat "def.seq" r 0
  let id ← cellText "def.id" r 1
  let repoId ← cellText "def.repo_id" r 2
  let defectClass ← cellText "def.defect_class" r 3
  let defectScope ← cellText "def.defect_scope" r 4
  let attributedChangesJson ← cellText "def.attributed_changes_json" r 5
  let originRunIdsJson ← cellText "def.origin_run_ids_json" r 6
  let rootCausesJson ← cellText "def.root_causes_json" r 7
  let contentKey ← cellText "def.content_key" r 8
  let repairIntroduced ← cellBoolInt "def.repair_introduced" r 9
  let instanceClosureJson ← cellOptText "def.instance_closure_json" r 10
  let systemicClosureJson ← cellOptText "def.systemic_closure_json" r 11
  let settled ← cellBoolInt "def.settled" r 12
  let createdAt ← cellNat "def.created_at" r 13
  let updatedAt ← cellNat "def.updated_at" r 14
  .ok
    { seq, id, repoId, defectClass, defectScope, attributedChangesJson, originRunIdsJson,
      rootCausesJson, contentKey, repairIntroduced, instanceClosureJson, systemicClosureJson,
      settled, createdAt, updatedAt }

def loadV1ChangeDefectsDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1ChangeDefectRow)) := do
  match ← querySql db
      "SELECT seq, id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at FROM domain_change_defects ORDER BY repo_id ASC, seq ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1ChangeDefectRow := []
    for r in rows do
      match decodeV1DefectRowCells r with
      | .ok item => out := out ++ [item]
      | .error e => return .error e
    return .ok out

def loadV1DefectAttributionsDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1DefectAttributionRow)) := do
  match ← querySql db
      "SELECT defect_id, change_id FROM domain_change_defect_attributions ORDER BY defect_id ASC, change_id ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1DefectAttributionRow := []
    for r in rows do
      match cellText "att.defect_id" r 0, cellText "att.change_id" r 1 with
      | .ok defectId, .ok changeId => out := out ++ [{ defectId, changeId }]
      | .error e, _ | _, .error e => return .error e
    return .ok out

def loadV1TwoPartClosuresDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1TwoPartClosureRow)) := do
  match ← querySql db
      "SELECT defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at FROM domain_two_part_closures ORDER BY repo_id ASC, defect_id ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1TwoPartClosureRow := []
    for r in rows do
      match cellText "tpc.defect_id" r 0, cellText "tpc.repo_id" r 1, cellText "tpc.defect_class" r 2,
            cellText "tpc.defect_scope" r 3, cellText "tpc.ic" r 4, cellText "tpc.sc" r 5,
            cellNat "tpc.created_at" r 6, cellNat "tpc.updated_at" r 7 with
      | .ok defectId, .ok repoId, .ok defectClass, .ok defectScope, .ok instanceClosureJson, .ok systemicClosureJson, .ok createdAt, .ok updatedAt =>
        out := out ++ [{ defectId, repoId, defectClass, defectScope, instanceClosureJson, systemicClosureJson, createdAt, updatedAt }]
      | .error e, _, _, _, _, _, _, _ | _, .error e, _, _, _, _, _, _
      | _, _, .error e, _, _, _, _, _ | _, _, _, .error e, _, _, _, _
      | _, _, _, _, .error e, _, _, _ | _, _, _, _, _, .error e, _, _
      | _, _, _, _, _, _, .error e, _ | _, _, _, _, _, _, _, .error e => return .error e
    return .ok out

def decodeV1StandingRowCells (r : Array SqlCell) : Except StoreError V1StandingClosureRow := do
  let repoId ← cellText "sc.repo_id" r 0
  let defectClass ← cellText "sc.defect_class" r 1
  let defectScope ← cellText "sc.defect_scope" r 2
  let state ← cellText "sc.state" r 3
  let closureJson ← cellOptText "sc.closure_json" r 4
  let seenOccurrencesJson ← cellText "sc.seen_occurrences_json" r 5
  let watermarkJson ← cellOptText "sc.watermark_json" r 6
  let churnThreshold ← cellNat "sc.churn_threshold" r 7
  let cleanVerifications ← cellNat "sc.clean_verifications" r 8
  let lastReopenRationale ← cellOptText "sc.last_reopen_rationale" r 9
  let updatedAt ← cellNat "sc.updated_at" r 10
  .ok
    { repoId, defectClass, defectScope, state, closureJson, seenOccurrencesJson,
      watermarkJson, churnThreshold, cleanVerifications, lastReopenRationale, updatedAt }

def loadV1StandingClosuresDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1StandingClosureRow)) := do
  match ← querySql db
      "SELECT repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at FROM domain_standing_closures ORDER BY repo_id ASC, defect_class ASC, defect_scope ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1StandingClosureRow := []
    for r in rows do
      match decodeV1StandingRowCells r with
      | .ok item => out := out ++ [item]
      | .error e => return .error e
    return .ok out

def loadV1ChurnWatermarksDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1ChurnWatermarkRow)) := do
  match ← querySql db
      "SELECT repo_id, defect_class, defect_scope, acknowledged_count, acknowledged_by, rationale, updated_at FROM domain_churn_watermarks ORDER BY repo_id ASC, defect_class ASC, defect_scope ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1ChurnWatermarkRow := []
    for r in rows do
      match cellText "wm.repo_id" r 0, cellText "wm.defect_class" r 1, cellText "wm.defect_scope" r 2,
            cellNat "wm.acknowledged_count" r 3, cellText "wm.acknowledged_by" r 4,
            cellText "wm.rationale" r 5, cellNat "wm.updated_at" r 6 with
      | .ok repoId, .ok defectClass, .ok defectScope, .ok acknowledgedCount, .ok acknowledgedBy, .ok rationale, .ok updatedAt =>
        out := out ++ [{ repoId, defectClass, defectScope, acknowledgedCount, acknowledgedBy, rationale, updatedAt }]
      | .error e, _, _, _, _, _, _ | _, .error e, _, _, _, _, _
      | _, _, .error e, _, _, _, _ | _, _, _, .error e, _, _, _
      | _, _, _, _, .error e, _, _ | _, _, _, _, _, .error e, _
      | _, _, _, _, _, _, .error e => return .error e
    return .ok out

def loadV1GateEscapesDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1GateEscapeRow)) := do
  match ← querySql db
      "SELECT seq, id, repo_id, changeset_id, defect_class, defect_scope, description, recorded_at FROM domain_gate_escapes ORDER BY repo_id ASC, recorded_at ASC, seq ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1GateEscapeRow := []
    for r in rows do
      match cellNat "ge.seq" r 0, cellText "ge.id" r 1, cellText "ge.repo_id" r 2,
            cellText "ge.changeset_id" r 3, cellText "ge.defect_class" r 4, cellText "ge.defect_scope" r 5,
            cellText "ge.description" r 6, cellNat "ge.recorded_at" r 7 with
      | .ok seq, .ok id, .ok repoId, .ok changeSetId, .ok defectClass, .ok defectScope, .ok description, .ok recordedAt =>
        out := out ++ [{ seq, id, repoId, changeSetId, defectClass, defectScope, description, recordedAt }]
      | .error e, _, _, _, _, _, _, _ | _, .error e, _, _, _, _, _, _
      | _, _, .error e, _, _, _, _, _ | _, _, _, .error e, _, _, _, _
      | _, _, _, _, .error e, _, _, _ | _, _, _, _, _, .error e, _, _
      | _, _, _, _, _, _, .error e, _ | _, _, _, _, _, _, _, .error e => return .error e
    return .ok out

def loadV1GateEscapeChangesDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1GateEscapeChangeRow)) := do
  match ← querySql db
      "SELECT escape_id, change_id FROM domain_gate_escape_changes ORDER BY escape_id ASC, change_id ASC" #[] with
  | .error e => return .error e
  | .ok rows =>
    let mut out : List V1GateEscapeChangeRow := []
    for r in rows do
      match cellText "gec.escape_id" r 0, cellText "gec.change_id" r 1 with
      | .ok escapeId, .ok changeId => out := out ++ [{ escapeId, changeId }]
      | .error e, _ | _, .error e => return .error e
    return .ok out

def loadV1OptionalReposDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1RepoRow)) := do
  match ← v1TableExists db "repos" with
  | .error e => return .error e
  | .ok false => return .ok []
  | .ok true =>
    let cols ← match ← v1TableColumns db "repos" with | .ok c => pure c | .error e => return .error e
    if !cols.contains "id" || !cols.contains "upstream_url" then
      return .ok []
    let sql :=
      "SELECT id, " ++
      v1OptColExpr cols "working_path" "COALESCE(working_path, '')" "''" ++ ", " ++
      "COALESCE(upstream_url, ''), " ++
      v1OptColExpr cols "default_branch" "COALESCE(default_branch, 'main')" "'main'" ++ ", " ++
      v1OptColExpr cols "created_at" "COALESCE(created_at, 0)" "0" ++
      " FROM repos ORDER BY id ASC"
    match ← querySql db sql #[] with
    | .error e => return .error e
    | .ok rows =>
      let mut out : List V1RepoRow := []
      for r in rows do
        match cellText "repos.id" r 0, cellText "repos.working_path" r 1, cellText "repos.upstream_url" r 2,
              cellText "repos.default_branch" r 3, cellNat "repos.created_at" r 4 with
        | .ok id, .ok workingPath, .ok upstreamUrl, .ok defaultBranch, .ok createdAt =>
          out := out ++ [{ id, workingPath, upstreamUrl, defaultBranch, createdAt }]
        | .error e, _, _, _, _ | _, .error e, _, _, _ | _, _, .error e, _, _ | _, _, _, .error e, _ | _, _, _, _, .error e =>
          return .error e
      return .ok out

def decodeV1RunRowCells (r : Array SqlCell) : Except StoreError V1RunRow := do
  let id ← cellText "runs.id" r 0
  let repoId ← cellText "runs.repo_id" r 1
  let branch ← cellText "runs.branch" r 2
  let headSha ← cellText "runs.head_sha" r 3
  let submittedHeadSha ← cellOptText "runs.submitted_head_sha" r 4
  let status ← cellText "runs.status" r 5
  let prUrl ← cellOptText "runs.pr_url" r 6
  let prState ← cellOptText "runs.pr_state" r 7
  let ciReadyAt ← cellOptNat "runs.ci_ready_at" r 8
  let parkedMs ← cellNat "runs.parked_ms" r 9
  let localOnly ← cellBoolInt "runs.local_only" r 10
  let changeSetId ← cellOptText "runs.changeset_id" r 11
  let createdAt ← cellNat "runs.created_at" r 12
  let updatedAt ← cellNat "runs.updated_at" r 13
  .ok
    { id, repoId, branch, headSha, submittedHeadSha, status, prUrl, prState,
      ciReadyAt, parkedMs, localOnly, changeSetId, createdAt, updatedAt }

def loadV1OptionalRunsDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1RunRow)) := do
  match ← v1TableExists db "runs" with
  | .error e => return .error e
  | .ok false => return .ok []
  | .ok true =>
    let cols ← match ← v1TableColumns db "runs" with | .ok c => pure c | .error e => return .error e
    let sql :=
      "SELECT id, repo_id, branch, head_sha, " ++
      v1OptColExpr cols "submitted_head_sha" "submitted_head_sha" "NULL" ++ ", status, " ++
      v1OptColExpr cols "pr_url" "pr_url" "NULL" ++ ", " ++
      v1OptColExpr cols "pr_state" "pr_state" "NULL" ++ ", " ++
      v1OptColExpr cols "ci_ready_at" "ci_ready_at" "NULL" ++ ", " ++
      v1OptColExpr cols "parked_ms" "COALESCE(parked_ms, 0)" "0" ++ ", " ++
      v1OptColExpr cols "local_only" "COALESCE(local_only, 0)" "0" ++ ", " ++
      v1OptColExpr cols "changeset_id" "changeset_id" "NULL" ++
      ", created_at, updated_at FROM runs ORDER BY repo_id ASC, created_at ASC, id ASC"
    match ← querySql db sql #[] with
    | .error e => return .error e
    | .ok rows =>
      let mut out : List V1RunRow := []
      for r in rows do
        match decodeV1RunRowCells r with
        | .ok item => out := out ++ [item]
        | .error e => return .error e
      return .ok out

def loadV1OptionalStepResultsDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1StepResultRow)) := do
  match ← v1TableExists db "step_results" with
  | .error e => return .error e
  | .ok false => return .ok []
  | .ok true =>
    let cols ← match ← v1TableColumns db "step_results" with | .ok c => pure c | .error e => return .error e
    let sql :=
      "SELECT id, run_id, step_name, step_order, status, exit_code, duration_ms, findings_json, " ++
      v1OptColExpr cols "carried_from" "carried_from" "NULL" ++
      " FROM step_results ORDER BY run_id ASC, step_order ASC, id ASC"
    match ← querySql db sql #[] with
    | .error e => return .error e
    | .ok rows =>
      let mut out : List V1StepResultRow := []
      for r in rows do
        match cellText "sr.id" r 0, cellText "sr.run_id" r 1, cellText "sr.step_name" r 2,
              cellNat "sr.step_order" r 3, cellText "sr.status" r 4, cellOptInt64 "sr.exit_code" r 5,
              cellOptNat "sr.duration_ms" r 6, cellOptText "sr.findings_json" r 7, cellOptText "sr.carried_from" r 8 with
        | .ok id, .ok runId, .ok stepName, .ok stepOrder, .ok status, .ok exitCode, .ok durationMs, .ok findingsJson, .ok carriedFrom =>
          out := out ++ [{ id, runId, stepName, stepOrder, status, exitCode, durationMs, findingsJson, carriedFrom }]
        | .error e, _, _, _, _, _, _, _, _ | _, .error e, _, _, _, _, _, _, _
        | _, _, .error e, _, _, _, _, _, _ | _, _, _, .error e, _, _, _, _, _
        | _, _, _, _, .error e, _, _, _, _ | _, _, _, _, _, .error e, _, _, _
        | _, _, _, _, _, _, .error e, _, _ | _, _, _, _, _, _, _, .error e, _
        | _, _, _, _, _, _, _, _, .error e => return .error e
      return .ok out

def loadV1OptionalStepRoundsDb (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError (List V1StepRoundRow × Nat)) := do
  match ← v1TableExists db "step_rounds" with
  | .error e => return .error e
  | .ok false => return .ok ([], 0)
  | .ok true =>
    let cols ← match ← v1TableColumns db "step_rounds" with | .ok c => pure c | .error e => return .error e
    let sql :=
      "SELECT step_result_id, round, trigger_type, findings_json, " ++
      v1OptColExpr cols "fix_summary" "fix_summary" "NULL" ++
      ", duration_ms FROM step_rounds ORDER BY step_result_id ASC, round ASC"
    let rounds ← match ← querySql db sql #[] with
      | .error e => return .error e
      | .ok rows =>
        let mut out : List V1StepRoundRow := []
        for r in rows do
          match cellText "rnd.step_result_id" r 0, cellNat "rnd.round" r 1, cellText "rnd.trigger_type" r 2,
                cellOptText "rnd.findings_json" r 3, cellOptText "rnd.fix_summary" r 4, cellNat "rnd.duration_ms" r 5 with
          | .ok stepResultId, .ok round, .ok triggerType, .ok findingsJson, .ok fixSummary, .ok durationMs =>
            out := out ++ [{ stepResultId, round, triggerType, findingsJson, fixSummary, durationMs }]
          | .error e, _, _, _, _, _ | _, .error e, _, _, _, _ | _, _, .error e, _, _, _
          | _, _, _, .error e, _, _ | _, _, _, _, .error e, _ | _, _, _, _, _, .error e =>
            return .error e
        pure out
    let hasGlobal := cols.contains "global_config_yaml"
    let hasRepo := cols.contains "repo_config_yaml"
    let blobCount ←
      if hasGlobal || hasRepo then
        let whereClause :=
          if hasGlobal && hasRepo then "global_config_yaml IS NOT NULL OR repo_config_yaml IS NOT NULL"
          else if hasGlobal then "global_config_yaml IS NOT NULL"
          else "repo_config_yaml IS NOT NULL"
        match ← querySql db ("SELECT COUNT(*) FROM step_rounds WHERE " ++ whereClause) #[] with
        | .error e => return .error e
        | .ok rs =>
          match rs[0]? with
          | none => pure 0
          | some row =>
            match cellNat "step_rounds.blob_count" row 0 with
            | .ok n => pure n
            | .error e => return .error e
      else
        pure 0
    return .ok (rounds, blobCount)

def v1MaxStageFileBytes : UInt64 := 268435456

def readRegularBytesNoFollowBounded (path : String) (maxBytes : UInt64) :
    IO (Except StoreError ByteArray) := do
  match ← lstatPath path with
  | .error .notFound => return .error .notFound
  | .error e => return .error (.posix e)
  | .ok stBefore =>
    if stBefore.kind == .symlink then return .error (.posix .symlinkRefused)
    else if stBefore.kind != .file then return .error (.posix .modeMismatch)
    else if stBefore.size > maxBytes then
      return .error (.invalidArg s!"file '{path}' exceeds max migration size ({maxBytes} bytes)")
    else
      match ← openReadOnlyNoFollow path with
      | .error e => return .error (.posix e)
      | .ok fd =>
        try
          match ← verifyFdInode fd path with
          | .error e => return .error (.posix e)
          | .ok () =>
            let readRes : Except StoreError ByteArray ←
              try
                let bs ← IO.FS.readBinFile (System.FilePath.mk path)
                pure (.ok bs)
              catch e =>
                pure (.error (.invalidArg s!"failed reading '{path}': {e}"))
            match readRes with
            | .error e => return .error e
            | .ok bytes =>
              match ← verifyFdInode fd path with
              | .error e => return .error (.posix e)
              | .ok () =>
                if bytes.size.toUInt64 > maxBytes then
                  return .error (.invalidArg s!"file '{path}' exceeds max migration size ({maxBytes} bytes)")
                return .ok bytes
        finally
          let _ ← closeFd fd

def writeStagedFile0600 (path : String) (bytes : ByteArray) : IO (Except StoreError Unit) := do
  match ← openFile0600 path true true with
  | .error e => return .error (.posix e)
  | .ok fd =>
    try
      let wRes : Except StoreError Unit ←
        try
          IO.FS.writeBinFile (System.FilePath.mk path) bytes
          pure (.ok ())
        catch e =>
          pure (.error (.invalidArg s!"failed writing staged copy '{path}': {e}"))
      match wRes with
      | .error e => return .error e
      | .ok () =>
        match ← verifyFdInode fd path with
        | .error e => return .error (.posix e)
        | .ok () => return .ok ()
    finally
      let _ ← closeFd fd

def validateStageTmpBase (raw? : Option String) : Except StoreError String :=
  match raw? with
  | none => .ok "/tmp"
  | some raw =>
    if raw.isEmpty then
      .ok "/tmp"
    else if raw.toList.contains (Char.ofNat 0) || hasForbiddenControl raw false || !raw.startsWith "/" then
      .error (.invalidArg "invalid TMPDIR: must be an absolute control-free path")
    else
      let cleanBase :=
        let rev := raw.toList.reverse.dropWhile (· == '/')
        if rev.isEmpty then "/" else String.ofList rev.reverse
      if cleanBase == "/" || (cleanBase.splitOn "/").contains ".." then
        .error (.invalidArg "invalid TMPDIR: must not be '/' or contain '..' segments")
      else
        .ok cleanBase

def createEphemeralV1StageDir : IO (Except StoreError String) := do
  let cleanBase ← match validateStageTmpBase (← IO.getEnv "TMPDIR") with
    | .ok b => pure b
    | .error e => return .error e
  let pid ← getPid
  let rnd ← IO.rand 0 0xFFFFFF
  let stageDir := joinPath cleanBase s!"vandv-v1-stage-{pid}-{rnd}"
  match ← mkdir0700 stageDir false with
  | .error e => return .error (.posix e)
  | .ok () =>
    match ← checkLocalFs stageDir with
    | .error e =>
      try IO.FS.removeDirAll (System.FilePath.mk stageDir) catch _ => pure ()
      return .error (.posix e)
    | .ok () =>
      match ← resolveConfined stageDir stageDir with
      | .error e =>
        try IO.FS.removeDirAll (System.FilePath.mk stageDir) catch _ => pure ()
        return .error (.posix e)
      | .ok resolved => return .ok resolved

def loadV1DumpFromHandle (db : VandVFFI.Sqlite.DbHandle) : IO (Except StoreError V1DatabaseDump) :=
  withReadTx db do
    for tbl in v1RequiredDomainTables do
      match ← v1TableExists db tbl with
      | .error e => return .error e
      | .ok false => return .error (.schemaMismatch s!"source v1 database is missing required table '{tbl}'")
      | .ok true => pure ()
    let changeSets ← match ← loadV1ChangeSetsDb db with | .ok x => pure x | .error e => return .error e
    let changes ← match ← loadV1ChangesDb db with | .ok x => pure x | .error e => return .error e
    let runSweptChanges ← match ← loadV1RunSweptChangesDb db with | .ok x => pure x | .error e => return .error e
    let changeDefects ← match ← loadV1ChangeDefectsDb db with | .ok x => pure x | .error e => return .error e
    let defectAttributions ← match ← loadV1DefectAttributionsDb db with | .ok x => pure x | .error e => return .error e
    let twoPartClosures ← match ← loadV1TwoPartClosuresDb db with | .ok x => pure x | .error e => return .error e
    let standingClosures ← match ← loadV1StandingClosuresDb db with | .ok x => pure x | .error e => return .error e
    let churnWatermarks ← match ← loadV1ChurnWatermarksDb db with | .ok x => pure x | .error e => return .error e
    let gateEscapes ← match ← loadV1GateEscapesDb db with | .ok x => pure x | .error e => return .error e
    let gateEscapeChanges ← match ← loadV1GateEscapeChangesDb db with | .ok x => pure x | .error e => return .error e
    let repos ← match ← loadV1OptionalReposDb db with | .ok x => pure x | .error e => return .error e
    let runs ← match ← loadV1OptionalRunsDb db with | .ok x => pure x | .error e => return .error e
    let stepResults ← match ← loadV1OptionalStepResultsDb db with | .ok x => pure x | .error e => return .error e
    let (stepRounds, droppedYamlBlobCount) ← match ← loadV1OptionalStepRoundsDb db with
      | .ok x => pure x | .error e => return .error e
    return .ok
      { repos, changeSets, changes, runSweptChanges, changeDefects, defectAttributions,
        twoPartClosures, standingClosures, churnWatermarks, gateEscapes, gateEscapeChanges,
        runs, stepResults, stepRounds, droppedYamlBlobCount }

def loadV1DatabaseWithBytesReadOnly (sourceDbPath : String) :
    IO (Except StoreError (String × V1DatabaseDump × ByteArray × Option ByteArray)) := do
  let confinedPath ← match ← validateV1SourceDbPath sourceDbPath with
    | .ok p => pure p
    | .error e => return .error e
  let dbBytes ← match ← readRegularBytesNoFollowBounded confinedPath v1MaxStageFileBytes with
    | .ok bs => pure bs
    | .error e => return .error e
  let walPath := confinedPath ++ "-wal"
  let walBytes? ← match ← lstatPath walPath with
    | .error .notFound => pure none
    | .error e => return .error (.posix e)
    | .ok wst =>
      if wst.kind == .symlink then return .error (.posix .symlinkRefused)
      else if wst.kind != .file then return .error (.posix .modeMismatch)
      else if wst.size == 0 then pure none
      else
        match ← readRegularBytesNoFollowBounded walPath v1MaxStageFileBytes with
        | .ok wbs => pure (some wbs)
        | .error e => return .error e
  let stageDir ← match ← createEphemeralV1StageDir with
    | .ok d => pure d
    | .error e => return .error e
  try
    let stagedDb := joinPath stageDir "source.sqlite3"
    match ← writeStagedFile0600 stagedDb dbBytes with
    | .error e => return .error e
    | .ok () => pure ()
    if let some wbs := walBytes? then
      match ← writeStagedFile0600 (stagedDb ++ "-wal") wbs with
      | .error e => return .error e
      | .ok () => pure ()
      let (rwPacked, rwMsg, rwHandle?) ← VandVFFI.Sqlite.openRw stagedDb
      match decodeFfiStatus rwPacked rwMsg, rwHandle? with
      | .error e, _ => return .error e
      | .ok (), none => return .error (.sqlite 9 0 "staged WAL recovery returned empty handle")
      | .ok (), some rwDb =>
        let _ ← closeRawDb rwDb
    let (packed, msg, handle?) ← VandVFFI.Sqlite.openRo stagedDb
    match decodeFfiStatus packed msg, handle? with
    | .error e, _ => return .error e
    | .ok (), none => return .error (.sqlite 9 0 "openRo returned empty handle")
    | .ok (), some db =>
      try
        match ← loadV1DumpFromHandle db with
        | .error e => return .error e
        | .ok dump => return .ok (confinedPath, dump, dbBytes, walBytes?)
      finally
        let _ ← closeRawDb db
  finally
    try IO.FS.removeDirAll (System.FilePath.mk stageDir) catch _ => pure ()

def loadV1DatabaseReadOnly (sourceDbPath : String) : IO (Except StoreError V1DatabaseDump) := do
  match ← loadV1DatabaseWithBytesReadOnly sourceDbPath with
  | .ok (_, dump, _, _) => return .ok dump
  | .error e => return .error e

def upsertV1PlanCoreTablesInTx (db : VandVFFI.Sqlite.DbHandle) (plan : V1RepoMigrationPlan) :
    IO (Except StoreError Unit) := do
  for cs in plan.changeSets do
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
        #[.text cs.id, .text cs.repoId, .text cs.branch, .text cs.defaultBranch, .text cs.mode,
          sqlOptStr cs.pullRequest, sqlNat cs.createdAt, sqlNat cs.updatedAt] with
    | .error e => return .error e | .ok () => pure ()
  for ch in plan.changes do
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
        #[.text ch.id, .text ch.repoId, .text ch.intent, .text ch.authorsAndFixersJson,
          sqlOptStr ch.activeChangeSetId, sqlNat ch.bundleOrder, sqlNat ch.createdAt, sqlNat ch.updatedAt] with
    | .error e => return .error e | .ok () => pure ()
  for sw in plan.runSweptChanges do
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES (?1, ?2, ?3, ?4)"
        #[.text sw.runId, .text sw.changeSetId, .text sw.repoId, .text sw.changeId] with
    | .error e => return .error e | .ok () => pure ()
  for d in plan.changeDefects do
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_change_defects (id, seq, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14, ?15)"
        #[.text d.id, sqlNat d.seq, .text d.repoId, .text d.defectClass, .text d.defectScope,
          .text d.attributedChangesJson, .text d.originRunIdsJson, .text d.rootCausesJson,
          .text d.contentKey, sqlBool d.repairIntroduced, sqlOptStr d.instanceClosureJson,
          sqlOptStr d.systemicClosureJson, sqlBool d.settled, sqlNat d.createdAt, sqlNat d.updatedAt] with
    | .error e => return .error e | .ok () => pure ()
  for a in plan.defectAttributions do
    let attRepoId :=
      match plan.changeDefects.find? (fun d => d.id == a.defectId) with
      | some d => d.repoId
      | none => plan.repo.value
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_change_defect_attributions (defect_id, change_id, repo_id) VALUES (?1, ?2, ?3)"
        #[.text a.defectId, .text a.changeId, .text attRepoId] with
    | .error e => return .error e | .ok () => pure ()
  return .ok ()

def upsertV1PlanClosureAndEscapeTablesInTx (db : VandVFFI.Sqlite.DbHandle) (plan : V1RepoMigrationPlan) :
    IO (Except StoreError Unit) := do
  for t in plan.twoPartClosures do
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_two_part_closures (defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
        #[.text t.defectId, .text t.repoId, .text t.defectClass, .text t.defectScope,
          .text t.instanceClosureJson, .text t.systemicClosureJson, sqlNat t.createdAt, sqlNat t.updatedAt] with
    | .error e => return .error e | .ok () => pure ()
  for s in plan.standingClosures do
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_standing_closures (repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11)"
        #[.text s.repoId, .text s.defectClass, .text s.defectScope, .text s.state,
          sqlOptStr s.closureJson, .text s.seenOccurrencesJson, sqlOptStr s.watermarkJson,
          sqlNat s.churnThreshold, sqlNat s.cleanVerifications, sqlOptStr s.lastReopenRationale, sqlNat s.updatedAt] with
    | .error e => return .error e | .ok () => pure ()
  for w in plan.churnWatermarks do
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_churn_watermarks (repo_id, defect_class, defect_scope, acknowledged_count, acknowledged_by, rationale, updated_at) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)"
        #[.text w.repoId, .text w.defectClass, .text w.defectScope, sqlNat w.acknowledgedCount,
          .text w.acknowledgedBy, .text w.rationale, sqlNat w.updatedAt] with
    | .error e => return .error e | .ok () => pure ()
  for g in plan.gateEscapes do
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_gate_escapes (id, seq, repo_id, changeset_id, defect_class, defect_scope, description, recorded_at) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
        #[.text g.id, sqlNat g.seq, .text g.repoId, .text g.changeSetId, .text g.defectClass,
          .text g.defectScope, .text g.description, sqlNat g.recordedAt] with
    | .error e => return .error e | .ok () => pure ()
  for gc in plan.gateEscapeChanges do
    let escRepoId :=
      match plan.gateEscapes.find? (fun g => g.id == gc.escapeId) with
      | some g => g.repoId
      | none => plan.repo.value
    match ← execSql db
        "INSERT OR REPLACE INTO migrated_domain_gate_escape_changes (escape_id, change_id, repo_id) VALUES (?1, ?2, ?3)"
        #[.text gc.escapeId, .text gc.changeId, .text escRepoId] with
    | .error e => return .error e | .ok () => pure ()
  return .ok ()

def queryMigratedRepoCount (db : VandVFFI.Sqlite.DbHandle) (tableName rawRepoId : String) :
    IO (Except StoreError Nat) := do
  match ← querySql db ("SELECT COUNT(*) FROM " ++ tableName ++ " WHERE repo_id = ?1") #[.text rawRepoId] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .ok 0
    | some row => return cellNat (tableName ++ ".count") row 0

def readMigratedRepoTableCountsInTx (db : VandVFFI.Sqlite.DbHandle) (rawRepoId : String) :
    IO (Except StoreError V1TableCounts) := do
  let c0 ← match ← queryMigratedRepoCount db "migrated_domain_changesets" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c1 ← match ← queryMigratedRepoCount db "migrated_domain_changes" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c2 ← match ← queryMigratedRepoCount db "migrated_domain_run_swept_changes" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c3 ← match ← queryMigratedRepoCount db "migrated_domain_change_defects" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c4 ← match ← queryMigratedRepoCount db "migrated_domain_change_defect_attributions" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c5 ← match ← queryMigratedRepoCount db "migrated_domain_two_part_closures" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c6 ← match ← queryMigratedRepoCount db "migrated_domain_standing_closures" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c7 ← match ← queryMigratedRepoCount db "migrated_domain_churn_watermarks" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c8 ← match ← queryMigratedRepoCount db "migrated_domain_gate_escapes" rawRepoId with | .ok n => pure n | .error e => return .error e
  let c9 ← match ← queryMigratedRepoCount db "migrated_domain_gate_escape_changes" rawRepoId with | .ok n => pure n | .error e => return .error e
  return .ok
    { domainChangeSets := c0
      domainChanges := c1
      domainRunSweptChanges := c2
      domainChangeDefects := c3
      domainChangeDefectAttributions := c4
      domainTwoPartClosures := c5
      domainStandingClosures := c6
      domainChurnWatermarks := c7
      domainGateEscapes := c8
      domainGateEscapeChanges := c9 }

def readMigratedRepoTableCountsForRawIdsInTx (db : VandVFFI.Sqlite.DbHandle) (rawRepoIds : List String) :
    IO (Except StoreError V1TableCounts) := do
  let mut total : V1TableCounts := {}
  for rawRepoId in rawRepoIds.eraseDups do
    match ← readMigratedRepoTableCountsInTx db rawRepoId with
    | .error e => return .error e
    | .ok c => total := V1TableCounts.add total c
  return .ok total

structure V1MigrationCommitResult where
  idempotentReplay : Bool
  destinationCounts : V1TableCounts
  perRepoDestCounts : List (RepoId × V1TableCounts)
  perRepoDestFV : List (RepoId × V1PerChangeFVTelemetry)
  deriving @[expose] DecidableEq, @[expose] Repr

def verifyMigratedRepoInTx
    (db : VandVFFI.Sqlite.DbHandle)
    (plan : V1RepoMigrationPlan)
    (hasLiveJournal : Bool) : IO (Except StoreError (V1TableCounts × V1PerChangeFVTelemetry)) := do
  let destCounts ← match ← readMigratedRepoTableCountsForRawIdsInTx db plan.rawRepoIds with
    | .ok c => pure c | .error e => return .error e
  if destCounts != plan.tableCounts then
    return .error (.schemaMismatch s!"parity discrepancy on migrated 10-table counts for repo '{plan.repo.value}'")
  if !hasLiveJournal then
    match ← loadLatestSnapshotFromDb db plan.repo with
    | .error e => return .error e
    | .ok none => return .error (.schemaMismatch s!"missing migrated snapshot for repo '{plan.repo.value}'")
    | .ok (some persistedSnap) =>
      match validatePersistedSnapshot plan.ownership persistedSnap with
      | .error e => return .error (.rehydration e)
      | .ok validSnap =>
        if validSnap != plan.snapshot then
          return .error (.schemaMismatch s!"migrated snapshot round-trip parity mismatch for repo '{plan.repo.value}'")
    match ← probeFVMetricsOnDb db plan.repo with
    | .error e => return .error e
    | .ok none => return .error (.schemaMismatch s!"missing migrated fv_metrics_summary for repo '{plan.repo.value}'")
    | .ok (some summary) =>
      if summary.rolling != some plan.rollingFV then
        return .error (.schemaMismatch s!"rolling 7d/30d FV parity mismatch in fv_metrics_summary for repo '{plan.repo.value}'")
  match ← querySql db "SELECT telemetry_json FROM migrated_v1_fv_telemetry WHERE repo = ?1" #[.text plan.repo.value] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .error (.schemaMismatch s!"missing migrated_v1_fv_telemetry for repo '{plan.repo.value}'")
    | some row =>
      match cellText "migrated_v1_fv_telemetry.telemetry_json" row 0 with
      | .error e => return .error e
      | .ok rawJson =>
        match decodeV1PerChangeFVTelemetryJson rawJson with
        | .error e => return .error (.codec e)
        | .ok destTel =>
          if destTel != plan.perChangeFV then
            return .error (.schemaMismatch s!"per-Change FV telemetry parity mismatch for repo '{plan.repo.value}'")
          return .ok (destCounts, destTel)

def commitV1MigrationAtomicWithHook
    (vandvHome : String)
    (sourceFingerprint : String)
    (expectedSourceCounts : V1TableCounts)
    (plans : List V1RepoMigrationPlan)
    (droppedYamlBlobs : Nat)
    (nowMs : Nat)
    (dbRelName : String := defaultDbFileName)
    (beforeVerifyHook : Option (IO (Except StoreError Unit)) := none) :
    IO (Except StoreError V1MigrationCommitResult) := do
  match ← openReadWrite vandvHome dbRelName {} with
  | .error e => return .error e
  | .ok store =>
    try
      withImmediateTx store.db do
        for stmt in v1MigrateDdlStatements do
          match ← execSql store.db stmt #[] with
          | .error e => return .error e | .ok () => pure ()
        let alreadyPresent ← match ← querySql store.db
            "SELECT 1 FROM migrated_v1_receipts WHERE source_fingerprint = ?1" #[.text sourceFingerprint] with
          | .error e => return .error e
          | .ok rows => pure (!rows.isEmpty)
        let mut liveJournalRepos : List RepoId := []
        for plan in plans do
          match validatePersistedSnapshot plan.ownership plan.snapshot with
          | .error e => return .error (.rehydration e)
          | .ok _ => pure ()
          let jCount ← match ← querySql store.db
              "SELECT COUNT(*) FROM journal_entries WHERE repo = ?1" #[.text plan.repo.value] with
            | .error e => return .error e
            | .ok rows =>
              match rows[0]? with
              | none => pure 0
              | some row =>
                match cellNat "journal_entries.count" row 0 with
                | .ok n => pure n | .error e => return .error e
          if jCount > 0 && !alreadyPresent then
            return .error (.constraint s!"destination already contains live vandv journal history for repo '{plan.repo.value}'")
          if jCount > 0 then
            liveJournalRepos := liveJournalRepos ++ [plan.repo]
          match ← upsertV1PlanCoreTablesInTx store.db plan with
          | .error e => return .error e | .ok () => pure ()
          match ← upsertV1PlanClosureAndEscapeTablesInTx store.db plan with
          | .error e => return .error e | .ok () => pure ()
          if jCount == 0 then
            match ← persistSnapshotInTx store.db plan.snapshot.state nowMs store.config.maxSnapshotsPerRepo with
            | .error e => return .error e | .ok () => pure ()
            match ← syncStatusIndexesInTx store.db plan.snapshot.state none with
            | .error e => return .error e | .ok () => pure ()
            match ← upsertRollingFVInTx store.db plan.snapshot.state plan.rollingFV nowMs with
            | .error e => return .error e | .ok () => pure ()
          match ← execSql store.db
              "INSERT OR REPLACE INTO migrated_v1_fv_telemetry (repo, computed_at_ms, dropped_yaml_blobs, telemetry_json) VALUES (?1, ?2, ?3, ?4)"
              #[.text plan.repo.value, sqlNat nowMs, sqlNat droppedYamlBlobs,
                .text (encodeV1PerChangeFVTelemetryJson plan.perChangeFV)] with
          | .error e => return .error e | .ok () => pure ()
        match ← execSql store.db
            "INSERT OR REPLACE INTO migrated_v1_receipts (source_fingerprint, migrated_at_ms, repo_count, counts_json) VALUES (?1, ?2, ?3, ?4)"
            #[.text sourceFingerprint, sqlNat nowMs, sqlNat plans.length,
              .text (renderJson (encodeV1TableCounts expectedSourceCounts))] with
        | .error e => return .error e | .ok () => pure ()
        match beforeVerifyHook with
        | none => pure ()
        | some hook =>
          match ← hook with
          | .error e => return .error e | .ok () => pure ()
        let mut totalDest : V1TableCounts := {}
        let mut perRepoCounts : List (RepoId × V1TableCounts) := []
        let mut perRepoFV : List (RepoId × V1PerChangeFVTelemetry) := []
        for plan in plans do
          match ← verifyMigratedRepoInTx store.db plan (liveJournalRepos.contains plan.repo) with
          | .error e => return .error e
          | .ok (dCounts, dTel) =>
            totalDest := V1TableCounts.add totalDest dCounts
            perRepoCounts := perRepoCounts ++ [(plan.repo, dCounts)]
            perRepoFV := perRepoFV ++ [(plan.repo, dTel)]
        if totalDest != expectedSourceCounts then
          return .error (.schemaMismatch "aggregate source vs destination 10-table row count discrepancy")
        return .ok
          { idempotentReplay := alreadyPresent
            destinationCounts := totalDest
            perRepoDestCounts := perRepoCounts
            perRepoDestFV := perRepoFV }
    finally
      let _ ← store.close

def commitV1MigrationAtomic
    (vandvHome : String)
    (sourceFingerprint : String)
    (expectedSourceCounts : V1TableCounts)
    (plans : List V1RepoMigrationPlan)
    (droppedYamlBlobs : Nat)
    (nowMs : Nat)
    (dbRelName : String := defaultDbFileName) :
    IO (Except StoreError V1MigrationCommitResult) :=
  commitV1MigrationAtomicWithHook vandvHome sourceFingerprint expectedSourceCounts plans droppedYamlBlobs nowMs dbRelName none

def probeMigratedTableCountsReadOnly
    (vandvHome : String)
    (rawRepoIds : List String)
    (dbRelName : String := defaultDbFileName) : IO (Except StoreError V1TableCounts) :=
  withReadOnlyStore vandvHome dbRelName fun ro => do
    match ← v1TableExists ro.db "migrated_domain_changesets" with
    | .error e => return .error e
    | .ok false => return .ok {}
    | .ok true =>
      let mut total : V1TableCounts := {}
      for rawRepo in rawRepoIds do
        match ← readMigratedRepoTableCountsInTx ro.db rawRepo with
        | .error e => return .error e
        | .ok c => total := V1TableCounts.add total c
      return .ok total

end VandVShell.Store
