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
        let candidate := joinPath vandvHome dbRelName
        match ← lstatPath candidate with
        | .error .notFound => return .error .notFound
        | .error e => return .error (.posix e)
        | .ok fileSt =>
          if fileSt.kind == .symlink then
            return .error (.posix .symlinkRefused)
          else if fileSt.kind != .file then
            return .error (.posix .modeMismatch)
          else
            match ← resolveConfined vandvHome candidate with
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
                  match ← resolveConfined vandvHome vandvHome with
                  | .error e =>
                    let _ ← closeRawDb db
                    return .error (.posix e)
                  | .ok resolvedHome =>
                    return .ok ⟨db, resolvedHome, confinedDbPath⟩

def eventRunId? : PersistedEvent → Option RunId
  | .enterChangeSet req => some req.runId
  | .reviewStepReported rid _ => some rid
  | .verifyStepReported rid _ => some rid
  | .pass1AutoEditReported rid _ _ _ _ _ _ => some rid
  | .cleanStepCompleted rid _ _ => some rid
  | .submitClosureProposals rid _ => some rid
  | .ownerDecided rid? _ => rid?
  | .ejectChange rid _ _ => some rid
  | .effectCompleted key _ => some key.runId
  | .reconcilePendingEffect key _ => some key.runId
  | .resumeInterruptedStep rid _ _ => some rid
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
      "SELECT status_json FROM run_status_index WHERE repo = ?1 AND run_id = ?2"
      #[.text repo.value, .text runId.value] with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .ok none
    | some row =>
      match cellText "run_status_index.status_json" row 0 with
      | .error e => return .error e
      | .ok raw =>
        match decodeRunStatusViewJson raw with
        | .error e => return .error (.codec e)
        | .ok view => return .ok (some view)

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

def ReadOnlyStore.probeRepoStatus (ro : ReadOnlyStore) (repo : RepoId) :
    IO (Except StoreError (List RunStatusView)) :=
  probeRepoStatusOnDb ro.db repo

def ReadOnlyStore.probeFVMetrics (ro : ReadOnlyStore) (repo : RepoId) :
    IO (Except StoreError (Option PersistedFVSummary)) :=
  probeFVMetricsOnDb ro.db repo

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

end VandVShell.Store
