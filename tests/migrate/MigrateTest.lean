module

import VandVCore
import VandVShell.Git
import VandVShell.Locks
import VandVShell.Migrate
import VandVShell.Posix
import VandVShell.Store

open VandVCore
open VandVShell
open VandVShell.Posix

def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"MigrateTest FAILED: {msg}")

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    failTest label

def requireEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    failTest s!"{label}: expected {reprStr expected}, got {reprStr actual}"

def expectJson (label raw : String) : IO JsonValue :=
  match parseJson raw with
  | .ok v => pure v
  | .error e => failTest s!"{label}: invalid JSON ({e.format}): {raw}"

def expectObj (label : String) (v : JsonValue) : IO (List (String × JsonValue)) :=
  match v.asObject? with
  | some es => pure es
  | none => failTest s!"{label}: expected JSON object, got {renderJson v}"

def expectField (label : String) (es : List (String × JsonValue)) (k : String) : IO JsonValue :=
  match jsonFindEntry es k with
  | some v => pure v
  | none => failTest s!"{label}: missing field '{k}'"

def expectStrField (label : String) (es : List (String × JsonValue)) (k : String) : IO String := do
  match ← expectField label es k with
  | .str s => pure s
  | other => failTest s!"{label}.{k}: expected string, got {renderJson other}"

def expectBoolField (label : String) (es : List (String × JsonValue)) (k : String) : IO Bool := do
  match ← expectField label es k with
  | .bool b => pure b
  | other => failTest s!"{label}.{k}: expected bool, got {renderJson other}"

def expectNatField (label : String) (es : List (String × JsonValue)) (k : String) : IO Nat := do
  match ← expectField label es k with
  | .num n =>
    if n.exponent == 0 && n.mantissa >= 0 then pure n.mantissa.toNat
    else failTest s!"{label}.{k}: expected nat, got {renderJson (.num n)}"
  | other => failTest s!"{label}.{k}: expected nat, got {renderJson other}"

def expectArrField (label : String) (es : List (String × JsonValue)) (k : String) : IO (List JsonValue) := do
  match ← expectField label es k with
  | .arr xs => pure xs
  | other => failTest s!"{label}.{k}: expected array, got {renderJson other}"

def hasSubstr (haystack needle : String) : Bool :=
  needle.isEmpty || (haystack.splitOn needle).length > 1

def requireJsonErrorContains (label : String) (out : IO.Process.Output) (needle : String) : IO Unit := do
  requireTrue s!"{label}: expected non-zero exit" (out.exitCode != 0)
  let es ← expectObj label (← expectJson label out.stdout)
  requireEq (label ++ ".ok") (← expectBoolField label es "ok") false
  let errMsg ← expectStrField label es "error"
  if !hasSubstr errMsg needle then
    failTest s!"{label}: expected error containing '{needle}', got '{errMsg}'"

def pathExists (p : String) : IO Bool :=
  System.FilePath.pathExists (System.FilePath.mk p)

def writeText (path content : String) : IO Unit := do
  let fp := System.FilePath.mk path
  if let some parent := fp.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile fp content

def runProc
    (cmd : String)
    (args : Array String)
    (cwd? : Option String := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output
    { cmd := cmd
      args := args
      cwd := cwd?.map System.FilePath.mk
      env := env }

def runVandv
    (vandvBin : String)
    (args : Array String)
    (vandvHome : String)
    (cwd? : Option String := none) : IO IO.Process.Output :=
  runProc vandvBin args cwd? #[("VANDV_HOME", some vandvHome)]

def runGitChecked (dir : String) (args : Array String) : IO String := do
  let out ← runProc "git" (#["-C", dir] ++ args) none
    #[ ("GIT_CONFIG_NOSYSTEM", some "1")
     , ("GIT_CONFIG_GLOBAL", some "/dev/null")
     , ("GIT_TERMINAL_PROMPT", some "0")
     , ("GIT_DIR", none)
     , ("GIT_WORK_TREE", none)
     , ("GIT_OBJECT_DIRECTORY", none)
     , ("GIT_ALTERNATE_OBJECT_DIRECTORIES", none) ]
  if out.exitCode != 0 then
    failTest s!"git {reprStr args} in {dir} failed ({out.exitCode}): {out.stderr}"
  pure out.stdout

def makeSymlink (target linkPath : String) : IO Unit := do
  let out ← runProc "ln" #["-s", target, linkPath]
  if out.exitCode != 0 then
    failTest s!"ln -s {target} {linkPath} failed: {out.stderr}"

def fileSha256 (path : String) : IO String := do
  let bs ← IO.FS.readBinFile (System.FilePath.mk path)
  pure (Locks.sha256BytesHex bs)

def setFileReadOnly0400 (path : String) : IO Unit := do
  IO.setAccessRights (System.FilePath.mk path)
    { user := { read := true }, group := {}, other := {} }

def setDirReadOnly0500 (path : String) : IO Unit := do
  IO.setAccessRights (System.FilePath.mk path)
    { user := { read := true, execution := true }, group := {}, other := {} }

def setDirWritable0700 (path : String) : IO Unit := do
  IO.setAccessRights (System.FilePath.mk path)
    { user := { read := true, write := true, execution := true }, group := {}, other := {} }

def checkTableCountsObj (label : String) (v : JsonValue)
    (cs ch sw defC att tpc sc wm ge gec : Nat) : IO Unit := do
  let es ← expectObj label v
  requireEq (label ++ ".domain_changesets") (← expectNatField label es "domain_changesets") cs
  requireEq (label ++ ".domain_changes") (← expectNatField label es "domain_changes") ch
  requireEq (label ++ ".domain_run_swept_changes") (← expectNatField label es "domain_run_swept_changes") sw
  requireEq (label ++ ".domain_change_defects") (← expectNatField label es "domain_change_defects") defC
  requireEq (label ++ ".domain_change_defect_attributions") (← expectNatField label es "domain_change_defect_attributions") att
  requireEq (label ++ ".domain_two_part_closures") (← expectNatField label es "domain_two_part_closures") tpc
  requireEq (label ++ ".domain_standing_closures") (← expectNatField label es "domain_standing_closures") sc
  requireEq (label ++ ".domain_churn_watermarks") (← expectNatField label es "domain_churn_watermarks") wm
  requireEq (label ++ ".domain_gate_escapes") (← expectNatField label es "domain_gate_escapes") ge
  requireEq (label ++ ".domain_gate_escape_changes") (← expectNatField label es "domain_gate_escape_changes") gec

def checkWindowObj (label : String) (v : JsonValue)
    (changes defs rep esc clean wallSum avgWall : Nat) : IO Unit := do
  let es ← expectObj label v
  requireEq (label ++ ".changes_entered") (← expectNatField label es "changes_entered") changes
  requireEq (label ++ ".confirmed_defects") (← expectNatField label es "confirmed_defects") defs
  requireEq (label ++ ".repair_rounds") (← expectNatField label es "repair_rounds") rep
  requireEq (label ++ ".gate_escapes") (← expectNatField label es "gate_escapes") esc
  requireEq (label ++ ".first_pass_clean_changes") (← expectNatField label es "first_pass_clean_changes") clean
  requireEq (label ++ ".total_in_gate_wall_ms") (← expectNatField label es "total_in_gate_wall_ms") wallSum
  requireEq (label ++ ".avg_in_gate_wall_ms") (← expectNatField label es "avg_in_gate_wall_ms") avgWall

def initGitRepoWithRemote (dir remoteUrl : String) : IO Unit := do
  IO.FS.createDirAll (System.FilePath.mk dir)
  let _ ← runGitChecked dir #["init", "-q", "-b", "main"]
  let _ ← runGitChecked dir #["config", "user.name", "Fixture Tester"]
  let _ ← runGitChecked dir #["config", "user.email", "tester@example.test"]
  let _ ← runGitChecked dir #["remote", "add", "origin", remoteUrl]

def testCliArgValidation (vandvBin workDir : String) : IO Unit := do
  let home := workDir ++ "/home-args"
  let capsOut ← runVandv vandvBin #["capabilities", "--json"] home
  requireEq "capabilities exit" capsOut.exitCode 0
  let capsEs ← expectObj "capabilities" (← expectJson "capabilities" capsOut.stdout)
  let cmds ← expectArrField "capabilities" capsEs "commands"
  requireTrue "capabilities lists migrate" (cmds.contains (.str "migrate"))

  let noSub ← runVandv vandvBin #["migrate"] home
  requireEq "migrate missing subcommand exit 2" noSub.exitCode 2
  let dbNoFrom ← runVandv vandvBin #["migrate", "db"] home
  requireEq "migrate db missing --from exit 2" dbNoFrom.exitCode 2
  let cfgNoFrom ← runVandv vandvBin #["migrate", "config"] home
  requireEq "migrate config missing --from exit 2" cfgNoFrom.exitCode 2
  let waitFlag ← runVandv vandvBin #["migrate", "db", "--from", "x", "--wait"] home
  requireEq "migrate db --wait exit 2" waitFlag.exitCode 2
  let dupFrom ← runVandv vandvBin #["migrate", "config", "--from", "a", "--from", "b"] home
  requireEq "migrate config duplicate --from exit 2" dupFrom.exitCode 2

def testWalSourceReadOnlyIsolation (vandvBin fixturesDir workDir : String) : IO Unit := do
  let asOfStr := "1770000000000"
  let roDir := workDir ++ "/ro-wal-src-dir"
  IO.FS.createDirAll (System.FilePath.mk roDir)
  let roDb := roDir ++ "/v1_valid.sqlite3"
  IO.FS.writeBinFile (System.FilePath.mk roDb)
    (← IO.FS.readBinFile (System.FilePath.mk (fixturesDir ++ "/v1_valid.sqlite3")))
  setFileReadOnly0400 roDb
  let roSha ← fileSha256 roDb
  setDirReadOnly0500 roDir
  try
    let dryHome := workDir ++ "/home-wal-ro-dry"
    let out ← runVandv vandvBin #["migrate", "db", "--from", roDb, "--dry-run", "--as-of-ms", asOfStr, "--json"] dryHome
    requireEq s!"0500 RO dir WAL dry-run exit (out={out.stdout}, err={out.stderr})" out.exitCode 0
    requireTrue "0500 RO dir WAL dry-run creates zero files in VANDV_HOME" (!(← pathExists dryHome))
    requireTrue "0500 RO dir has zero -shm sidecar" (!(← pathExists (roDb ++ "-shm")))
    requireTrue "0500 RO dir has zero -wal sidecar" (!(← pathExists (roDb ++ "-wal")))
    requireEq "0500 RO dir source sha unchanged" (← fileSha256 roDb) roSha
  finally
    setDirWritable0700 roDir

  let liveWalDir := workDir ++ "/ro-wal-live-dir"
  IO.FS.createDirAll (System.FilePath.mk liveWalDir)
  let liveWalDb := liveWalDir ++ "/v1_wal_live.sqlite3"
  let liveWalSidecar := liveWalDb ++ "-wal"
  IO.FS.writeBinFile (System.FilePath.mk liveWalDb)
    (← IO.FS.readBinFile (System.FilePath.mk (fixturesDir ++ "/v1_wal_live.sqlite3")))
  IO.FS.writeBinFile (System.FilePath.mk liveWalSidecar)
    (← IO.FS.readBinFile (System.FilePath.mk (fixturesDir ++ "/v1_wal_live.sqlite3-wal")))
  setFileReadOnly0400 liveWalDb
  setFileReadOnly0400 liveWalSidecar
  let liveDbSha ← fileSha256 liveWalDb
  let liveWalSha ← fileSha256 liveWalSidecar
  setDirReadOnly0500 liveWalDir
  try
    let walHome := workDir ++ "/home-wal-live"
    let wOut ← runVandv vandvBin #["migrate", "db", "--from", liveWalDb, "--as-of-ms", asOfStr, "--json"] walHome
    requireEq s!"live uncheckpointed WAL import exit (out={wOut.stdout}, err={wOut.stderr})" wOut.exitCode 0
    let wEs ← expectObj "wal-live" (← expectJson "wal-live" wOut.stdout)
    checkTableCountsObj "wal-live.destination_counts" (← expectField "wal-live" wEs "destination_counts") 2 2 2 0 0 0 0 0 0 0
    let wBakEs ← expectObj "wal-live.backup" (← expectField "wal-live" wEs "backup")
    let wBakPath ← expectStrField "wal-live.backup" wBakEs "path"
    let wBakSha ← expectStrField "wal-live.backup" wBakEs "sha256"
    let wWalBakPath ← expectStrField "wal-live.backup" wBakEs "wal_path"
    let wWalBakSha ← expectStrField "wal-live.backup" wBakEs "wal_sha256"
    requireEq "wal-live fresh source backup sha matches source DB" wBakSha liveDbSha
    requireEq "wal-live fresh source wal backup sha matches source -wal" wWalBakSha liveWalSha
    match ← lstatPath wBakPath with
    | .ok st => requireEq "wal-live backup mode 0600" (st.mode &&& 0o777) 0o600
    | .error e => failTest s!"lstat wal-live backup failed: {reprStr e}"
    match ← lstatPath wWalBakPath with
    | .ok wst => requireEq "wal-live wal backup mode 0600" (wst.mode &&& 0o777) 0o600
    | .error e => failTest s!"lstat wal-live wal backup failed: {reprStr e}"
    requireTrue "live WAL RO dir has zero -shm created" (!(← pathExists (liveWalDb ++ "-shm")))
    requireEq "live WAL source DB sha unchanged" (← fileSha256 liveWalDb) liveDbSha
    requireEq "live WAL source -wal sha unchanged" (← fileSha256 liveWalSidecar) liveWalSha
  finally
    setDirWritable0700 liveWalDir

def testMigrateDbDryRunLiveBackupAndLocks (vandvBin fixturesDir workDir fixtureBin : String) : IO Unit := do
  let wrDir := workDir ++ "/writable-wal-src-dir"
  IO.FS.createDirAll (System.FilePath.mk wrDir)
  let srcDb := wrDir ++ "/v1_valid.sqlite3"
  IO.FS.writeBinFile (System.FilePath.mk srcDb)
    (← IO.FS.readBinFile (System.FilePath.mk (fixturesDir ++ "/v1_valid.sqlite3")))
  setFileReadOnly0400 srcDb
  let origSha ← fileSha256 srcDb
  let asOfStr := "1770000000000"

  let dryHome := workDir ++ "/home-dry"
  let dryJsonOut ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--dry-run", "--as-of-ms", asOfStr, "--json"] dryHome
  requireEq s!"dry-run json exit (out={dryJsonOut.stdout}, err={dryJsonOut.stderr})" dryJsonOut.exitCode 0
  requireTrue "dry-run creates zero files in VANDV_HOME" (!(← pathExists dryHome))
  requireTrue "writable source dir has ZERO -shm created after dry-run" (!(← pathExists (srcDb ++ "-shm")))
  requireTrue "writable source dir has ZERO -wal created after dry-run" (!(← pathExists (srcDb ++ "-wal")))
  let dryEs ← expectObj "dry-run" (← expectJson "dry-run" dryJsonOut.stdout)
  requireEq "dry_run true" (← expectBoolField "dry-run" dryEs "dry_run") true
  requireEq "dry parity_ok" (← expectBoolField "dry-run" dryEs "parity_ok") true
  requireEq "dry repo_count" (← expectNatField "dry-run" dryEs "repo_count") 2
  requireEq "dry dropped_yaml_config_blobs" (← expectNatField "dry-run" dryEs "dropped_yaml_config_blobs") 2
  checkTableCountsObj "dry.source_counts" (← expectField "dry-run" dryEs "source_counts") 5 6 6 4 4 4 4 1 1 1
  checkTableCountsObj "dry.destination_counts" (← expectField "dry-run" dryEs "destination_counts") 5 6 6 4 4 4 4 1 1 1

  let dryToonOut ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--dry-run", "--as-of-ms", asOfStr] dryHome
  requireEq "dry-run toon exit" dryToonOut.exitCode 0
  requireTrue "dry-run toon contains parity_ok: true" (hasSubstr dryToonOut.stdout "parity_ok: true")
  requireTrue "dry-run toon still creates zero files" (!(← pathExists dryHome))
  requireEq "source DB sha unchanged after dry-run" (← fileSha256 srcDb) origSha

  let liveHome := workDir ++ "/home-live"
  let liveOut ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--as-of-ms", asOfStr, "--json"] liveHome
  requireEq s!"live migrate exit (out={liveOut.stdout}, err={liveOut.stderr})" liveOut.exitCode 0
  requireTrue "writable source dir has ZERO -shm created after live migrate" (!(← pathExists (srcDb ++ "-shm")))
  requireTrue "writable source dir has ZERO -wal created after live migrate" (!(← pathExists (srcDb ++ "-wal")))
  let liveEs ← expectObj "live" (← expectJson "live" liveOut.stdout)
  requireEq "live dry_run false" (← expectBoolField "live" liveEs "dry_run") false
  requireEq "live parity_ok" (← expectBoolField "live" liveEs "parity_ok") true
  requireEq "live idempotent_replay false" (← expectBoolField "live" liveEs "idempotent_replay") false
  let freshBakEs ← expectObj "live.backup" (← expectField "live" liveEs "backup")
  let freshBakPath ← expectStrField "live.backup" freshBakEs "path"
  let freshBakSha ← expectStrField "live.backup" freshBakEs "sha256"
  requireEq "live fresh source backup sha matches source DB" freshBakSha origSha
  let freshBakBytes ← IO.FS.readBinFile (System.FilePath.mk freshBakPath)
  let srcOrigBytes ← IO.FS.readBinFile (System.FilePath.mk srcDb)
  requireTrue "live fresh source backup bytes match source DB byte-for-byte" (freshBakBytes == srcOrigBytes)
  match ← lstatPath freshBakPath with
  | .error e => failTest s!"lstat fresh source backup failed: {reprStr e}"
  | .ok st =>
    requireEq "fresh source backup is regular file" st.kind .file
    requireEq "fresh source backup mode is 0600" (st.mode &&& 0o777) 0o600
  let freshBakEntries ← (System.FilePath.mk (liveHome ++ "/backups")).readDir
  requireTrue "zero leftover .tmp files in fresh backups dir"
    (freshBakEntries.toList.all fun e => !(hasSubstr e.fileName ".tmp."))
  requireEq "live dropped_yaml_config_blobs" (← expectNatField "live" liveEs "dropped_yaml_config_blobs") 2
  checkTableCountsObj "live.source_counts" (← expectField "live" liveEs "source_counts") 5 6 6 4 4 4 4 1 1 1
  checkTableCountsObj "live.destination_counts" (← expectField "live" liveEs "destination_counts") 5 6 6 4 4 4 4 1 1 1
  requireEq "source DB sha unchanged after live migrate" (← fileSha256 srcDb) origSha

  let perRepo ← expectArrField "live" liveEs "per_repo"
  let (repoAJson, repoBJson) ←
    match perRepo with
    | [r0, r1] => pure (r0, r1)
    | _ => failTest s!"expected 2 per_repo entries, got {perRepo.length}"
  let repoAEs ← expectObj "per_repo[0]" repoAJson
  requireEq "repoA name" (← expectStrField "repoA" repoAEs "repo") "acme/service-a"
  let ownersA ← expectArrField "repoA" repoAEs "owners"
  requireTrue "repoA owners includes coord-1" (ownersA.contains (.str "coord-1"))
  requireTrue "repoA owners includes owner-1" (ownersA.contains (.str "owner-1"))
  requireEq "repoA counts_match" (← expectBoolField "repoA" repoAEs "counts_match") true
  requireEq "repoA fv_match" (← expectBoolField "repoA" repoAEs "fv_match") true
  let repoAFvEs ← expectObj "repoA.destination_fv" (← expectField "repoA" repoAEs "destination_fv")
  checkWindowObj "repoA.window_7d" (← expectField "repoA.fv" repoAFvEs "window_7d") 2 2 2 0 1 60000 30000
  checkWindowObj "repoA.window_30d" (← expectField "repoA.fv" repoAFvEs "window_30d") 3 4 3 1 1 90000 30000
  checkWindowObj "repoA.lifetime" (← expectField "repoA.fv" repoAFvEs "lifetime") 4 4 3 1 2 105000 26250

  let repoBEs ← expectObj "per_repo[1]" repoBJson
  requireEq "repoB name" (← expectStrField "repoB" repoBEs "repo") "acme/service-b"
  let ownersBJson ← expectArrField "repoB" repoBEs "owners"
  let ownersBStrs ← ownersBJson.mapM fun v =>
    match v with
    | .str s => pure s
    | other => failTest s!"repoB.owners expected string, got {renderJson other}"
  let ownersBNel ← match decodeActorList "repoB.owners" ownersBStrs with
    | .ok nel => pure nel
    | .error e => failTest (reprStr e)
  let repoBFvEs ← expectObj "repoB.destination_fv" (← expectField "repoB" repoBEs "destination_fv")
  checkWindowObj "repoB.window_7d" (← expectField "repoB.fv" repoBFvEs "window_7d") 2 0 0 0 1 18000 9000

  let repoAId ← match RepoId.parse "acme/service-a" with | .ok r => pure r | .error e => failTest (reprStr e)
  let repoBId ← match RepoId.parse "acme/service-b" with | .ok r => pure r | .error e => failTest (reprStr e)
  let coord1 ← match ActorId.parse "coord-1" with | .ok a => pure a | .error e => failTest (reprStr e)
  let owner1 ← match ActorId.parse "owner-1" with | .ok a => pure a | .error e => failTest (reprStr e)
  let ownA : RepoOwnership :=
    { repo := repoAId, owners := { head := coord1, tail := [owner1] }, humanOnlyGovernance := false }
  match ← Store.withReadOnlyStore liveHome Store.defaultDbFileName (fun ro => Store.rehydrateRepoStateReadOnly ro ownA) with
  | .error e => failTest s!"rehydrate migrated acme/service-a failed: {reprStr e}"
  | .ok stA =>
    requireEq "rehydrated sm1 count" stA.ledger.sm1.length 4
    requireEq "rehydrated passed changesets" stA.ledger.passedChangeSets.length 3
    requireEq "rehydrated service-a pass1CleanChangeSets" stA.ledger.pass1CleanChangeSets 1
    requireEq "rehydrated gate escapes" stA.ledger.gateEscapes.length 1
    requireEq "rehydrated change authors" stA.ledger.changeAuthors.length 4

  let ownB : RepoOwnership :=
    { repo := repoBId, owners := ownersBNel, humanOnlyGovernance := false }
  match ← Store.withReadOnlyStore liveHome Store.defaultDbFileName (fun ro => Store.rehydrateRepoStateReadOnly ro ownB) with
  | .error e => failTest s!"rehydrate migrated acme/service-b failed: {reprStr e}"
  | .ok stB =>
    requireEq "rehydrated service-b passed changesets" stB.ledger.passedChangeSets.length 2
    requireEq "rehydrated service-b pass1CleanChangeSets excludes direct edit" stB.ledger.pass1CleanChangeSets 1
    let chgBId ← match ChangeId.parse "chg-b-7d" with | .ok c => pure c | .error e => failTest (reprStr e)
    let unknownActor ← match ActorId.parse "v1-unknown-author" with | .ok a => pure a | .error e => failTest (reprStr e)
    match stB.ledger.changeAuthors.find? (fun p => p.1 == chgBId) with
    | some (_, authors) => requireEq "empty v1 authors maps to v1-unknown-author" authors.head unknownActor
    | none => failTest "missing chg-b-7d in rehydrated service-b authors"

  let repoBDir := workDir ++ "/repo-b-stats"
  initGitRepoWithRemote repoBDir "https://github.com/acme/service-b.git"
  let statsBOut ← runVandv vandvBin #["stats", "--fv", "--repo", repoBDir, "--json"] liveHome
  requireEq s!"stats --fv service-b exit (stderr={statsBOut.stderr})" statsBOut.exitCode 0
  let statsBEs ← expectObj "statsB" (← expectJson "statsB" statsBOut.stdout)
  let lifeBEs ← expectObj "statsB.lifetime" (← expectField "statsB" statsBEs "lifetime")
  requireEq "statsB pass1_clean_changesets" (← expectNatField "statsB.lifetime" lifeBEs "pass1_clean_changesets") 1

  let histOut ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--dry-run", "--as-of-ms", "1768800000000", "--json"] dryHome
  requireEq s!"historical as-of-ms dry-run exit (err={histOut.stderr})" histOut.exitCode 0
  let histEs ← expectObj "hist" (← expectJson "hist" histOut.stdout)
  let histPerRepo ← expectArrField "hist" histEs "per_repo"
  let histRepoA ← match histPerRepo with | r0 :: _ => expectObj "hist.repoA" r0 | [] => failTest "missing hist repoA"
  let histAFv ← expectObj "hist.repoA.fv" (← expectField "hist.repoA" histRepoA "destination_fv")
  checkWindowObj "hist.repoA.window_7d" (← expectField "hist.repoA.fv" histAFv "window_7d") 1 2 1 1 0 30000 30000
  checkWindowObj "hist.repoA.window_30d" (← expectField "hist.repoA.fv" histAFv "window_30d") 1 2 1 1 0 30000 30000

  let smallTsOut ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--dry-run", "--as-of-ms", "1000", "--json"] dryHome
  requireEq s!"small as-of-ms dry-run exit (err={smallTsOut.stderr})" smallTsOut.exitCode 0
  let smallEs ← expectObj "smallTs" (← expectJson "smallTs" smallTsOut.stdout)
  let smallPerRepo ← expectArrField "smallTs" smallEs "per_repo"
  for rj in smallPerRepo do
    let res ← expectObj "smallTs.repo" rj
    let rfv ← expectObj "smallTs.repo.fv" (← expectField "smallTs.repo" res "destination_fv")
    let w7s ← expectObj "smallTs.w7" (← expectField "smallTs.fv" rfv "window_7d")
    let w30s ← expectObj "smallTs.w30" (← expectField "smallTs.fv" rfv "window_30d")
    requireEq "small as-of-ms excludes future changes from 7d" (← expectNatField "smallTs.w7" w7s "changes_entered") 0
    requireEq "small as-of-ms excludes future changes from 30d" (← expectNatField "smallTs.w30" w30s "changes_entered") 0

  let stageHome := workDir ++ "/home-stage-origin"
  let stageOut ← runVandv vandvBin #["migrate", "db", "--from", fixturesDir ++ "/v1_fv_stage_origin.sqlite3", "--as-of-ms", asOfStr, "--json"] stageHome
  requireEq s!"stage-origin migrate exit (out={stageOut.stdout}, err={stageOut.stderr})" stageOut.exitCode 0
  let stageEs ← expectObj "stage" (← expectJson "stage" stageOut.stdout)
  let stagePerRepo ← expectArrField "stage" stageEs "per_repo"
  let stageRepo ← match stagePerRepo with | [r0] => expectObj "stage.repo" r0 | _ => failTest "expected 1 stage repo"
  let stageFv ← expectObj "stage.fv" (← expectField "stage.repo" stageRepo "destination_fv")
  checkWindowObj "stage.lifetime" (← expectField "stage.fv" stageFv "lifetime") 3 2 1 0 1 30000 10000
  let stageRepoId ← match RepoId.parse "acme/stage-origin" with | .ok r => pure r | .error e => failTest (reprStr e)
  let stageOwnersJson ← expectArrField "stage.repo" stageRepo "owners"
  let stageOwnersStrs ← stageOwnersJson.mapM fun v =>
    match v with | .str s => pure s | other => failTest s!"stage.owners expected str, got {renderJson other}"
  let stageOwnersNel ← match decodeActorList "stage.owners" stageOwnersStrs with | .ok n => pure n | .error e => failTest (reprStr e)
  match ← Store.withReadOnlyStore stageHome Store.defaultDbFileName (fun ro =>
      Store.rehydrateRepoStateReadOnly ro { repo := stageRepoId, owners := stageOwnersNel, humanOnlyGovernance := false }) with
  | .error e => failTest s!"rehydrate stage-origin failed: {reprStr e}"
  | .ok stS =>
    requireEq "stage-origin totalPassedChangeSets" stS.ledger.totalPassedChangeSets 2
    requireEq "stage-origin pass1CleanChangeSets counts swept-only defect" stS.ledger.pass1CleanChangeSets 0

  let repoADir := workDir ++ "/repo-a-stats"
  initGitRepoWithRemote repoADir "https://github.com/acme/service-a.git"
  let statsOut ← runVandv vandvBin #["stats", "--fv", "--repo", repoADir, "--json"] liveHome
  requireEq s!"stats --fv exit (stderr={statsOut.stderr})" statsOut.exitCode 0
  let statsEs ← expectObj "stats" (← expectJson "stats" statsOut.stdout)
  let w7Es ← expectObj "stats.window_7d" (← expectField "stats" statsEs "window_7d")
  requireEq "stats 7d changes" (← expectNatField "stats.w7" w7Es "changes_entered") 2
  requireEq "stats 7d rework" (← expectNatField "stats.w7" w7Es "fix_rework_rounds") 2
  let w30Es ← expectObj "stats.window_30d" (← expectField "stats" statsEs "window_30d")
  requireEq "stats 30d changes" (← expectNatField "stats.w30" w30Es "changes_entered") 3
  requireEq "stats 30d escapes" (← expectNatField "stats.w30" w30Es "gate_escapes") 1

  let backupsBeforeContend := (← (System.FilePath.mk (liveHome ++ "/backups")).readDir).size
  let lockRoot ← match ← Locks.ensureLockRoot liveHome with | .ok r => pure r | .error e => failTest (reprStr e)
  let repoALockName ← match Locks.repoLockFileName repoAId with | .ok f => pure f | .error e => failTest (reprStr e)
  match ← Locks.acquireExclusiveFd lockRoot repoALockName true with
  | .error e => failTest s!"failed acquiring test repo lock: {reprStr e}"
  | .ok (heldRepoFd, _) =>
    try
      let contendedOut ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--as-of-ms", asOfStr, "--json"] liveHome
      requireEq "held repo-*.lock causes exitContention (11)" contendedOut.exitCode 11
      let backupsAfterContend := (← (System.FilePath.mk (liveHome ++ "/backups")).readDir).size
      requireEq "contended migrate created zero new backup files" backupsAfterContend backupsBeforeContend
    finally
      Locks.releaseLockFd heldRepoFd

  match ← Locks.acquireExclusiveFd lockRoot Locks.gcLockFileName true with
  | .error e => failTest s!"failed acquiring test gc lock: {reprStr e}"
  | .ok (heldGcFd, _) =>
    try
      let contendedGc ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--as-of-ms", asOfStr, "--json"] liveHome
      requireEq "held gc.lock causes exitContention (11)" contendedGc.exitCode 11
    finally
      Locks.releaseLockFd heldGcFd

  match ← Locks.acquireExclusiveFd lockRoot "migrate.lock" true with
  | .error e => failTest s!"failed acquiring test migrate lock: {reprStr e}"
  | .ok (heldMigFd, _) =>
    try
      let contendedMig ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--as-of-ms", asOfStr, "--json"] liveHome
      requireEq "held migrate.lock causes exitContention (11)" contendedMig.exitCode 11
      requireJsonErrorContains "held migrate.lock contention reason" contendedMig "wouldBlock"
    finally
      Locks.releaseLockFd heldMigFd

  let legacyHome := workDir ++ "/home-legacy-scopes"
  let legacyDb := fixturesDir ++ "/v1_legacy_scopes.sqlite3"
  let legacyDryOut ← runVandv vandvBin #["migrate", "db", "--from", legacyDb, "--dry-run", "--as-of-ms", asOfStr, "--json"] legacyHome
  requireEq s!"legacy scopes dry-run exit (out={legacyDryOut.stdout}, err={legacyDryOut.stderr})" legacyDryOut.exitCode 0
  requireTrue "legacy scopes dry-run creates zero files in VANDV_HOME" (!(← pathExists legacyHome))
  let legacyLiveOut ← runVandv vandvBin #["migrate", "db", "--from", legacyDb, "--as-of-ms", asOfStr, "--json"] legacyHome
  requireEq s!"legacy scopes live migrate exit (out={legacyLiveOut.stdout}, err={legacyLiveOut.stderr})" legacyLiveOut.exitCode 0
  let legEs ← expectObj "legacy-scopes" (← expectJson "legacy-scopes" legacyLiveOut.stdout)
  requireEq "legacy-scopes parity_ok" (← expectBoolField "legacy-scopes" legEs "parity_ok") true
  checkTableCountsObj "legacy-scopes.destination_counts" (← expectField "legacy-scopes" legEs "destination_counts") 1 1 1 6 6 6 6 1 1 1
  let legRepoId ← match RepoId.parse "acme/legacy-scopes" with | .ok r => pure r | .error e => failTest (reprStr e)
  let legOwn : RepoOwnership := { repo := legRepoId, owners := NonEmptyList.singleton owner1, humanOnlyGovernance := false }
  match ← Store.withReadOnlyStore legacyHome Store.defaultDbFileName (fun ro => Store.rehydrateRepoStateReadOnly ro legOwn) with
  | .error e => failTest s!"rehydrate acme/legacy-scopes failed: {reprStr e}"
  | .ok stLeg =>
    requireEq "legacy-scopes rehydrated 6 distinct SM1 records (injective canonicalization)" stLeg.ledger.sm1.length 6
    let sm1Renders := stLeg.ledger.sm1.map (fun r => r.source.render)
    requireTrue "all 6 legacy SM1 scopes live under dir:v1-legacy-scope/"
      (sm1Renders.all fun s => hasSubstr s "dir:v1-legacy-scope/")
    requireTrue "legacy scopes never persist raw verify/test-verdict scope"
      (sm1Renders.all fun s => !(hasSubstr s "@dir:verify/test-verdict") && !(hasSubstr s "@file:verify/test-verdict"))
    let multiPathSm1 ← match stLeg.ledger.sm1.find? (fun r =>
        hasSubstr r.source.render "dir:v1-legacy-scope/readme-md-support-md-skills-vandv-" && r.watermark.isSome) with
      | some r => pure r
      | none => failTest "comma multi-path scope did not match watermark across standing/watermark tables"
    requireEq "legacy-scopes rehydrated 1 gate escape" stLeg.ledger.gateEscapes.length 1
    match stLeg.ledger.gateEscapes with
    | [escLeg] =>
      requireTrue "legacy gate escape scope canonicalized under dir:v1-legacy-scope/readme-md-support-md-skills-vandv-"
        (hasSubstr escLeg.source.render "dir:v1-legacy-scope/readme-md-support-md-skills-vandv-")
      requireEq "legacy gate escape source matches canonicalized SM1 source across all 5 v1 tables"
        escLeg.source multiPathSm1.source
    | _ => failTest "expected exactly 1 legacy gate escape"
    requireTrue "slash and comma variants of config.toml/section remain 2 distinct SM1 sources"
      ((sm1Renders.filter fun s => hasSubstr s "config-toml-section-").length == 2)
    requireTrue "repair-introduced deferred-active historical row tightens to deferredExpired"
      (stLeg.ledger.sm1.any fun r =>
        hasSubstr r.source.render "spec-a-b-lean-" &&
        match r.state with | .deferredExpired _ (.repairIntroducedDefect _) => true | _ => false)

  let destDbPath := liveHome ++ "/state.sqlite3"
  let destWalPath := destDbPath ++ "-wal"
  let walMkOut ← runProc fixtureBin #["--add-wal-marker", destDbPath]
  requireEq s!"add real uncheckpointed WAL marker failed: {walMkOut.stderr}" walMkOut.exitCode 0
  let preRerunBytes ← IO.FS.readBinFile (System.FilePath.mk destDbPath)
  let preRerunSha := Locks.sha256BytesHex preRerunBytes
  let preWalBytes ← IO.FS.readBinFile (System.FilePath.mk destWalPath)
  requireTrue "real destination SQLite WAL is non-empty" (preWalBytes.size > 0)
  let preWalSha := Locks.sha256BytesHex preWalBytes

  let rerunOut ← runVandv vandvBin #["migrate", "db", "--from", srcDb, "--as-of-ms", asOfStr, "--json"] liveHome
  requireEq s!"idempotent rerun exit (out={rerunOut.stdout}, err={rerunOut.stderr})" rerunOut.exitCode 0
  let rerunEs ← expectObj "rerun" (← expectJson "rerun" rerunOut.stdout)
  requireEq "rerun idempotent_replay true" (← expectBoolField "rerun" rerunEs "idempotent_replay") true
  requireEq "rerun parity_ok true" (← expectBoolField "rerun" rerunEs "parity_ok") true
  checkTableCountsObj "rerun.destination_counts" (← expectField "rerun" rerunEs "destination_counts") 5 6 6 4 4 4 4 1 1 1
  let bakEs ← expectObj "rerun.backup" (← expectField "rerun" rerunEs "backup")
  let bakPath ← expectStrField "backup" bakEs "path"
  let bakSha ← expectStrField "backup" bakEs "sha256"
  let walBakPath ← expectStrField "backup" bakEs "wal_path"
  let walBakSha ← expectStrField "backup" bakEs "wal_sha256"
  requireEq "backup sha matches pre-migration DB" bakSha preRerunSha
  requireEq "wal backup sha matches pre-migration real WAL" walBakSha preWalSha
  let bakBytes ← IO.FS.readBinFile (System.FilePath.mk bakPath)
  requireTrue "backup bytes match pre-migration DB byte-for-byte" (bakBytes == preRerunBytes)
  let walBakBytes ← IO.FS.readBinFile (System.FilePath.mk walBakPath)
  requireTrue "wal backup bytes match pre-migration real WAL byte-for-byte" (walBakBytes == preWalBytes)
  match ← lstatPath bakPath with
  | .error e => failTest s!"lstat backup failed: {reprStr e}"
  | .ok st =>
    requireEq "backup is regular file" st.kind .file
    requireEq "backup mode is 0600" (st.mode &&& 0o777) 0o600
  match ← lstatPath walBakPath with
  | .error e => failTest s!"lstat wal backup failed: {reprStr e}"
  | .ok wst =>
    requireEq "wal backup is regular file" wst.kind .file
    requireEq "wal backup mode is 0600" (wst.mode &&& 0o777) 0o600
  let bakDirEntries ← (System.FilePath.mk (liveHome ++ "/backups")).readDir
  requireTrue "zero leftover .tmp files in backups dir"
    (bakDirEntries.toList.all fun e => !(hasSubstr e.fileName ".tmp."))

  let restoreDir := workDir ++ "/restore-wal-backup"
  IO.FS.createDirAll (System.FilePath.mk restoreDir)
  let restoredDb := restoreDir ++ "/restored.sqlite3"
  IO.FS.writeBinFile (System.FilePath.mk restoredDb) bakBytes
  IO.FS.writeBinFile (System.FilePath.mk (restoredDb ++ "-wal")) walBakBytes
  let checkRestoreOut ← runProc fixtureBin #["--check-wal-marker", restoredDb]
  requireEq s!"restored backup DB + real WAL retains uncheckpointed marker: {checkRestoreOut.stderr}" checkRestoreOut.exitCode 0

  match ← Store.probeMigratedTableCountsReadOnly liveHome ["acme/service-a", "acme/service-b"] with
  | .error e => failTest s!"probeMigratedTableCountsReadOnly failed: {reprStr e}"
  | .ok counts =>
    requireEq "zero duplicate rows in migrated_domain_changesets" counts.domainChangeSets 5
    requireEq "zero duplicate rows in migrated_domain_changes" counts.domainChanges 6
    requireEq "zero duplicate rows in migrated_domain_change_defects" counts.domainChangeDefects 4
    requireEq "zero duplicate rows in migrated_domain_gate_escapes" counts.domainGateEscapes 1

def testMigrateDbRefusalsAndRollback (vandvBin fixturesDir workDir : String) : IO Unit := do
  let emptyHome := workDir ++ "/home-empty"
  let emptyOut ← runVandv vandvBin #["migrate", "db", "--from", fixturesDir ++ "/v1_empty.sqlite3", "--json"] emptyHome
  requireEq s!"empty v1 db exit (out={emptyOut.stdout}, err={emptyOut.stderr})" emptyOut.exitCode 0
  let emptyEs ← expectObj "empty" (← expectJson "empty" emptyOut.stdout)
  requireEq "empty repo_count 0" (← expectNatField "empty" emptyEs "repo_count") 0
  checkTableCountsObj "empty.destination_counts" (← expectField "empty" emptyEs "destination_counts") 0 0 0 0 0 0 0 0 0 0

  let refuseHome := workDir ++ "/home-refuse"
  let validSrc := fixturesDir ++ "/v1_valid.sqlite3"
  let seedOut ← runVandv vandvBin #["migrate", "db", "--from", validSrc, "--as-of-ms", "1770000000000", "--json"] refuseHome
  requireEq "seed refuseHome ok" seedOut.exitCode 0
  let preCorruptCounts ← match ← Store.probeMigratedTableCountsReadOnly refuseHome ["acme/service-a", "acme/service-b", "acme/corrupt-demo"] with
    | .ok c => pure c | .error e => failTest (reprStr e)

  let symLink := workDir ++ "/sym-v1.sqlite3"
  makeSymlink validSrc symLink
  let symOut ← runVandv vandvBin #["migrate", "db", "--from", symLink, "--json"] refuseHome
  requireJsonErrorContains "symlink --from refused" symOut "symlinkRefused"

  let dirOut ← runVandv vandvBin #["migrate", "db", "--from", fixturesDir, "--json"] refuseHome
  requireJsonErrorContains "directory --from refused" dirOut "modeMismatch"

  let missOut ← runVandv vandvBin #["migrate", "db", "--from", fixturesDir ++ "/does_not_exist.sqlite3", "--json"] refuseHome
  requireJsonErrorContains "missing --from refused" missOut "StoreError.notFound"

  let travOut ← runVandv vandvBin #["migrate", "db", "--from", fixturesDir ++ "/../fixtures/v1_valid.sqlite3", "--json"] refuseHome
  requireJsonErrorContains "traversal .. --from refused" travOut "path traversal '..' refused"

  let walCopy := workDir ++ "/copy_with_sym_wal.sqlite3"
  IO.FS.writeBinFile (System.FilePath.mk walCopy) (← IO.FS.readBinFile (System.FilePath.mk validSrc))
  makeSymlink validSrc (walCopy ++ "-wal")
  let symWalOut ← runVandv vandvBin #["migrate", "db", "--from", walCopy, "--json"] refuseHome
  requireJsonErrorContains "symlink -wal sidecar refused" symWalOut "symlinkRefused"

  let corruptCases : List (String × String) :=
    [ ("v1_missing_table.sqlite3", "missing required table 'domain_gate_escape_changes'")
    , ("v1_corrupt_sm1_state.sqlite3", "unknown v1 SM1 state 'bogus-state'")
    , ("v1_corrupt_prose_reminder.sqlite3", "forbidden or unknown elimination form: prose-reminder")
    , ("v1_corrupt_self_certified.sqlite3", "sm1.eliminatedUpstream.certifiedBy: checker author/fixer conflict")
    , ("v1_corrupt_deferred_2occ.sqlite3", "sm1.deferredActive violates deferral-expiry irreversibility")
    , ("v1_corrupt_attr_mismatch.sqlite3", "emptyCollection \"v1.domain_change_defect_attributions (def-am-1)\"")
    , ("v1_corrupt_unpassed_escape.sqlite3", "gate escape references unpassed ChangeSet in snapshot")
    , ("v1_corrupt_scope_ctrl.sqlite3", "controlCharacters \"defect_scope\"")
    , ("v1_corrupt_scope_newline.sqlite3", "controlCharacters \"defect_scope\"")
    , ("v1_corrupt_scope_dotdot.sqlite3", "unsafe v1 scope path refused")
    , ("v1_corrupt_scope_dotdot_comma.sqlite3", "unsafe v1 scope path refused")
    , ("v1_corrupt_scope_leading_slash.sqlite3", "unsafe v1 scope path refused")
    , ("v1_corrupt_scope_backslash.sqlite3", "unsafe v1 scope path refused")
    , ("v1_corrupt_scope_too_long.sqlite3", "tooLong \"defect_scope\"")
    , ("v1_corrupt_unscoped_unclassified.sqlite3", "unscopedUnclassifiedSource")
    , ("v1_corrupt_older_cs_mode.sqlite3", "unknown v1 changeset mode: bogus-mode")
    , ("v1_corrupt_sm1_substate.sqlite3", "unknown elimination_state 'bogus-state'")
    , ("v1_corrupt_sm1_contradict_elim.sqlite3", "elimination-falsified conflicts with non-falsified elimination_state")
    , ("v1_corrupt_sm1_contradict_def.sqlite3", "deferred-expired conflicts with active deferral_state")
    , ("v1_corrupt_untrimmed_repo.sqlite3", "untrimmed raw identifier ' acme/corrupt-demo '")
    , ("v1_corrupt_untrimmed_cs.sqlite3", "untrimmed raw identifier ' cs-c-2 '")
    , ("v1_corrupt_untrimmed_esc.sqlite3", "untrimmed raw identifier ' esc-c-1 '") ]
  for (cname, expectedErr) in corruptCases do
    let cout ← runVandv vandvBin #["migrate", "db", "--from", fixturesDir ++ "/" ++ cname, "--json"] refuseHome
    requireJsonErrorContains s!"corrupt fixture {cname}" cout expectedErr

  let postCorruptCounts ← match ← Store.probeMigratedTableCountsReadOnly refuseHome ["acme/service-a", "acme/service-b", "acme/corrupt-demo"] with
    | .ok c => pure c | .error e => failTest (reprStr e)
  requireEq "destination counts unchanged after all corrupt refusals" postCorruptCounts preCorruptCounts

  let badTmpCwd := workDir ++ "/bad-tmp-cwd"
  let relTmpDir := badTmpCwd ++ "/relative/tmp"
  IO.FS.createDirAll (System.FilePath.mk relTmpDir)
  let badTmpHome := workDir ++ "/home-bad-tmp"
  for (label, badTmp) in
      [ ("relative", "relative/tmp")
      , ("dotdot", "/tmp/../tmp")
      , ("root", "/")
      , ("control-nl", "/tmp/bad\ndir") ] do
    let badOut ← runProc vandvBin #["migrate", "db", "--from", validSrc, "--dry-run", "--json"]
      (some badTmpCwd) #[("VANDV_HOME", some badTmpHome), ("TMPDIR", some badTmp)]
    requireTrue s!"bad TMPDIR ({label}) must fail closed" (badOut.exitCode != 0)
    requireTrue s!"bad TMPDIR ({label}) reports invalid TMPDIR"
      (hasSubstr (badOut.stdout ++ badOut.stderr) "invalid TMPDIR")
  let relEntries ← (System.FilePath.mk relTmpDir).readDir
  requireTrue "relative TMPDIR created zero staging directories" relEntries.isEmpty
  requireTrue "bad TMPDIR created zero files in VANDV_HOME" (!(← pathExists badTmpHome))

  let rollbackHome := workDir ++ "/home-rollback"
  let fallbackOwner ← match ActorId.parse "owner-1" with | .ok a => pure a | .error e => failTest (reprStr e)
  let req : Migrate.MigrateDbRequest :=
    { vandvHome := rollbackHome
      sourceDbPath := validSrc
      dryRun := false
      extraOwners := []
      fallbackOwner := fallbackOwner
      nowMs := 1770000000000
      asOfMsOverride := some 1770000000000 }
  match ← Migrate.runMigrateDbWithHook req (some (pure (.error (.schemaMismatch "injected post-write parity fault")))) with
  | .ok _ => failTest "injected fault must fail closed and roll back"
  | .error _ =>
    match ← Store.probeMigratedTableCountsReadOnly rollbackHome ["acme/service-a", "acme/service-b"] with
    | .error e => failTest s!"rollback probe failed: {reprStr e}"
    | .ok rc =>
      requireEq "rolled-back changesets == 0" rc.domainChangeSets 0
      requireEq "rolled-back changes == 0" rc.domainChanges 0
      requireEq "rolled-back defects == 0" rc.domainChangeDefects 0

def validateYamlWithCore (rawYaml : String) (hasPrTemplate : Bool := false) : IO Unit := do
  match parseYaml rawYaml with
  | .error err => failTest s!"generated YAML failed VandVCore.parseYaml: {err.format}"
  | .ok _ => pure ()
  let repoId ← match RepoId.parse "acme/config-check" with | .ok r => pure r | .error e => failTest (reprStr e)
  let sha ← match CommitSha.parse "1111111111111111111111111111111111111111" with | .ok s => pure s | .error e => failTest (reprStr e)
  let dig ← match PolicyDigest.parse (Locks.sha256Hex rawYaml) with | .ok d => pure d | .error e => failTest (reprStr e)
  let ctx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo := repoId
      trustedDefaultBranch := "main"
      trustedCommitSha := sha
      configDigest := dig
      prTemplateRegularBlob := hasPrTemplate }
  match decodeRepoConfigYaml ctx (.content rawYaml) with
  | .ok _ => pure ()
  | .error err => failTest s!"generated YAML failed VandVCore.decodeRepoConfigYaml: {reprStr err}"

def sampleLegacyConfigYaml : String :=
  "allow_repo_commands: true\n" ++
  "ignore_patterns:\n" ++
  "  - \"docs/**\"\n" ++
  "protected_paths:\n" ++
  "  - \".github/workflows/**\"\n" ++
  "commands:\n" ++
  "  prepare: \"make deps\"\n" ++
  "  test: \"make test\"\n" ++
  "  lint: \"\"\n" ++
  "  format: \"\"\n" ++
  "build_outputs:\n" ++
  "  - \"target/**\"\n" ++
  "ci:\n" ++
  "  release_after_checks_pass: true\n" ++
  "daemon:\n" ++
  "  socket: \"/tmp/legacy.sock\"\n" ++
  "update:\n" ++
  "  auto: true\n" ++
  "jev:\n" ++
  "  enabled: true\n" ++
  "fv:\n" ++
  "  ecosystem: generic\n" ++
  "  premise_attack_churn: true\n" ++
  "document:\n" ++
  "  instructions: \"\"\n" ++
  "test:\n" ++
  "  instructions: |\n" ++
  "    Drive the compiled binary end-to-end.\n" ++
  "    Verify both positive and refusal paths.\n" ++
  "  max_fix_rounds: 4\n" ++
  "  no_surface: proceed\n" ++
  "  no_surface_fast_path:\n" ++
  "    mode: exhaustive-deterministic\n" ++
  "    allow_paths:\n" ++
  "      - \"docs/**\"\n" ++
  "    require_reason: \"Docs-only changes have no runtime verification surface\"\n" ++
  "  open_claims: report\n" ++
  "  allow_approve_over_failure: \"owner-override-policy\"\n" ++
  "  prepare: \"legacy-prep\"\n" ++
  "  tests_as_evidence:\n" ++
  "    policy: forbid\n" ++
  "    list_command: \"make list-tests\"\n" ++
  "    list_timeout: 1m30s\n" ++
  "    list_reads_build_outputs: true\n" ++
  "lint:\n" ++
  "  covered_by_test: true\n" ++
  "auto_fix:\n" ++
  "  test: 2\n" ++
  "  lint: 1\n" ++
  "  ci: 3\n" ++
  "  rebase: 1\n" ++
  "heavy_steps:\n" ++
  "  test:\n" ++
  "    memory: 4GiB\n" ++
  "    limit: \"none; bounded fixture build\"\n" ++
  "    timeout: 1h30m\n" ++
  "  lint:\n" ++
  "    memory: 2GiB\n" ++
  "    limit: \"none; static analysis\"\n" ++
  "    timeout: \"\"\n" ++
  "review:\n" ++
  "  max_fix_rounds: 3\n" ++
  "  agent_timeout: 15m\n" ++
  "  path_instructions:\n" ++
  "    - path: \"src/**\"\n" ++
  "      instructions: |\n" ++
  "        Keep pure domain logic free of I/O.\n" ++
  "pr:\n" ++
  "  template: .github/pull_request_template.md\n" ++
  "  appendix: collapsed\n" ++
  "  title_format: \"legacy\"\n" ++
  "chronic_churn_threshold: 3\n"

def testMigrateConfigPositive (vandvBin workDir repoRoot : String) : IO Unit := do
  let home := workDir ++ "/home-cfg"
  let repoDir := workDir ++ "/cfg-repo"
  writeText (repoDir ++ "/.no-mistakes.yaml") sampleLegacyConfigYaml
  writeText (repoDir ++ "/.github/pull_request_template.md") "## Summary\n"

  let previewOut ← runVandv vandvBin #["migrate", "config", "--from", repoDir] home
  requireEq s!"config preview exit (stderr={previewOut.stderr})" previewOut.exitCode 0
  requireTrue "preview does not write .vandv.yaml" (!(← pathExists (repoDir ++ "/.vandv.yaml")))
  validateYamlWithCore previewOut.stdout true
  requireTrue "preview translates commands.verify" (hasSubstr previewOut.stdout "verify: make test")
  requireTrue "preview omits empty optional commands.lint" (!(hasSubstr previewOut.stdout "lint: \"\""))
  requireTrue "preview translates lint.covered_by_verify" (hasSubstr previewOut.stdout "covered_by_verify: true")
  requireTrue "preview translates compound list_timeout 1m30s -> 90" (hasSubstr previewOut.stdout "list_timeout_sec: 90")
  requireTrue "preview translates compound heavy_steps timeout 1h30m -> 5400s" (hasSubstr previewOut.stdout "timeout: 5400s")
  requireTrue "preview translates require_reason string -> true" (hasSubstr previewOut.stdout "require_reason: true")
  requireTrue "preview translates pr.appendix collapsed -> full" (hasSubstr previewOut.stdout "appendix: full")
  requireTrue "preview translates open_claims: allow" (hasSubstr previewOut.stdout "open_claims: allow")
  requireTrue "preview translates allow_approve_over_failure: true" (hasSubstr previewOut.stdout "allow_approve_over_failure: true")
  requireTrue "preview preserves heavy_steps.verify" (hasSubstr previewOut.stdout "heavy_steps:")
  requireTrue "preview preserves review.path_instructions" (hasSubstr previewOut.stdout "path_instructions:")
  requireTrue "preview preserves pr.template" (hasSubstr previewOut.stdout "template: .github/pull_request_template.md")
  requireTrue "preview stderr flags build_outputs -> commands.prepare" (hasSubstr previewOut.stderr "commands.prepare")
  requireTrue "preview stderr flags ci.release_after_checks_pass" (hasSubstr previewOut.stderr "checks-passed")
  requireTrue "preview drops retired auto_fix.ci" (!(hasSubstr previewOut.stdout "ci: 3"))
  requireTrue "preview stderr flags retired auto_fix.ci" (hasSubstr previewOut.stderr "auto_fix.ci")

  let jsonOut ← runVandv vandvBin #["migrate", "config", "--from", repoDir, "--json"] home
  requireEq "config preview json exit" jsonOut.exitCode 0
  let jEs ← expectObj "cfg.json" (← expectJson "cfg.json" jsonOut.stdout)
  requireEq "cfg written false" (← expectBoolField "cfg.json" jEs "written") false
  let renames ← expectArrField "cfg.json" jEs "renames"
  let retired ← expectArrField "cfg.json" jEs "retired"
  requireTrue "renames >= 9" (renames.length >= 9)
  requireTrue "retired >= 9" (retired.length >= 9)
  requireTrue "retired JSON records auto_fix.ci" (hasSubstr jsonOut.stdout "\"auto_fix.ci\"")

  let writeOut ← runVandv vandvBin #["migrate", "config", "--from", repoDir, "--write", "--json"] home
  requireEq s!"config write exit (out={writeOut.stdout}, err={writeOut.stderr})" writeOut.exitCode 0
  let wEs ← expectObj "cfg.write" (← expectJson "cfg.write" writeOut.stdout)
  requireEq "cfg written true" (← expectBoolField "cfg.write" wEs "written") true
  requireEq "cfg already_canonical false" (← expectBoolField "cfg.write" wEs "already_canonical") false
  let writtenYaml ← IO.FS.readFile (System.FilePath.mk (repoDir ++ "/.vandv.yaml"))
  requireEq "written YAML matches preview" writtenYaml previewOut.stdout
  validateYamlWithCore writtenYaml true

  let rerunWriteOut ← runVandv vandvBin #["migrate", "config", "--from", repoDir, "--write", "--json"] home
  requireEq "config write rerun exit" rerunWriteOut.exitCode 0
  let rwEs ← expectObj "cfg.rerun" (← expectJson "cfg.rerun" rerunWriteOut.stdout)
  requireEq "rerun written false (idempotent)" (← expectBoolField "cfg.rerun" rwEs "written") false
  requireEq "rerun already_canonical true" (← expectBoolField "cfg.rerun" rwEs "already_canonical") true

  let canonDirectOut ← runVandv vandvBin #["migrate", "config", "--from", repoDir ++ "/.vandv.yaml", "--write", "--json"] home
  requireEq "canonical file idempotent exit" canonDirectOut.exitCode 0
  let cdEs ← expectObj "cfg.canon" (← expectJson "cfg.canon" canonDirectOut.stdout)
  requireEq "canon direct written false" (← expectBoolField "cfg.canon" cdEs "written") false
  requireEq "canon direct already_canonical true" (← expectBoolField "cfg.canon" cdEs "already_canonical") true
  requireEq "canon direct source_was_canonical true" (← expectBoolField "cfg.canon" cdEs "source_was_canonical") true

  let emptyPrDir := workDir ++ "/empty-opt-pr"
  writeText (emptyPrDir ++ "/.no-mistakes.yaml") "pr:\n  template: \"\"\n  base_branch: \"\"\n"
  let epOut ← runVandv vandvBin #["migrate", "config", "--from", emptyPrDir, "--json"] home
  requireEq s!"empty optional pr strings exit (out={epOut.stdout})" epOut.exitCode 0
  let epEs ← expectObj "empty-pr" (← expectJson "empty-pr" epOut.stdout)
  validateYamlWithCore (← expectStrField "empty-pr" epEs "canonical_yaml") false

  let dogfoodDir := workDir ++ "/dogfood-vandv"
  let srcVandvCfg ← IO.FS.readFile (System.FilePath.mk (repoRoot ++ "/.vandv.yaml"))
  writeText (dogfoodDir ++ "/.vandv.yaml") srcVandvCfg
  writeText (dogfoodDir ++ "/.github/pull_request_template.md") "## Dogfood\n"
  let dogOut ← runVandv vandvBin #["migrate", "config", "--from", dogfoodDir, "--write", "--json"] home
  requireEq s!"dogfood repo .vandv.yaml exit (stderr={dogOut.stderr})" dogOut.exitCode 0
  let dogEs ← expectObj "dogfood" (← expectJson "dogfood" dogOut.stdout)
  requireEq "dogfood source_was_canonical true" (← expectBoolField "dogfood" dogEs "source_was_canonical") true
  requireEq "dogfood already_canonical true" (← expectBoolField "dogfood" dogEs "already_canonical") true
  requireEq "dogfood written false" (← expectBoolField "dogfood" dogEs "written") false
  let dogYaml ← expectStrField "dogfood" dogEs "canonical_yaml"
  requireEq "dogfood canonical_yaml matches committed .vandv.yaml" dogYaml srcVandvCfg
  validateYamlWithCore dogYaml true
  requireTrue "dogfood uses covered_by_verify" (hasSubstr dogYaml "covered_by_verify: true")
  requireTrue "dogfood has no retired fv section" (!(hasSubstr dogYaml "premise_attack_churn"))

  let mixedLegacyDir := workDir ++ "/mixed-legacy-vandv"
  let mixedLegacyCfg :=
    "commands:\n" ++
    "  verify: \"make check\"\n" ++
    "lint:\n" ++
    "  covered_by_test: true\n" ++
    "heavy_steps:\n" ++
    "  verify:\n" ++
    "    memory: 8GiB\n" ++
    "    limit: \"none; Lean build and audit\"\n" ++
    "    timeout: 15m\n" ++
    "fv:\n" ++
    "  ecosystem: lean\n" ++
    "  premise_attack_churn: true\n" ++
    "verify:\n" ++
    "  no_surface: proceed\n" ++
    "  tests_as_evidence:\n" ++
    "    policy: allow\n" ++
    "pr:\n" ++
    "  template: .github/pull_request_template.md\n" ++
    "  appendix: minimal\n"
  writeText (mixedLegacyDir ++ "/.no-mistakes.yaml") mixedLegacyCfg
  writeText (mixedLegacyDir ++ "/.github/pull_request_template.md") "## Mixed Legacy\n"
  let mixOut ← runVandv vandvBin #["migrate", "config", "--from", mixedLegacyDir, "--write", "--json"] home
  requireEq s!"mixed legacy .no-mistakes.yaml exit (stderr={mixOut.stderr})" mixOut.exitCode 0
  let mixYaml ← IO.FS.readFile (System.FilePath.mk (mixedLegacyDir ++ "/.vandv.yaml"))
  validateYamlWithCore mixYaml true
  requireTrue "mixed legacy renamed covered_by_verify" (hasSubstr mixYaml "covered_by_verify: true")
  requireTrue "mixed legacy dropped retired fv section" (!(hasSubstr mixYaml "premise_attack_churn"))
  requireTrue "mixed legacy preserved pr.appendix minimal" (hasSubstr mixYaml "appendix: minimal")
  requireTrue "mixed legacy preserved verify.tests_as_evidence.policy allow" (hasSubstr mixYaml "policy: allow")

  let retiredOnlyDir := workDir ++ "/retired-only-cfg"
  writeText (retiredOnlyDir ++ "/.no-mistakes.yaml") "build_outputs:\n  - \"dist/**\"\nci:\n  release_after_checks_pass: true\n"
  let retOut ← runVandv vandvBin #["migrate", "config", "--from", retiredOnlyDir, "--json"] home
  requireEq s!"retired-only config exit (out={retOut.stdout})" retOut.exitCode 0
  let retEs ← expectObj "retired-only" (← expectJson "retired-only" retOut.stdout)
  requireEq "retired-only emits empty canonical yaml" (← expectStrField "retired-only" retEs "canonical_yaml") ""
  requireEq "retired-only flags 2 retired keys" (← expectArrField "retired-only" retEs "retired").length 2
  validateYamlWithCore "" false

  for tok in ["false", "NO", "off", "0", "DISABLED", "never"] do
    let falsyDir := workDir ++ "/falsy-tok-" ++ tok
    writeText (falsyDir ++ "/.no-mistakes.yaml")
      s!"test:\n  allow_approve_over_failure: \"{tok}\"\n  no_surface_fast_path:\n    mode: off\n    require_reason: \"{tok}\"\n"
    let fOut ← runVandv vandvBin #["migrate", "config", "--from", falsyDir, "--json"] home
    requireEq s!"falsy token '{tok}' exit (out={fOut.stdout}, err={fOut.stderr})" fOut.exitCode 0
    let fEs ← expectObj s!"falsy-{tok}" (← expectJson s!"falsy-{tok}" fOut.stdout)
    let fYaml ← expectStrField s!"falsy-{tok}" fEs "canonical_yaml"
    requireTrue s!"falsy '{tok}' maps allow_approve_over_failure to false"
      (hasSubstr fYaml "allow_approve_over_failure: false")
    requireTrue s!"falsy '{tok}' does not weaken allow_approve_over_failure to true"
      (!(hasSubstr fYaml "allow_approve_over_failure: true"))
    requireTrue s!"falsy '{tok}' under mode off drops require_reason"
      (!(hasSubstr fYaml "require_reason:"))
    validateYamlWithCore fYaml false

def testMigrateConfigRefusalsAndNoFallback (vandvBin workDir : String) : IO Unit := do
  let home := workDir ++ "/home-cfg-refuse"
  let badConfigs : List (String × String × String) :=
    [ ("custom_gates", "gates:\n  - name: sec\n    command: make sec\n",
        "unsupported config key 'gates' refused fail-closed")
    , ("autofix_gates", "auto_fix:\n  gates: 2\n",
        "unsupported config key 'auto_fix.gates' refused fail-closed")
    , ("verify_fast_path", "review:\n  path_instructions:\n    - path: \"docs/**\"\n      instructions: \"Check links\"\n      verify_fast_path: true\n",
        "unsupported config key 'review.path_instructions[].verify_fast_path' refused fail-closed")
    , ("unknown_key", "allow_secret_bypass: true\n",
        "unsupported config key 'allow_secret_bypass' refused fail-closed")
    , ("conflict_cmd", "commands:\n  test: make test\n  verify: make check\n",
        "conflicting keys 'commands.test' and 'commands.verify'")
    , ("conflict_verify", "test:\n  no_surface: park\nverify:\n  no_surface: proceed\n",
        "conflicting top-level keys 'test' and 'verify'")
    , ("zero_fix_rounds", "review:\n  max_fix_rounds: 0\n",
        "invalidThreshold 0")
    , ("empty_required_mem", "heavy_steps:\n  verify:\n    memory: \"\"\n    limit: \"none\"\n",
        "emptyValue \"heavy_steps.verify.memory\"")
    , ("empty_required_path", "review:\n  path_instructions:\n    - path: \"\"\n      instructions: \"Check\"\n",
        "emptyValue \"review.path_instructions.path\"")
    , ("bad_dur_zero", "test:\n  tests_as_evidence:\n    policy: forbid\n    list_timeout: 0s\n",
        "duration must be positive for 'test.tests_as_evidence.list_timeout'")
    , ("bad_dur_order", "heavy_steps:\n  verify:\n    memory: 2GiB\n    limit: \"none\"\n    timeout: 30s1m\n",
        "out-of-order or duplicate minute unit in 'heavy_steps.verify.timeout'")
    , ("fast_path_falsy_false", "test:\n  no_surface_fast_path:\n    mode: exhaustive-deterministic\n    allow_paths:\n      - \"docs/**\"\n    require_reason: \"false\"\n",
        "require_reason cannot be false under exhaustive-deterministic mode")
    , ("fast_path_falsy_off", "test:\n  no_surface_fast_path:\n    mode: exhaustive-deterministic\n    allow_paths:\n      - \"docs/**\"\n    require_reason: \"OFF\"\n",
        "require_reason cannot be false under exhaustive-deterministic mode")
    , ("dup_heavy_step_trim", "heavy_steps:\n  \" verify\":\n    memory: 2GiB\n    limit: \"none\"\n  verify:\n    memory: 4GiB\n    limit: \"none\"\n",
        "duplicate heavy_steps key 'verify' after normalization")
    , ("dup_heavy_step_test_trim", "heavy_steps:\n  \" test\":\n    memory: 2GiB\n    limit: \"none\"\n  test:\n    memory: 4GiB\n    limit: \"none\"\n",
        "duplicate heavy_steps key 'verify' after normalization")
    , ("empty_heavy_step_nulls", "heavy_steps:\n  verify:\n    memory: null\n    limit: null\n",
        "heavy_steps.verify is missing required 'memory' and 'limit' fields")
    , ("empty_heavy_step_timeout_only", "heavy_steps:\n  verify:\n    timeout: \"\"\n",
        "heavy_steps.verify is missing required 'memory' and 'limit' fields") ]
  for (name, yaml, expectedErr) in badConfigs do
    let d := workDir ++ "/bad-cfg-" ++ name
    writeText (d ++ "/.no-mistakes.yaml") yaml
    let out ← runVandv vandvBin #["migrate", "config", "--from", d, "--json"] home
    requireJsonErrorContains s!"bad config '{name}'" out expectedErr
    requireTrue s!"bad config '{name}' wrote no .vandv.yaml" (!(← pathExists (d ++ "/.vandv.yaml")))

  let roCfgDir := workDir ++ "/ro-write-cfg-dir"
  writeText (roCfgDir ++ "/.no-mistakes.yaml") "no_ci: true\n"
  setDirReadOnly0500 roCfgDir
  try
    let roWriteOut ← runVandv vandvBin #["migrate", "config", "--from", roCfgDir, "--write", "--json"] home
    requireJsonErrorContains "write to 0500 dir fails closed" roWriteOut "I/O error during migration: cannot create temp file"
    requireTrue "config write failure does not misreport backup failure"
      (!(hasSubstr (roWriteOut.stdout ++ roWriteOut.stderr) "pre-migration backup failed"))
  finally
    setDirWritable0700 roCfgDir

  let symDir := workDir ++ "/sym-cfg-dir"
  writeText (symDir ++ "/real.yaml") "no_ci: true\n"
  makeSymlink (symDir ++ "/real.yaml") (symDir ++ "/.no-mistakes.yaml")
  let symSrcOut ← runVandv vandvBin #["migrate", "config", "--from", symDir, "--json"] home
  requireJsonErrorContains "symlink .no-mistakes.yaml refused" symSrcOut "symlinkRefused"

  let realCfgDir := workDir ++ "/real-cfg-dir"
  writeText (realCfgDir ++ "/.no-mistakes.yaml") "no_ci: true\n"
  let symDirLink := workDir ++ "/sym-cfg-dir-link"
  makeSymlink realCfgDir symDirLink
  let symDirSlashOut ← runVandv vandvBin #["migrate", "config", "--from", symDirLink ++ "/", "--json"] home
  requireJsonErrorContains "symlink directory with trailing slash refused" symDirSlashOut "symlinkRefused"

  let symTgtDir := workDir ++ "/sym-tgt-dir"
  writeText (symTgtDir ++ "/.no-mistakes.yaml") "no_ci: true\n"
  writeText (symTgtDir ++ "/outside.yaml") "no_ci: false\n"
  makeSymlink (symTgtDir ++ "/outside.yaml") (symTgtDir ++ "/.vandv.yaml")
  let symTgtOut ← runVandv vandvBin #["migrate", "config", "--from", symTgtDir, "--write", "--json"] home
  requireJsonErrorContains "symlink target .vandv.yaml refused" symTgtOut "symlinkRefused"

  let symTplDir := workDir ++ "/sym-tpl-dir"
  writeText (symTplDir ++ "/.no-mistakes.yaml") "pr:\n  template: .github/pull_request_template.md\n"
  writeText (symTplDir ++ "/real_tpl.md") "hello\n"
  IO.FS.createDirAll (System.FilePath.mk (symTplDir ++ "/.github"))
  makeSymlink (symTplDir ++ "/real_tpl.md") (symTplDir ++ "/.github/pull_request_template.md")
  let symTplOut ← runVandv vandvBin #["migrate", "config", "--from", symTplDir, "--json"] home
  requireJsonErrorContains "symlink pr.template refused" symTplOut "pr.template '.github/pull_request_template.md' must not be a symlink"

  let legacyOrigin := workDir ++ "/legacy-only-origin.git"
  IO.FS.createDirAll (System.FilePath.mk legacyOrigin)
  let _ ← runGitChecked legacyOrigin #["init", "-q", "--bare", "-b", "main"]
  let legacyRunRepo := workDir ++ "/legacy-only-run-repo"
  initGitRepoWithRemote legacyRunRepo ("file://" ++ legacyOrigin)
  writeText (legacyRunRepo ++ "/.no-mistakes.yaml") "commands:\n  test: \"echo legacy\"\nno_ci: true\n"
  let _ ← runGitChecked legacyRunRepo #["add", ".no-mistakes.yaml"]
  let _ ← runGitChecked legacyRunRepo #["commit", "-q", "-m", "add legacy config only"]
  let _ ← runGitChecked legacyRunRepo #["push", "-q", "origin", "main"]
  let _ ← runGitChecked legacyRunRepo #["checkout", "-q", "-b", "feat/legacy-only"]
  writeText (legacyRunRepo ++ "/note.txt") "legacy only\n"
  let _ ← runGitChecked legacyRunRepo #["add", "note.txt"]
  let _ ← runGitChecked legacyRunRepo #["commit", "-q", "-m", "branch change"]
  let repoId ← match RepoId.parse "acme/no-fallback-demo" with | .ok r => pure r | .error e => failTest (reprStr e)
  match ← Git.loadTrustedRepoConfig {} legacyRunRepo repoId "origin" "main" [.file] with
  | .ok _ => failTest "runtime must NOT fall back to .no-mistakes.yaml when .vandv.yaml is absent"
  | .error (.blobNotFound p) => requireEq "missing config must strictly be .vandv.yaml" p ".vandv.yaml"
  | .error e => failTest s!"unexpected error for legacy-only repo: {reprStr e}"
  let runLegacyOut ← runVandv vandvBin #["run", "--repo", legacyRunRepo, "--intent", "Verify no .no-mistakes.yaml runtime fallback", "--json"] home
  requireTrue "vandv run refuses legacy-only repo with no .vandv.yaml" (runLegacyOut.exitCode != 0)
  let legEs ← expectObj "runLegacy" (← expectJson "runLegacy" runLegacyOut.stdout)
  let legRecEs ← expectObj "runLegacy.receipt" (← expectField "runLegacy" legEs "receipt")
  requireEq "runLegacy passed false" (← expectBoolField "runLegacy.receipt" legRecEs "passed") false
  requireEq "runLegacy policy_digest null" (← expectField "runLegacy.receipt" legRecEs "policy_digest") .null

  let aliasOrigin := workDir ++ "/alias-origin.git"
  IO.FS.createDirAll (System.FilePath.mk aliasOrigin)
  let _ ← runGitChecked aliasOrigin #["init", "-q", "--bare", "-b", "main"]
  let aliasRunRepo := workDir ++ "/alias-in-vandv-repo"
  initGitRepoWithRemote aliasRunRepo ("file://" ++ aliasOrigin)
  writeText (aliasRunRepo ++ "/.vandv.yaml") "commands:\n  test: \"echo legacy\"\n"
  let _ ← runGitChecked aliasRunRepo #["add", ".vandv.yaml"]
  let _ ← runGitChecked aliasRunRepo #["commit", "-q", "-m", "add legacy key in vandv yaml"]
  let _ ← runGitChecked aliasRunRepo #["push", "-q", "origin", "main"]
  let _ ← runGitChecked aliasRunRepo #["checkout", "-q", "-b", "feat/alias-test"]
  writeText (aliasRunRepo ++ "/note.txt") "change\n"
  let _ ← runGitChecked aliasRunRepo #["add", "note.txt"]
  let _ ← runGitChecked aliasRunRepo #["commit", "-q", "-m", "branch change"]
  let repoId2 ← match RepoId.parse "acme/no-alias-demo" with | .ok r => pure r | .error e => failTest (reprStr e)
  match ← Git.loadTrustedRepoConfig {} aliasRunRepo repoId2 "origin" "main" [.file] with
  | .ok _ => failTest "runtime must reject legacy commands.test in .vandv.yaml"
  | .error (.decodeError (.unknownConfigKey k msg)) =>
    requireEq "rejected legacy alias key" k "commands.test"
    requireTrue "unknownConfigKey guidance points to vandv migrate config" (hasSubstr msg "vandv migrate config")
  | .error e => failTest s!"expected unknownConfigKey for commands.test, got {reprStr e}"
  let runAliasOut ← runVandv vandvBin #["run", "--repo", aliasRunRepo, "--intent", "Verify legacy alias rejected at runtime", "--json"] home
  requireTrue "vandv run rejects legacy commands.test in .vandv.yaml" (runAliasOut.exitCode != 0)
  let aliasEs ← expectObj "runAlias" (← expectJson "runAlias" runAliasOut.stdout)
  let aliasRecEs ← expectObj "runAlias.receipt" (← expectField "runAlias" aliasEs "receipt")
  requireEq "runAlias passed false" (← expectBoolField "runAlias.receipt" aliasRecEs "passed") false
  requireEq "runAlias policy_digest null" (← expectField "runAlias.receipt" aliasRecEs "policy_digest") .null

def testMigrateHashRepoIdsAndMerge (vandvBin fixturesDir workDir : String) : IO Unit := do
  let hashDb := fixturesDir ++ "/v1_hash_repo_ids.sqlite3"
  let hashSha ← fileSha256 hashDb
  let asOfStr := "1770000000000"
  let dryHome := workDir ++ "/home-hash-dry"
  let dryOut ← runVandv vandvBin #["migrate", "db", "--from", hashDb, "--dry-run", "--as-of-ms", asOfStr, "--json"] dryHome
  requireEq s!"hash repo ids dry-run exit (out={dryOut.stdout}, err={dryOut.stderr})" dryOut.exitCode 0
  requireTrue "hash repo ids dry-run creates zero files in VANDV_HOME" (!(← pathExists dryHome))
  let dryEs ← expectObj "hash-dry" (← expectJson "hash-dry" dryOut.stdout)
  requireEq "hash-dry parity_ok" (← expectBoolField "hash-dry" dryEs "parity_ok") true
  requireEq "hash-dry repo_count" (← expectNatField "hash-dry" dryEs "repo_count") 3
  let dryRepos ← expectArrField "hash-dry" dryEs "repos"
  requireEq "hash-dry canonical repos" dryRepos
    [.str "acme/hash-https", .str "acme/hash-ssh", .str "acme/merged-hashes"]
  checkTableCountsObj "hash-dry.source_counts" (← expectField "hash-dry" dryEs "source_counts") 4 4 4 5 5 5 5 1 1 1
  checkTableCountsObj "hash-dry.destination_counts" (← expectField "hash-dry" dryEs "destination_counts") 4 4 4 5 5 5 5 1 1 1

  let liveHome := workDir ++ "/home-hash-live"
  let liveOut ← runVandv vandvBin #["migrate", "db", "--from", hashDb, "--as-of-ms", asOfStr, "--json"] liveHome
  requireEq s!"hash repo ids live migrate exit (out={liveOut.stdout}, err={liveOut.stderr})" liveOut.exitCode 0
  let liveEs ← expectObj "hash-live" (← expectJson "hash-live" liveOut.stdout)
  requireEq "hash-live parity_ok" (← expectBoolField "hash-live" liveEs "parity_ok") true
  requireEq "hash-live repo_count" (← expectNatField "hash-live" liveEs "repo_count") 3
  let bakEs ← expectObj "hash-live.backup" (← expectField "hash-live" liveEs "backup")
  let bakPath ← expectStrField "hash-live.backup" bakEs "path"
  let bakSha ← expectStrField "hash-live.backup" bakEs "sha256"
  requireEq "hash-live backup sha matches source" bakSha hashSha
  match ← lstatPath bakPath with
  | .ok st => requireEq "hash-live backup mode 0600" (st.mode &&& 0o777) 0o600
  | .error e => failTest s!"lstat hash-live backup failed: {reprStr e}"

  let perRepo ← expectArrField "hash-live" liveEs "per_repo"
  requireEq "hash-live per_repo count" perRepo.length 3
  for rj in perRepo do
    let res ← expectObj "hash-live.per_repo" rj
    requireEq "hash-live counts_match" (← expectBoolField "hash-live.per_repo" res "counts_match") true
    requireEq "hash-live fv_match" (← expectBoolField "hash-live.per_repo" res "fv_match") true

  let owner1 ← match ActorId.parse "owner-1" with | .ok a => pure a | .error e => failTest (reprStr e)
  let mergedRepoId ← match RepoId.parse "acme/merged-hashes" with | .ok r => pure r | .error e => failTest (reprStr e)
  match ← Store.withReadOnlyStore liveHome Store.defaultDbFileName (fun ro =>
      Store.rehydrateRepoStateReadOnly ro
        { repo := mergedRepoId, owners := NonEmptyList.singleton owner1, humanOnlyGovernance := false }) with
  | .error e => failTest s!"rehydrate merged acme/merged-hashes failed: {reprStr e}"
  | .ok stM =>
    requireEq "merged repo passed changesets == 2" stM.ledger.totalPassedChangeSets 2
    requireEq "merged repo confirmed defects == 3" stM.ledger.totalConfirmedDefectsObserved 3
    requireEq "merged repo distinct SM1 count == 2 (shared.rs merged across 2 legacy hashes)" stM.ledger.sm1.length 2
    requireTrue "all merged SM1 sources carry canonical acme/merged-hashes prefix"
      (stM.ledger.sm1.all fun r => r.source.repo == mergedRepoId && r.source.render.startsWith "acme/merged-hashes/")
    let sharedSm1 ← match stM.ledger.sm1.find? (fun r => hasSubstr r.source.render "file:src/shared.rs") with
      | some r => pure r
      | none => failTest "missing merged SM1 for file:src/shared.rs"
    requireEq "merged shared.rs SM1 combines both occurrences" sharedSm1.seenOccurrences.length 2
    requireTrue "merged shared.rs SM1 tightened deferred-active to deferred-expired"
      (match sharedSm1.state with | .deferredExpired _ _ => true | _ => false)
    requireEq "merged repo gate escape count == 1" stM.ledger.gateEscapes.length 1
    match stM.ledger.gateEscapes with
    | [esc] =>
      requireEq "merged gate escape canonical repo" esc.repo mergedRepoId
      requireEq "merged gate escape source canonical repo" esc.source.repo mergedRepoId
    | _ => failTest "expected 1 gate escape on merged repo"

  for (label, remoteUrl, expCs, expDef, expEsc) in
      [ ("hash-https", "https://github.com/acme/hash-https.git", 1, 1, 0)
      , ("hash-ssh", "git@github.com:acme/hash-ssh.git", 1, 1, 0)
      , ("merged-hashes", "https://github.com/acme/merged-hashes.git", 2, 3, 1) ] do
    let repoDir := workDir ++ "/repo-" ++ label
    initGitRepoWithRemote repoDir remoteUrl
    let stOut ← runVandv vandvBin #["stats", "--fv", "--repo", repoDir, "--json"] liveHome
    requireEq s!"stats --fv {label} exit (stderr={stOut.stderr})" stOut.exitCode 0
    let stEs ← expectObj s!"stats-{label}" (← expectJson s!"stats-{label}" stOut.stdout)
    let lifeEs ← expectObj s!"stats-{label}.lifetime" (← expectField s!"stats-{label}" stEs "lifetime")
    requireEq s!"stats-{label} repo" (← expectStrField s!"stats-{label}.lifetime" lifeEs "repo") ("acme/" ++ label)
    requireEq s!"stats-{label} total_passed_changesets"
      (← expectNatField s!"stats-{label}.lifetime" lifeEs "total_passed_changesets") expCs
    requireEq s!"stats-{label} total_confirmed_defects_observed"
      (← expectNatField s!"stats-{label}.lifetime" lifeEs "total_confirmed_defects_observed") expDef
    requireEq s!"stats-{label} gate_escape_count"
      (← expectNatField s!"stats-{label}.lifetime" lifeEs "gate_escape_count") expEsc

  requireEq "canonicalOwnerRepoFromRemoteUrl valid https"
    (Store.Codec.canonicalOwnerRepoFromRemoteUrl "https://github.com/acme/repo.git") (some "acme/repo")
  requireEq "canonicalOwnerRepoFromRemoteUrl valid ssh"
    (Store.Codec.canonicalOwnerRepoFromRemoteUrl "ssh://git@github.com/acme/repo.git") (some "acme/repo")
  requireEq "canonicalOwnerRepoFromRemoteUrl valid scp"
    (Store.Codec.canonicalOwnerRepoFromRemoteUrl "git@github.com:acme/repo.git") (some "acme/repo")
  requireEq "canonicalOwnerRepoFromRemoteUrl valid scp leading slash"
    (Store.Codec.canonicalOwnerRepoFromRemoteUrl "git@github.com:/acme/repo.git") (some "acme/repo")
  for badUrl in
      [ "-evilhost:acme/repo.git"
      , "bad host:acme/repo.git"
      , "bad user@github.com:acme/repo.git"
      , "@github.com:acme/repo.git"
      , "[::1]:acme/repo.git"
      , "ext::sh -c evil:acme/repo.git"
      , "file:///tmp/acme/repo.git" ] do
    requireEq s!"canonicalOwnerRepoFromRemoteUrl rejects {badUrl}"
      (Store.Codec.canonicalOwnerRepoFromRemoteUrl badUrl) none

  let invDb := fixturesDir ++ "/v1_hash_sm1_merge_invariants.sqlite3"
  let invHome := workDir ++ "/home-hash-sm1-invariants"
  let invOut ← runVandv vandvBin #["migrate", "db", "--from", invDb, "--as-of-ms", asOfStr, "--json"] invHome
  requireEq s!"sm1 merge invariants migrate exit (out={invOut.stdout}, err={invOut.stderr})" invOut.exitCode 0
  let invEs ← expectObj "sm1-inv" (← expectJson "sm1-inv" invOut.stdout)
  requireEq "sm1-inv parity_ok" (← expectBoolField "sm1-inv" invEs "parity_ok") true
  let invRepos ← expectArrField "sm1-inv" invEs "repos"
  requireEq "sm1-inv repos (malformed SCP stays raw hash)" invRepos
    [.str "acme/sm1-merge", .str "eeee3333ffff"]

  let sm1RepoId ← match RepoId.parse "acme/sm1-merge" with | .ok r => pure r | .error e => failTest (reprStr e)
  match ← Store.withReadOnlyStore invHome Store.defaultDbFileName (fun ro =>
      Store.rehydrateRepoStateReadOnly ro
        { repo := sm1RepoId, owners := NonEmptyList.singleton owner1, humanOnlyGovernance := false }) with
  | .error e => failTest s!"rehydrate acme/sm1-merge failed: {reprStr e}"
  | .ok stInv =>
    let chg1 ← match ChangeId.parse "chg-sm-1" with | .ok c => pure c | .error e => failTest (reprStr e)
    let chg2 ← match ChangeId.parse "chg-sm-2" with | .ok c => pure c | .error e => failTest (reprStr e)
    let occ1 := OccurrenceKey.normalize (NonEmptyList.singleton chg1)
    let occ2 := OccurrenceKey.normalize (NonEmptyList.singleton chg2)
    let findSm1 (needle : String) : IO SM1Record := do
      match stInv.ledger.sm1.find? (fun r => hasSubstr r.source.render needle) with
      | some r => pure r
      | none => failTest s!"missing merged SM1 record for {needle}"

    let rElimRecur ← findSm1 "file:src/elim_recur.rs"
    requireEq "elim+defectDetected takes min churnThreshold" rElimRecur.churnThreshold 2
    requireEq "elim+defectDetected chronological seenOccurrences" rElimRecur.seenOccurrences.toList [occ1, occ2]
    requireTrue "elim+defectDetected transitions to eliminationFalsified citing chg-sm-2"
      (match rElimRecur.state with | .eliminationFalsified _ fOcc => fOcc == occ2 | _ => false)

    let rElimDefer ← findSm1 "file:src/elim_defer.rs"
    requireTrue "elim+deferredActive transitions to eliminationFalsified citing chg-sm-2"
      (match rElimDefer.state with | .eliminationFalsified _ fOcc => fOcc == occ2 | _ => false)

    let rFalsVsDefer ← findSm1 "file:src/falsified_vs_defer.rs"
    requireTrue "eliminationFalsified+deferredExpired never downgrades to deferral"
      (match rFalsVsDefer.state with | .eliminationFalsified _ _ => true | _ => false)

    let rReopVsDefer ← findSm1 "file:src/reopened_vs_defer.rs"
    requireTrue "reopenedByOwner+deferredExpired never downgrades to deferral"
      (match rReopVsDefer.state with | .reopenedByOwner _ _ _ => true | _ => false)

    let rElimUnsettled ← findSm1 "file:src/elim_unsettled.rs"
    requireEq "elim+unsettled defect folds chg-sm-2 into seenOccurrences" rElimUnsettled.seenOccurrences.toList [occ1, occ2]
    requireTrue "elim+unsettled defect falsifies elimination citing chg-sm-2"
      (match rElimUnsettled.state with | .eliminationFalsified _ fOcc => fOcc == occ2 | _ => false)

    let rRevDefer ← findSm1 "file:src/reverse_order_defer.rs"
    requireEq "SQL-reversed deferredActive orders seenOccurrences chronologically [occ2, occ1]"
      rRevDefer.seenOccurrences.toList [occ2, occ1]
    requireTrue "SQL-reversed deferredActive expiry trigger cites newer occ1"
      (match rRevDefer.state with | .deferredExpired _ (.recurrenceOnDistinctChange o) => o == occ1 | _ => false)

    let rPreElimSingle ← findSm1 "file:src/pre_elim_single.rs"
    requireEq "pre-elimination covered unsettled defect preserves seenOccurrences"
      rPreElimSingle.seenOccurrences.toList [occ2, occ1]
    requireTrue "pre-elimination covered unsettled defect preserves eliminatedUpstream"
      (match rPreElimSingle.state with | .eliminatedUpstream _ _ _ => true | _ => false)

    let rPreElimMulti ← findSm1 "file:src/pre_elim_multi.rs"
    requireEq "multi-hash older defectDetected + later eliminatedUpstream orders seenOccurrences [occ2, occ1]"
      rPreElimMulti.seenOccurrences.toList [occ2, occ1]
    requireTrue "multi-hash older unsettled repair defect before elimination preserves eliminatedUpstream"
      (match rPreElimMulti.state with | .eliminatedUpstream _ _ _ => true | _ => false)

    let rPreElimUnseen ← findSm1 "file:src/pre_elim_unseen.rs"
    requireEq "pre-elimination unseen unsettled defect prepends chronologically [occ2, occ1]"
      rPreElimUnseen.seenOccurrences.toList [occ2, occ1]
    requireTrue "pre-elimination unseen unsettled defect preserves eliminatedUpstream"
      (match rPreElimUnseen.state with | .eliminatedUpstream _ _ _ => true | _ => false)

    let rPostElimRepair ← findSm1 "file:src/post_elim_repair.rs"
    requireTrue "post-elimination repair-introduced unsettled defect falsifies eliminatedUpstream citing chg-sm-2"
      (match rPostElimRepair.state with | .eliminationFalsified _ fOcc => fOcc == occ2 | _ => false)

def testMigrateGlobalConfig (vandvBin workDir : String) : IO Unit := do
  let home := workDir ++ "/home-global-cfg"
  let globalDir := workDir ++ "/legacy-global-dir"
  let legacyGlobalYaml :=
    "agent: antigravity\n" ++
    "agent_config:\n" ++
    "  antigravity:\n" ++
    "    model: gemini-4-neon-xhigh\n" ++
    "    effort: xhigh\n" ++
    "    quota_provider: legacy-qp\n" ++
    "agent_path_override:\n" ++
    "  antigravity: \"/opt/bin/agy\"\n" ++
    "agent_args_override:\n" ++
    "  antigravity:\n" ++
    "    - \"--disable-slash-commands\"\n" ++
    "intent:\n" ++
    "  publish_intent: false\n" ++
    "  enabled: true\n" ++
    "log_level: debug\n" ++
    "heavy_work:\n" ++
    "  memory_reserve: 8GiB\n" ++
    "  default_timeout: 1h30m\n" ++
    "auto_fix:\n" ++
    "  review: 1\n" ++
    "  ci: 2\n" ++
    "review:\n" ++
    "  max_fix_rounds: 5\n" ++
    "verify:\n" ++
    "  max_fix_rounds: 4\n" ++
    "rebase:\n" ++
    "  strategy: merge\n" ++
    "daemon_connect_timeout: 3s\n" ++
    "providers:\n" ++
    "  github:\n" ++
    "    draft_pull_requests: true\n"
  let cfgPath := globalDir ++ "/config.yaml"
  writeText cfgPath legacyGlobalYaml

  let prevOut ← runVandv vandvBin #["migrate", "config", "--from", cfgPath, "--json"] home
  requireEq s!"global config preview exit (out={prevOut.stdout}, err={prevOut.stderr})" prevOut.exitCode 0
  let pEs ← expectObj "global.prev" (← expectJson "global.prev" prevOut.stdout)
  requireEq "global preview written false" (← expectBoolField "global.prev" pEs "written") false
  let canonGlobal ← expectStrField "global.prev" pEs "canonical_yaml"
  match decodeGlobalConfigYaml (.content canonGlobal) with
  | .ok decodedG =>
    requireEq "global migrated model" decodedG.antigravity.model (some "gemini-4-neon-xhigh")
    requireEq "global migrated effort" decodedG.antigravity.effort (some "xhigh")
    requireEq "global migrated pathOverride" decodedG.antigravity.pathOverride (some "/opt/bin/agy")
    requireEq "global migrated argsOverride" decodedG.antigravity.argsOverride ["--disable-slash-commands"]
    requireEq "global migrated publishIntent" decodedG.publishIntent false
    requireEq "global migrated memoryReserveMiB" decodedG.heavyWork.memoryReserveMiB (some 8192)
    requireEq "global migrated defaultTimeoutSec" decodedG.heavyWork.defaultTimeoutSec (some 5400)
    requireEq "global migrated draft PRs" decodedG.githubDraftPullRequests true
  | .error e =>
    failTest s!"migrated global config rejected by decodeGlobalConfigYaml: {reprStr e}\nYAML:\n{canonGlobal}"
  for droppedKey in ["log_level", "auto_fix", "review", "verify", "rebase"] do
    requireTrue s!"migrated global YAML omits '{droppedKey}:'" (!(hasSubstr canonGlobal (droppedKey ++ ":")))
    requireTrue s!"global preview retired list records '{droppedKey}'" (hasSubstr prevOut.stdout s!"\"{droppedKey}\"")
  for v1Drop in ["daemon_connect_timeout", "intent.enabled", "agent_config.antigravity.quota_provider"] do
    requireTrue s!"global preview retired list records '{v1Drop}'" (hasSubstr prevOut.stdout s!"\"{v1Drop}\"")
  requireTrue "global preview normalized 1h30m -> 5400s" (hasSubstr canonGlobal "default_timeout: 5400s")

  let writeOut ← runVandv vandvBin #["migrate", "config", "--from", cfgPath, "--write", "--json"] home
  requireEq s!"global config write exit (out={writeOut.stdout}, err={writeOut.stderr})" writeOut.exitCode 0
  let wEs ← expectObj "global.write" (← expectJson "global.write" writeOut.stdout)
  requireEq "global write written true" (← expectBoolField "global.write" wEs "written") true
  match ← lstatPath cfgPath with
  | .ok st => requireEq "global config written with 0600 mode" (st.mode &&& 0o777) 0o600
  | .error e => failTest s!"lstat written global config failed: {reprStr e}"
  let writtenText ← IO.FS.readFile (System.FilePath.mk cfgPath)
  requireEq "written global config matches preview" writtenText canonGlobal

  let rerunOut ← runVandv vandvBin #["migrate", "config", "--from", globalDir, "--write", "--json"] home
  requireEq s!"global config dir rerun exit (out={rerunOut.stdout}, err={rerunOut.stderr})" rerunOut.exitCode 0
  let rEs ← expectObj "global.rerun" (← expectJson "global.rerun" rerunOut.stdout)
  requireEq "global rerun written false" (← expectBoolField "global.rerun" rEs "written") false
  requireEq "global rerun already_canonical true" (← expectBoolField "global.rerun" rEs "already_canonical") true

  let badGlobalDir := workDir ++ "/bad-global-cfg"
  writeText (badGlobalDir ++ "/config.yaml") "bogus_global_knob: true\n"
  let badGOut ← runVandv vandvBin #["migrate", "config", "--from", badGlobalDir ++ "/config.yaml", "--json"] home
  requireJsonErrorContains "unknown global config key refused fail-closed" badGOut "unsupported config key 'bogus_global_knob' refused fail-closed"

  let symGlobalDir := workDir ++ "/sym-global-cfg"
  writeText (symGlobalDir ++ "/real-global.yaml") "agent: auto\n"
  makeSymlink (symGlobalDir ++ "/real-global.yaml") (symGlobalDir ++ "/config.yaml")
  let symGFileOut ← runVandv vandvBin #["migrate", "config", "--from", symGlobalDir ++ "/config.yaml", "--json"] home
  requireJsonErrorContains "symlink global config.yaml refused" symGFileOut "symlinkRefused"
  let symGDirOut ← runVandv vandvBin #["migrate", "config", "--from", symGlobalDir, "--json"] home
  requireJsonErrorContains "symlink global config.yaml via dir refused" symGDirOut "symlinkRefused"

public def main (args : List String) : IO UInt32 := do
  match args with
  | [vandvBin, fixturesDir, workDir, repoRoot, fixtureBin] =>
    testCliArgValidation vandvBin workDir
    testWalSourceReadOnlyIsolation vandvBin fixturesDir workDir
    testMigrateDbDryRunLiveBackupAndLocks vandvBin fixturesDir workDir fixtureBin
    testMigrateHashRepoIdsAndMerge vandvBin fixturesDir workDir
    testMigrateDbRefusalsAndRollback vandvBin fixturesDir workDir
    testMigrateConfigPositive vandvBin workDir repoRoot
    testMigrateGlobalConfig vandvBin workDir
    testMigrateConfigRefusalsAndNoFallback vandvBin workDir
    IO.println "MigrateTest: all 10-table DB migration, WAL RO isolation, lock contention, real WAL backup, parity, rollback, config translation, and zero-fallback tests passed"
    return 0
  | _ =>
    IO.eprintln "usage: vandv-migrate-test <vandv-bin> <fixtures-dir> <work-dir> <repo-root> <fixture-bin>"
    return 2
