module

public import VandVCLI.Context
public import VandVCLI.Format
public import VandVShell.Migrate

open VandVCore
open VandVShell

public section

namespace VandVCLI.Migrate

def classifyMigrateError : VandVShell.Migrate.MigrateError → UInt32
  | .invalidPath _ => exitUsage
  | .lock (.contentionRejected _ _) => exitContention
  | .lock (.posix .wouldBlock) => exitContention
  | _ => exitFailed

def runMigrateDbCmd (opts : MigrateDbOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let fromPath ← match opts.fromPath with
    | some p => pure p
    | none => return ← Format.emitError opts.json nofileLimit? exitUsage "migrate db requires --from <v1-db>"
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let extraOwners ← match mapExcept ActorId.parse opts.owners with
    | .ok xs => pure xs
    | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"invalid --owner actor: {reprStr e}"
  let fallbackOwner ← Context.resolveDefaultOwnerActor
  let nowMs ← Context.currentWallClockMs
  let req : VandVShell.Migrate.MigrateDbRequest :=
    { vandvHome
      sourceDbPath := fromPath
      dryRun := opts.dryRun
      extraOwners
      fallbackOwner
      nowMs
      asOfMsOverride := opts.asOfMs }
  match ← VandVShell.Migrate.runMigrateDb req with
  | .error err =>
    return ← Format.emitError opts.json nofileLimit? (classifyMigrateError err) err.describe
  | .ok receipt =>
    Format.emitView opts.json (VandVShell.Migrate.encodeMigrateDbReceipt receipt)
    return exitOk

def emitConfigGuidanceToStderr (r : VandVShell.Migrate.MigrateConfigReceipt) : IO Unit := do
  for chg in r.renames do
    IO.eprintln s!"vandv migrate config: translated {chg.fromKey} -> {chg.toKey} ({chg.detail})"
  for ret in r.retired do
    IO.eprintln s!"vandv migrate config: retired key '{ret.key}': {ret.guidance}"
  for note in r.notes do
    IO.eprintln s!"vandv migrate config: note '{note.key}': {note.guidance}"

def encodeConfigWriteSummaryToon (r : VandVShell.Migrate.MigrateConfigReceipt) : JsonValue :=
  .obj
    [ ("ok", .bool true)
    , ("command", .str "migrate config")
    , ("source_path", .str r.sourcePath)
    , ("target_path", .str r.targetPath)
    , ("source_was_canonical", .bool r.sourceWasCanonical)
    , ("written", .bool r.written)
    , ("already_canonical", .bool r.alreadyCanonical)
    , ("policy_digest", .str r.policyDigest.value)
    , ("renames", .arr (r.renames.map VandVShell.Migrate.encodeConfigChangeEntry))
    , ("retired", .arr (r.retired.map VandVShell.Migrate.encodeConfigGuidanceEntry))
    , ("notes", .arr (r.notes.map VandVShell.Migrate.encodeConfigGuidanceEntry)) ]

def runMigrateConfigCmd (opts : MigrateConfigOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let fromPath ← match opts.fromPath with
    | some p => pure p
    | none => return ← Format.emitError opts.json nofileLimit? exitUsage "migrate config requires --from <repo-or-file>"
  let req : VandVShell.Migrate.MigrateConfigRequest :=
    { fromPath, write := opts.write }
  match ← VandVShell.Migrate.runMigrateConfig req with
  | .error err =>
    return ← Format.emitError opts.json nofileLimit? (classifyMigrateError err) err.describe
  | .ok receipt =>
    if opts.json then
      Format.emitView true (VandVShell.Migrate.encodeMigrateConfigReceipt receipt)
    else if opts.write then
      Format.emitView false (encodeConfigWriteSummaryToon receipt)
    else
      emitConfigGuidanceToStderr receipt
      IO.print receipt.canonicalYaml
    return exitOk

end VandVCLI.Migrate
