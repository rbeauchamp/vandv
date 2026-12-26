module

public import VandVCLI.Args
public import VandVShell.Driver
public import VandVShell.GC

open VandVCore

@[expose] public section

namespace VandVCLI.Format

def isToonNumericLike (s : String) : Bool :=
  match s.toList with
  | [] => false
  | '-' :: rest => !rest.isEmpty && rest.all (fun c => isAsciiDigit c || c == '.')
  | cs => cs.all (fun c => isAsciiDigit c || c == '.')

def toonNeedsQuote (s : String) : Bool :=
  s.isEmpty ||
  s == "true" ||
  s == "false" ||
  s == "null" ||
  isToonNumericLike s ||
  s.startsWith " " ||
  s.endsWith " " ||
  s.toList.any fun c =>
    c == ',' || c == ':' || c == '"' || c == '\\' ||
    c == '\n' || c == '\r' || c == '\t' ||
    c == '[' || c == ']' || c == '{' || c == '}'

def toonScalar : JsonValue → Option String
  | .null => some "null"
  | .bool true => some "true"
  | .bool false => some "false"
  | .num n => some (String.ofList (renderJsonNumberChars n))
  | .str s => some (if toonNeedsQuote s then renderJson (.str s) else s)
  | .arr _ | .obj _ => none

def indentPad (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

def extractTabularRows (items : List JsonValue) : Option (List String × List (List String)) :=
  match items with
  | [] => none
  | (.obj firstEntries) :: _ =>
    let cols := firstEntries.map Prod.fst
    if cols.isEmpty then
      none
    else
      let rec collect : List JsonValue → List (List String) → Option (List (List String))
        | [], acc => some acc.reverse
        | (.obj es) :: rest, acc =>
          if es.map Prod.fst != cols then
            none
          else
            let vals := es.map (fun p => toonScalar p.2)
            if vals.any Option.isNone then
              none
            else
              collect rest ((vals.filterMap id) :: acc)
        | _ :: _, _ => none
      match collect items [] with
      | some rows => some (cols, rows)
      | none => none
  | _ => none

def renderToonValue (indent : Nat) : Nat → JsonValue → List String
  | 0, v => [indentPad indent ++ renderJson v]
  | fuel + 1, v =>
    match toonScalar v with
    | some s => [indentPad indent ++ s]
    | none =>
      match v with
      | .obj [] => [indentPad indent ++ "{}"]
      | .obj entries =>
        entries.flatMap fun (k, val) =>
          let p := indentPad indent
          match toonScalar val with
          | some s => [p ++ k ++ ": " ++ s]
          | none =>
            match val with
            | .obj [] => [p ++ k ++ ": {}"]
            | .obj sub =>
              (p ++ k ++ ":") :: renderToonValue (indent + 2) fuel (.obj sub)
            | .arr [] => [p ++ k ++ "[0]:"]
            | .arr items =>
              let prims := items.map toonScalar
              if prims.all Option.isSome then
                [p ++ k ++ "[" ++ toString items.length ++ "]: " ++
                  String.intercalate "," (prims.filterMap id)]
              else
                match extractTabularRows items with
                | some (cols, rows) =>
                  let hdr := p ++ k ++ "[" ++ toString items.length ++ "]{" ++
                    String.intercalate "," cols ++ "}:"
                  let rowLines := rows.map fun r =>
                    indentPad (indent + 2) ++ String.intercalate "," r
                  hdr :: rowLines
                | none =>
                  let hdr := p ++ k ++ "[" ++ toString items.length ++ "]:"
                  let itemLines := items.flatMap fun it =>
                    match renderToonValue (indent + 2) fuel it with
                    | [] => []
                    | first :: rest =>
                      let trimmedFirst := (first.dropPrefix (indentPad (indent + 2))).toString
                      (indentPad (indent + 2) ++ "- " ++ trimmedFirst) ::
                        (rest.map fun ln => "  " ++ ln)
                  hdr :: itemLines
            | _ => [p ++ k ++ ": " ++ renderJson val]
      | .arr [] => [indentPad indent ++ "[]"]
      | .arr items =>
        items.flatMap fun it =>
          match renderToonValue (indent + 2) fuel it with
          | [] => []
          | first :: rest =>
            let trimmedFirst := (first.dropPrefix (indentPad (indent + 2))).toString
            (indentPad indent ++ "- " ++ trimmedFirst) :: rest
      | _ => [indentPad indent ++ renderJson v]

def renderToon (v : JsonValue) : String :=
  String.intercalate "\n" (renderToonValue 0 32 v)

def renderView (asJson : Bool) (v : JsonValue) : String :=
  if asJson then renderJson v else renderToon v

def emitView (asJson : Bool) (v : JsonValue) : IO Unit :=
  IO.println (renderView asJson v)

def capabilitiesValue : JsonValue :=
  .obj
    [ ("tool", .str VandVCore.toolName)
    , ("version", .str VandVCore.toolVersion)
    , ("schema_version", JsonValue.ofNat VandVCore.currentSchemaVersion)
    , ("no_daemon", .bool true)
    , ("concurrency_mode", .str "fail-fast")
    , ("stage_and_prompt_hook", .bool true)
    , ("formats", .arr [.str "toon", .str "json"])
    , ("exit_codes", .obj
        [ ("ok", JsonValue.ofNat exitOk.toNat)
        , ("failed", JsonValue.ofNat exitFailed.toNat)
        , ("usage", JsonValue.ofNat exitUsage.toNat)
        , ("parked", JsonValue.ofNat exitParked.toNat)
        , ("contention", JsonValue.ofNat exitContention.toNat) ])
    , ("commands", .arr (unifiedSubcommands.map JsonValue.str)) ]

def lockProbeStateWire : VandVShell.Locks.LockProbeState → String
  | .missing => "missing"
  | .heldByWriter => "held"
  | .unlocked => "unlocked"

def statusProbeToJson
    (repoLabel : String)
    (fallbackBranch? : Option String)
    (probe : VandVShell.Locks.StatusProbeResult)
    (nowMs : Nat) : JsonValue :=
  let obsName := probe.observed.wireName
  let runObj : JsonValue :=
    match probe.status with
    | none =>
      .obj
        [ ("id", .null)
        , ("branch", match fallbackBranch? with | some b => .str b | none => .null)
        , ("changeset_id", .null)
        , ("status", .str obsName)
        , ("liveness", .str obsName)
        , ("parked", .bool false)
        , ("awaiting_agent", .bool false)
        , ("has_gate", .bool false)
        , ("active_steps", .arr [])
        , ("pending_recheck", .arr [])
        , ("open_defect_count", JsonValue.ofNat 0)
        , ("passed_with_override", .bool false)
        , ("awaiting_effect_key", .null)
        , ("parking_reasons", .arr []) ]
    | some v =>
      let activeSteps : List JsonValue :=
        match v.activeStep with
        | none => []
        | some st =>
          [ .obj
              [ ("step", .str (checkStepWireName st))
              , ("status", .str obsName)
              , ("active_seconds", JsonValue.ofNat (v.activeSeconds nowMs))
              , ("round_active_seconds", JsonValue.ofNat (v.roundActiveSeconds nowMs))
              , ("round", JsonValue.ofNat v.sweepsCompleted)
              , ("fix_round", JsonValue.ofNat v.repairRounds)
              , ("fix_budget", JsonValue.ofNat v.fixBudget)
              , ("last_activity", match v.lastActivityAtMs with | some ts => JsonValue.ofNat ts | none => .null) ] ]
      let effBranch :=
        match v.branch with
        | some b => some b.branch
        | none => fallbackBranch?
      .obj
        [ ("id", match v.runId with | some r => .str r.value | none => .null)
        , ("branch", match effBranch with | some b => .str b | none => .null)
        , ("changeset_id", match v.changeSetId with | some c => .str c.value | none => .null)
        , ("status", .str obsName)
        , ("liveness", .str obsName)
        , ("parked", .bool v.parked)
        , ("awaiting_agent", .bool (probe.observed == .working && v.awaitingAgent))
        , ("has_gate", .bool v.hasGate)
        , ("active_steps", .arr activeSteps)
        , ("pending_recheck", .arr (v.pendingRecheck.map fun st => .str (checkStepWireName st)))
        , ("open_defect_count", JsonValue.ofNat v.openDefectCount)
        , ("passed_with_override", .bool v.passedWithOverride)
        , ("awaiting_effect_key", match v.awaitingEffectKey with | some k => .str k.render | none => .null)
        , ("parking_reasons", .arr (v.parkingReasons.map fun r => .str (reprStr r))) ]
  .obj
    [ ("repo", .str repoLabel)
    , ("lock_state", .str (lockProbeStateWire probe.lockState))
    , ("reprobed", .bool probe.reprobed)
    , ("run", runObj) ]

def auditReceiptToJson (r : AuditReceiptView) : JsonValue :=
  .obj
    [ ("repo", .str r.repo.value)
    , ("run_id", match r.runId with | some id => .str id.value | none => .null)
    , ("policy_digest", match r.policyDigest with | some d => .str d.value | none => .null)
    , ("validated_head", match r.validatedHead with | some h => .str h.value | none => .null)
    , ("passed", .bool r.passed)
    , ("passed_with_override", .bool r.passedWithOverride)
    , ("pr_ref", match r.prRef with | some p => .str p.value | none => .null) ]

def driverResultToJson (res : VandVShell.Driver.DriverResult) (nowMs : Nat) : JsonValue :=
  let outcomeStr : String :=
    if res.receipt.passed then "checks-passed"
    else if res.status.parked then "parked"
    else res.status.liveness.wireName
  .obj
    [ ("outcome", .str outcomeStr)
    , ("run_id", .str res.runId.value)
    , ("final_seq_no", JsonValue.ofNat res.finalSeqNo)
    , ("commands_executed", JsonValue.ofNat res.commandsExecuted)
    , ("worktree_dir", match res.worktreeDir with | some d => .str d | none => .null)
    , ("status", res.status.toJson nowMs)
    , ("receipt", auditReceiptToJson res.receipt) ]

def gcReceiptToJson (r : VandVShell.GC.GCReceipt) : JsonValue :=
  .obj
    [ ("skipped_contended", .bool r.skippedContended)
    , ("cold_missing_home", .bool r.coldMissingHome)
    , ("scanned_keys", JsonValue.ofNat r.scannedKeys)
    , ("reaped_lock_files", .arr (r.reapedLockFiles.map JsonValue.str))
    , ("reaped_artifacts", .arr (r.reapedArtifacts.map JsonValue.str))
    , ("skipped_live_held", .arr (r.skippedLiveHeld.map JsonValue.str))
    , ("skipped_non_terminal", .arr (r.skippedNonTerminal.map JsonValue.str))
    , ("skipped_within_retention", .arr (r.skippedWithinRetention.map JsonValue.str))
    , ("skipped_unknown", .arr (r.skippedUnknown.map JsonValue.str))
    , ("skipped_unsafe", .arr (r.skippedUnsafe.map JsonValue.str)) ]

def syncModeWire : VandVShell.Custody.SyncRecoveryMode → String
  | .recover => "recover"
  | .keepLocal => "keep-local"
  | .adoptPublished => "adopt-published"

def syncOutcomeToJson
    (repoId : RepoId)
    (branchName : String)
    (out : VandVShell.Custody.SyncRecoveryOutcome) : JsonValue :=
  .obj
    [ ("repo", .str repoId.value)
    , ("branch", .str branchName)
    , ("mode", .str (syncModeWire out.mode))
    , ("changed", .bool out.changed)
    , ("resulting_custody", .str (reprStr out.resultingCustody))
    , ("local_archive_ref", match out.localArchiveRef with | some r => .str r | none => .null) ]

def isNofileErrorText (msg : String) : Bool :=
  let low := asciiLower msg
  (low.splitOn "emfile").length > 1 ||
  (low.splitOn "enfile").length > 1 ||
  (low.splitOn "too many open files").length > 1 ||
  (low.splitOn "oserror 23").length > 1 ||
  (low.splitOn "oserror 24").length > 1

def annotateNofileError (nofileLimit? : Option UInt64) (msg : String) : String :=
  if isNofileErrorText msg then
    let limDesc :=
      match nofileLimit? with
      | some n => toString n
      | none => "unknown"
    msg ++ s!" [file descriptor limit exhausted (EMFILE/ENFILE); active RLIMIT_NOFILE={limDesc}; raise ulimit -n]"
  else
    msg

def emitError (asJson : Bool) (nofileLimit? : Option UInt64) (code : UInt32) (msg : String) : IO UInt32 := do
  let annotated := annotateNofileError nofileLimit? msg
  if asJson then
    IO.println (renderJson (.obj
      [ ("ok", .bool false)
      , ("exit_code", JsonValue.ofNat code.toNat)
      , ("error", .str annotated) ]))
  else
    IO.eprintln (VandVCore.toolName ++ ": " ++ annotated)
  return code

end VandVCLI.Format
