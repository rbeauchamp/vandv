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

def ownershipToJson (own? : Option RepoOwnership) : JsonValue :=
  match own? with
  | none => .null
  | some own =>
    .obj
      [ ("owners", .arr (own.owners.toList.map fun a => .str a.value))
      , ("human_only_governance", .bool own.humanOnlyGovernance) ]

def activeStepsToJson (v : RunStatusView) (obsName : String) (nowMs : Nat) : List JsonValue :=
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

def statusProbeToJson
    (repoLabel : String)
    (fallbackBranch? : Option String)
    (probe : VandVShell.Locks.StatusProbeResult)
    (nowMs : Nat)
    (ownership? : Option RepoOwnership := none) : JsonValue :=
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
        , ("active_steps", .arr (activeStepsToJson v obsName nowMs))
        , ("pending_recheck", .arr (v.pendingRecheck.map fun st => .str (checkStepWireName st)))
        , ("open_defect_count", JsonValue.ofNat v.openDefectCount)
        , ("passed_with_override", .bool v.passedWithOverride)
        , ("awaiting_effect_key", match v.awaitingEffectKey with | some k => .str k.render | none => .null)
        , ("parking_reasons", .arr (v.parkingReasons.map fun r => .str (reprStr r))) ]
  .obj
    [ ("repo", .str repoLabel)
    , ("ownership", ownershipToJson ownership?)
    , ("lock_state", .str (lockProbeStateWire probe.lockState))
    , ("reprobed", .bool probe.reprobed)
    , ("run", runObj) ]

def statusAllEntryToJson
    (entry : VandVShell.Locks.NonTerminalRunProbe)
    (ownership? : Option RepoOwnership)
    (nowMs : Nat) : JsonValue :=
  let obsName := entry.probe.observed.wireName
  let lockWire := lockProbeStateWire entry.probe.lockState
  match entry.probe.status with
  | none =>
    let effBranch? := if entry.fallbackBranch.isEmpty then none else some entry.fallbackBranch
    .obj
      [ ("repo", .str entry.repo.value)
      , ("run_id", .str entry.runId.value)
      , ("branch", match effBranch? with | some b => .str b | none => .null)
      , ("changeset_id", .null)
      , ("status", .str obsName)
      , ("liveness", .str obsName)
      , ("parked", .bool false)
      , ("awaiting_agent", .bool false)
      , ("has_gate", .bool false)
      , ("lock_state", .str lockWire)
      , ("reprobed", .bool entry.probe.reprobed)
      , ("active_steps", .arr [])
      , ("pending_recheck", .arr [])
      , ("open_defect_count", JsonValue.ofNat 0)
      , ("passed_with_override", .bool false)
      , ("awaiting_effect_key", .null)
      , ("parking_reasons", .arr [])
      , ("ownership", ownershipToJson ownership?) ]
  | some v =>
    let effBranch? :=
      match v.branch with
      | some b => some b.branch
      | none => if entry.fallbackBranch.isEmpty then none else some entry.fallbackBranch
    .obj
      [ ("repo", .str entry.repo.value)
      , ("run_id", .str entry.runId.value)
      , ("branch", match effBranch? with | some b => .str b | none => .null)
      , ("changeset_id", match v.changeSetId with | some c => .str c.value | none => .null)
      , ("status", .str obsName)
      , ("liveness", .str obsName)
      , ("parked", .bool v.parked)
      , ("awaiting_agent", .bool (entry.probe.observed == .working && v.awaitingAgent))
      , ("has_gate", .bool v.hasGate)
      , ("lock_state", .str lockWire)
      , ("reprobed", .bool entry.probe.reprobed)
      , ("active_steps", .arr (activeStepsToJson v obsName nowMs))
      , ("pending_recheck", .arr (v.pendingRecheck.map fun st => .str (checkStepWireName st)))
      , ("open_defect_count", JsonValue.ofNat v.openDefectCount)
      , ("passed_with_override", .bool v.passedWithOverride)
      , ("awaiting_effect_key", match v.awaitingEffectKey with | some k => .str k.render | none => .null)
      , ("parking_reasons", .arr (v.parkingReasons.map fun r => .str (reprStr r)))
      , ("ownership", ownershipToJson ownership?) ]

def statusAllToJson
    (repoFilter? : Option String)
    (coldMissingHome : Bool)
    (entries : List (VandVShell.Locks.NonTerminalRunProbe × Option RepoOwnership))
    (nowMs : Nat) : JsonValue :=
  .obj
    [ ("repo", match repoFilter? with | some r => .str r | none => .null)
    , ("cold_missing_home", .bool coldMissingHome)
    , ("runs", .arr (entries.map fun (e, own?) => statusAllEntryToJson e own? nowMs)) ]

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

def reapedOrphanRunToJson (r : VandVShell.GC.ReapedOrphanRun) : JsonValue :=
  .obj
    [ ("repo", .str r.repo)
    , ("run_id", .str r.runId)
    , ("branch", .str r.branch)
    , ("trigger", .str r.trigger)
    , ("reason", .str r.reason)
    , ("archive_ref", match r.archiveRef with | some a => .str a | none => .null)
    , ("worktree_removed", .bool r.worktreeRemoved) ]

def gcReceiptToJson (r : VandVShell.GC.GCReceipt) : JsonValue :=
  .obj
    [ ("skipped_contended", .bool r.skippedContended)
    , ("cold_missing_home", .bool r.coldMissingHome)
    , ("scanned_keys", JsonValue.ofNat r.scannedKeys)
    , ("reaped_lock_files", .arr (r.reapedLockFiles.map JsonValue.str))
    , ("reaped_artifacts", .arr (r.reapedArtifacts.map JsonValue.str))
    , ("reaped_orphan_runs", .arr (r.reapedOrphanRuns.map reapedOrphanRunToJson))
    , ("skipped_live_held", .arr (r.skippedLiveHeld.map JsonValue.str))
    , ("skipped_non_terminal", .arr (r.skippedNonTerminal.map JsonValue.str))
    , ("skipped_active_branch", .arr (r.skippedActiveBranch.map JsonValue.str))
    , ("skipped_unverifiable", .arr (r.skippedUnverifiable.map JsonValue.str))
    , ("skipped_dirty_or_moved", .arr (r.skippedDirtyOrMoved.map JsonValue.str))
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

def isSecretLogToken (tok : String) : Bool :=
  VandVShell.GitHub.credentialTokenPrefixes.any (fun pat => VandVShell.Host.containsSubstr tok pat) ||
  (VandVShell.GitHub.splitByPred VandVShell.GitHub.isAlnumAscii tok).any VandVShell.GitHub.isAwsAccessKeyToken

def sanitizeLogChar (c : Char) : Char :=
  if c == '\t' || (32 ≤ c.toNat && c.toNat ≤ 126) || c.toNat ≥ 128 then c else '?'

def redactSecretTokensInLine (line : String) : String :=
  let flushTok (tokRev : List Char) (outRev : List Char) : List Char :=
    if tokRev.isEmpty then
      outRev
    else
      let tok := String.ofList tokRev.reverse
      if isSecretLogToken tok then
        "[REDACTED]".toList.reverse ++ outRev
      else
        tokRev ++ outRev
  let rec go (cs : List Char) (tokRev : List Char) (outRev : List Char) : List Char :=
    match cs with
    | [] => (flushTok tokRev outRev).reverse
    | c :: rest =>
      if VandVShell.GitHub.isTokenIdChar c then
        go rest (c :: tokRev) outRev
      else
        let out' := flushTok tokRev outRev
        go rest [] (sanitizeLogChar c :: out')
  String.ofList (go line.toList [] [])

def isPrivateKeyStartLine (line : String) : Bool :=
  VandVShell.GitHub.hasPrivateKeyStartMarker line

def isPrivateKeyEndLine (line : String) : Bool :=
  VandVShell.GitHub.hasPrivateKeyEndMarker line

def isPemFenceLine (line : String) : Bool :=
  VandVShell.Host.containsSubstr line "----"

def redactSecretsForLog (text : String) : String :=
  let step (acc : Bool × List String) (line : String) : Bool × List String :=
    let (inKey, outRev) := acc
    if inKey then
      if isPemFenceLine line && isPrivateKeyEndLine line then (false, outRev)
      else (true, outRev)
    else if isPrivateKeyStartLine line then
      let stillIn := isPemFenceLine line && !isPrivateKeyEndLine line
      (stillIn, "[REDACTED_PRIVATE_KEY]" :: outRev)
    else
      (false, redactSecretTokensInLine line :: outRev)
  let (_, revLines) := (VandVShell.Host.splitLines text).foldl step (false, [])
  String.intercalate "\n" revLines.reverse

def formatConfirmedFindingBrief (f : ConfirmedDefectFinding) : String :=
  s!"{f.findingId.value} ({f.source.render}): {redactSecretsForLog f.description}"

def formatVerifyVerdictBrief : VerifyVerdict → String
  | .go cs _ => s!"go ({cs.length} claim(s))"
  | .noGo cs => s!"no-go ({cs.length} claim(s))"
  | .inconclusive r => s!"inconclusive ({redactSecretsForLog r})"
  | .noSurface cs => s!"no-surface ({cs.length} claim(s))"

def formatInstanceProposalBrief : InstanceProposal → String
  | .fixedBeforeLanding => "fixed-before-landing"
  | .requestScopedShippedException _ => "scoped-shipped-exception"

def formatSystemicProposalBrief : SystemicProposal → String
  | .keepStanding => "keep-standing"
  | .proposeEliminatedUpstream _ _ => "eliminated-upstream"
  | .proposeDeferredWithinBounds _ => "deferred-within-bounds"
  | .requestOwnerAcceptedRisk _ => "owner-accepted-risk"

def formatPass1AutoEditBrief : Pass1AutoEditKind → String
  | .documentFactualDefect => "document-factual-defect"
  | .lintFactualDefect => "lint-factual-defect"
  | .deterministicMechanicalFormat => "deterministic-mechanical-format"

def journalEventDetail (ev : PersistedEvent) : Option String :=
  let raw? : Option String :=
    match ev with
    | .enterChangeSet req =>
      some s!"branch={req.branch.branch} changes={req.changes.length}"
    | .reviewStepReported _ rep =>
      let confirmed := rep.findings.filterMap fun
        | .confirmedDefect f => some (formatConfirmedFindingBrief f)
        | _ => none
      if confirmed.isEmpty then
        some s!"clean (reviewed={rep.reviewedPaths.length}, 0 confirmed defects)"
      else
        some s!"{confirmed.length} confirmed defect(s): {String.intercalate "; " confirmed}"
    | .verifyStepReported _ rep =>
      let vStr := formatVerifyVerdictBrief rep.verdict
      let confirmed := rep.findings.filterMap fun
        | .confirmedDefect f => some (formatConfirmedFindingBrief f)
        | _ => none
      if confirmed.isEmpty then
        some s!"verdict={vStr}"
      else
        some s!"verdict={vStr}; {confirmed.length} confirmed defect(s): {String.intercalate "; " confirmed}"
    | .pass1AutoEditReported _ step kind _ _ _ defects _ =>
      if defects.isEmpty then
        some s!"{checkStepWireName step} ({formatPass1AutoEditBrief kind})"
      else
        let items := defects.map formatConfirmedFindingBrief
        some s!"{checkStepWireName step} ({formatPass1AutoEditBrief kind}): {defects.length} confirmed defect(s): {String.intercalate "; " items}"
    | .cleanStepCompleted _ step _ =>
      some s!"{checkStepWireName step} clean"
    | .submitClosureProposals _ ps =>
      let items := ps.toList.map fun p =>
        s!"{p.defectId.value} ({formatInstanceProposalBrief p.instanceAction}/{formatSystemicProposalBrief p.systemicAction})"
      some s!"{ps.length} proposal(s): {String.intercalate "; " items}"
    | .ownerDecided _ dec =>
      some s!"actor={dec.authorityRecord.actor.value} ({dec.authorityRecord.principal.wireName})"
    | .ejectChange _ cid dst =>
      some s!"change={cid.value} destination={dst.value}"
    | .effectCompleted key outcome =>
      match outcome with
      | .effectFailed detail => some s!"{key.tag.wireName} failed: {redactSecretsForLog detail}"
      | .resweepWorktreePrepared head cl prepOk mods =>
        some s!"{key.tag.wireName} head={head.value} clean={cl == .clean} prepare_ok={prepOk} modified={mods.length}"
      | .pushCasConflict obs => some s!"{key.tag.wireName} CAS conflict (remote={obs.value})"
      | .pullRequestPublished prRef _ _ _ _ => some s!"{key.tag.wireName} published {prRef.value}"
      | _ => some s!"{key.tag.wireName} completed"
    | .reconcilePendingEffect key _ =>
      some s!"reconciled {key.tag.wireName}"
    | .resumeInterruptedStep _ head _ =>
      some s!"resumed at {head.value}"
    | .authorResweep _ head actors =>
      let actorStr := String.intercalate ", " (actors.toList.map (·.value))
      some s!"author re-sweep requested at {head.value} (actors={actorStr})"
    | .reapOrphanRun req =>
      some s!"orphan GC reaped ({redactSecretsForLog req.reason})"
    | .forgeCIReported _ ci =>
      match ci with
      | .checksPassed _ => some "CI checks passed"
      | .noCiConfigured _ => some "no CI configured"
      | .emptyChecksRefused _ => some "empty CI checks refused"
      | .checksPending _ => some "CI checks pending"
      | .checksFailed _ names => some s!"CI checks failed: {String.intercalate ", " names.toList}"
      | .reviewBotParked _ bot => some s!"CI review bot parked: {bot}"
    | .recordGateEscape esc =>
      some s!"gate escape {esc.escapeId.value} ({esc.source.render}): {redactSecretsForLog esc.description}"
  raw?.map redactSecretsForLog

def journalEntrySummaryJson (e : JournalEntry) : JsonValue :=
  let rid? := (VandVShell.Store.eventRunId? e.event).map (·.value)
  .obj
    [ ("seq_no", JsonValue.ofNat e.seqNo)
    , ("timestamp_ms", JsonValue.ofNat e.timestampMs)
    , ("run_id", match rid? with | some r => .str r | none => .null)
    , ("kind", .str (VandVShell.Store.Codec.persistedEventKind e.event))
    , ("detail", match journalEventDetail e.event with | some d => .str d | none => .null) ]

def defectToLogJson (runId : RunId) (branchName : Option String) (d : ChangeDefect) : JsonValue :=
  .obj
    [ ("defect_id", .str d.defectId.value)
    , ("run_id", .str runId.value)
    , ("branch", match branchName with | some b => .str b | none => .null)
    , ("source", .str d.source.render)
    , ("attributed_changes", .arr (d.attributedChanges.toList.map fun c => .str c.value))
    , ("description", .str (redactSecretsForLog d.description))
    , ("root_causes", .arr (d.rootCauses.toList.map fun rc =>
        .obj [("stage", .str rc.stage.wireName), ("summary", .str (redactSecretsForLog rc.summary))]))
    , ("repair_introduced", .bool d.repairIntroduced)
    , ("detected_at_head", .str d.detectedAtHead.value)
    , ("status", .str (if d.isClosed then "closed" else "open"))
    , ("instance_closure", match d.instanceClosure with
        | some ic => .str (VandVShell.Store.Codec.instanceClosureKindWire ic)
        | none => .null)
    , ("systemic_closure", match d.systemicClosure with
        | some sc => .str (VandVShell.Store.Codec.systemicClosureKindWire sc)
        | none => .null) ]

def historicalFindingToLogJson
    (runId : RunId)
    (branchName? : Option String)
    (headSha : CommitSha)
    (f : ConfirmedDefectFinding) : JsonValue :=
  .obj
    [ ("defect_id", .str s!"def-{f.findingId.value}")
    , ("run_id", .str runId.value)
    , ("branch", match branchName? with | some b => .str b | none => .null)
    , ("source", .str f.source.render)
    , ("attributed_changes", .arr (f.attributedChanges.toList.map fun c => .str c.value))
    , ("description", .str (redactSecretsForLog f.description))
    , ("root_causes", .arr (f.rootCauses.toList.map fun rc =>
        .obj [("stage", .str rc.stage.wireName), ("summary", .str (redactSecretsForLog rc.summary))]))
    , ("repair_introduced", .bool f.repairIntroduced)
    , ("detected_at_head", .str headSha.value)
    , ("status", .str "historical")
    , ("instance_closure", .null)
    , ("systemic_closure", .null) ]

def extractHistoricalDefectsFromEntries
    (entries : List JournalEntry)
    (coveredRunIds : List RunId) : List JsonValue :=
  let branchByRun : List (RunId × String) :=
    entries.filterMap fun e =>
      match e.event with
      | .enterChangeSet req => some (req.runId, req.branch.branch)
      | _ => none
  let lookupBranch (rid : RunId) : Option String :=
    (branchByRun.find? fun p => p.1 == rid).map Prod.snd
  let rec collectFindings
      (xs : List JournalEntry)
      (seenKeys : List (RunId × DefectSource × OccurrenceKey × String × Bool))
      (accRev : List JsonValue) : List JsonValue :=
    match xs with
    | [] => accRev.reverse
    | e :: rest =>
      let pairs : List (RunId × CommitSha × ConfirmedDefectFinding) :=
        match e.event with
        | .reviewStepReported rid rep =>
          rep.findings.filterMap fun
            | .confirmedDefect f => some (rid, rep.headSha, f)
            | _ => none
        | .verifyStepReported rid rep =>
          rep.findings.filterMap fun
            | .confirmedDefect f => some (rid, rep.headSha, f)
            | _ => none
        | .pass1AutoEditReported rid _ kind headSha _ _ defects _ =>
          if kind.emitsConfirmedDefect then defects.map (fun f => (rid, headSha, f)) else []
        | _ => []
      let (seen', acc') :=
        pairs.foldl
          (fun (sAcc, jAcc) (rid, sha, f) =>
            if coveredRunIds.contains rid then
              (sAcc, jAcc)
            else
              let key := (rid, f.source, f.attributedChanges, f.contentKey, f.repairIntroduced)
              if sAcc.contains key then
                (sAcc, jAcc)
              else
                (key :: sAcc, historicalFindingToLogJson rid (lookupBranch rid) sha f :: jAcc))
          (seenKeys, accRev)
      collectFindings rest seen' acc'
  collectFindings entries [] []

def logsViewToJson
    (repoLabel : String)
    (runId? : Option RunId)
    (coldMissingHome : Bool)
    (status? : Option String)
    (parked : Bool)
    (parkingReasons : List String)
    (defects : List JsonValue)
    (entries : List JournalEntry)
    (stepLogs : List JsonValue) : JsonValue :=
  .obj
    [ ("repo", .str repoLabel)
    , ("run_id", match runId? with | some r => .str r.value | none => .null)
    , ("cold_missing_home", .bool coldMissingHome)
    , ("status", match status? with | some s => .str s | none => .null)
    , ("parked", .bool parked)
    , ("parking_reasons", .arr (parkingReasons.map fun r => .str (redactSecretsForLog r)))
    , ("defects", .arr defects)
    , ("entries", .arr (entries.map journalEntrySummaryJson))
    , ("step_logs", .arr stepLogs) ]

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
