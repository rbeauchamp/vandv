module

public import VandVCLI.Context
public import VandVCLI.Format

open VandVCore
open VandVShell

public section

namespace VandVCLI.Respond

def parseScopeString (raw : String) (pathExists : String → Bool) : Except String SpecificScope :=
  let t := trimStr raw
  if t.startsWith "file:" then
    let v := (t.dropPrefix "file:").toString
    match SpecificScope.parseRepoFile v (pathExists v) with
    | .ok sc => .ok sc
    | .error e => .error s!"invalid file scope '{raw}': {reprStr e}"
  else if t.startsWith "dir:" then
    let v := (t.dropPrefix "dir:").toString
    match SpecificScope.parsePackageDir v (pathExists v) with
    | .ok sc => .ok sc
    | .error e => .error s!"invalid dir scope '{raw}': {reprStr e}"
  else if t.startsWith "rule:" then
    match SpecificScope.parseKnownRule t with
    | .ok sc => .ok sc
    | .error e => .error s!"invalid rule scope '{raw}': {reprStr e}"
  else
    match SpecificScope.parseRepoFile t (pathExists t) with
    | .ok sc => .ok sc
    | .error e => .error s!"invalid scope '{raw}': {reprStr e}"

def parseDefectSourceString
    (repo : RepoId)
    (raw : String)
    (pathExists : String → Bool) : Except String DefectSource :=
  let t := trimStr raw
  let prefixWithSlash := repo.value ++ "/"
  let keyPart :=
    if t.startsWith prefixWithSlash then (t.dropPrefix prefixWithSlash).toString else t
  match keyPart.splitOn "@" with
  | [clsRaw] =>
    match DefectClass.parse clsRaw with
    | .error e => .error s!"invalid defect source '{raw}': {reprStr e}"
    | .ok cls =>
      match DefectSource.construct repo (some cls) none with
      | .ok s => .ok s
      | .error e => .error (reprStr e)
  | [clsRaw, scopeRaw] =>
    match parseScopeString scopeRaw pathExists with
    | .error e => .error e
    | .ok sc =>
      if asciiLower (trimStr clsRaw) == "unclassified" then
        match DefectSource.construct repo none (some sc) with
        | .ok s => .ok s
        | .error e => .error (reprStr e)
      else
        match DefectClass.parse clsRaw with
        | .error e => .error s!"invalid defect class in '{raw}': {reprStr e}"
        | .ok cls =>
          match DefectSource.construct repo (some cls) (some sc) with
          | .ok s => .ok s
          | .error e => .error (reprStr e)
  | _ => .error s!"malformed defect source '{raw}'"

def parseDefectSourceJson
    (repo : RepoId)
    (v : JsonValue)
    (pathExists : String → Bool) : Except String DefectSource :=
  match v with
  | .str s => parseDefectSourceString repo s pathExists
  | .obj _ => do
    let es ← match jsonObjectStrict "defect_source" v ["repo", "defect_class", "scope"] with
      | .ok xs => .ok xs
      | .error e => .error (reprStr e)
    let repoOpt ← match jsonOptString es "repo" "defect_source.repo" with
      | .ok r => .ok r
      | .error e => .error (reprStr e)
    match repoOpt with
    | some r =>
      if r != repo.value then
        throw s!"defect source repo '{r}' != '{repo.value}'"
    | none => pure ()
    let clsOptRaw ← match jsonOptString es "defect_class" "defect_source.defect_class" with
      | .ok c => .ok c
      | .error e => .error (reprStr e)
    let cls? ← match clsOptRaw with
      | none => .ok none
      | some s =>
        match DefectClass.parse s with
        | .ok c => .ok (some c)
        | .error e => .error (reprStr e)
    let sc? ← match jsonFindEntry es "scope" with
      | none | some .null => .ok none
      | some (.str s) =>
        match parseScopeString s pathExists with
        | .ok sc => .ok (some sc)
        | .error e => .error e
      | some sv@(.obj _) =>
        let ses ← match jsonObjectStrict "defect_source.scope" sv ["kind", "value"] with
          | .ok xs => .ok xs
          | .error e => .error (reprStr e)
        let k ← match jsonReqString ses "kind" "defect_source.scope.kind" with
          | .ok s => .ok s
          | .error e => .error (reprStr e)
        let val ← match jsonReqString ses "value" "defect_source.scope.value" with
          | .ok s => .ok s
          | .error e => .error (reprStr e)
        match decodeSpecificScope { kind := k, value := val, existsInRepo := pathExists val } with
        | .ok sc => .ok (some sc)
        | .error e => .error (reprStr e)
      | some _ => .error "scope must be a string or object"
    match DefectSource.construct repo cls? sc? with
    | .ok s => .ok s
    | .error e => .error (reprStr e)
  | _ => .error "defect source must be a string or JSON object"

def parseRequiredRationaleField (es : List (String × JsonValue)) (context : String) :
    Except String NonVacuousRationale := do
  let raw ← match jsonReqString es "rationale" s!"{context}.rationale" with
    | .ok s => .ok s
    | .error e => .error (reprStr e)
  match NonVacuousRationale.parse raw with
  | .ok r => .ok r
  | .error e => .error s!"invalid rationale: {reprStr e}"

def parseOptionalChurnAckField (es : List (String × JsonValue)) (context : String) :
    Except String (Option NonVacuousRationale) := do
  let raw? ← match jsonOptString es "churn_ack" s!"{context}.churn_ack" with
    | .ok v => .ok v
    | .error e => .error (reprStr e)
  match raw? with
  | none => .ok none
  | some s =>
    match NonVacuousRationale.parse s with
    | .ok r => .ok (some r)
    | .error e => .error s!"invalid churn_ack: {reprStr e}"

def parseOptionalFixerActorField (es : List (String × JsonValue)) (context : String)
    (defaultFixer : ActorId) : Except String ActorId := do
  let raw? ← match jsonOptString es "fixer_actor" s!"{context}.fixer_actor" with
    | .ok v => .ok v
    | .error e => .error (reprStr e)
  match raw? with
  | none => .ok defaultFixer
  | some s =>
    match ActorId.parse s with
    | .ok a => .ok a
    | .error e => .error (reprStr e)

def parseRequiredSourceField
    (repo : RepoId)
    (es : List (String × JsonValue))
    (kindName : String)
    (pathExists : String → Bool) : Except String DefectSource :=
  match jsonFindEntry es "source" with
  | some sv => parseDefectSourceJson repo sv pathExists
  | none => .error s!"owner resolution '{kindName}' requires explicit 'source' field"

def parseOwnerResolutionItem
    (repo : RepoId)
    (defaultFixer : ActorId)
    (pathExists : String → Bool)
    (v : JsonValue) : Except String Driver.OwnerCommandPayload := do
  let rawEs ← match v.asObject? with
    | some xs => .ok xs
    | none => .error "owner resolution entry must be a JSON object"
  let kindStr ← match jsonReqString rawEs "kind" "owner_resolution.kind" with
    | .ok s => .ok (asciiLower (trimStr s))
    | .error e => .error (reprStr e)
  let checkStrict (allowed : List String) : Except String (List (String × JsonValue)) :=
    match jsonObjectStrict s!"owner_resolution.{kindStr}" v allowed with
    | .ok xs => .ok xs
    | .error e => .error (reprStr e)
  match kindStr with
  | "clean-no-surface" =>
    let _ ← checkStrict ["kind"]
    return .approveCleanNoSurface
  | "scoped-shipped-exception" =>
    let es ← checkStrict ["kind", "defect_id", "rationale"]
    let didRaw ← match jsonReqString es "defect_id" "owner_resolution.defect_id" with
      | .ok s => .ok s | .error e => .error (reprStr e)
    let did ← match DefectId.parse didRaw with
      | .ok d => .ok d | .error e => .error (reprStr e)
    let rat ← parseRequiredRationaleField es "owner_resolution"
    return .approveScopedShippedException did rat
  | "owner-accepted-risk" =>
    let es ← checkStrict ["kind", "source", "rationale"]
    let src ← parseRequiredSourceField repo es kindStr pathExists
    let rat ← parseRequiredRationaleField es "owner_resolution"
    return .acceptSystemicRisk src rat
  | "reopen-accepted-risk" =>
    let es ← checkStrict ["kind", "source", "rationale"]
    let src ← parseRequiredSourceField repo es kindStr pathExists
    let rat ← parseRequiredRationaleField es "owner_resolution"
    return .reopenAcceptedRisk src rat
  | "eliminated-upstream" =>
    let es ← checkStrict ["kind", "source", "forms", "landed_commit", "churn_ack"]
    let src ← parseRequiredSourceField repo es kindStr pathExists
    let formStrs ← match jsonReqStringArray es "forms" "owner_resolution.forms" with
      | .ok fs => .ok fs | .error e => .error (reprStr e)
    let parsedForms ← match mapExcept EliminationForm.parse formStrs with
      | .ok fs => .ok fs | .error e => .error (reprStr e)
    let formsNel ← match NonEmptyList.ofList? parsedForms with
      | some nel => .ok nel
      | none => .error "eliminated-upstream requires non-empty 'forms'"
    let shaRaw ← match jsonReqString es "landed_commit" "owner_resolution.landed_commit" with
      | .ok s => .ok s | .error e => .error (reprStr e)
    let sha ← match CommitSha.parse shaRaw with
      | .ok s => .ok s | .error e => .error (reprStr e)
    let ack ← parseOptionalChurnAckField es "owner_resolution"
    return .certifyOwnerElimination src formsNel sha ack
  | "direct-repair" =>
    let es ← checkStrict ["kind", "step", "fixer_actor", "churn_ack"]
    let stepOpt ← match jsonOptString es "step" "owner_resolution.step" with
      | .ok s => .ok s | .error e => .error (reprStr e)
    let st ← match stepOpt with
      | none => .ok .review
      | some s => parseCheckStepName s
    let fx ← parseOptionalFixerActorField es "owner_resolution" defaultFixer
    let ack ← parseOptionalChurnAckField es "owner_resolution"
    return .directRepair st fx ack
  | "resume-after-external-fix" =>
    let es ← checkStrict ["kind", "fixer_actor", "churn_ack"]
    let fx ← parseOptionalFixerActorField es "owner_resolution" defaultFixer
    let ack ← parseOptionalChurnAckField es "owner_resolution"
    return .resumeAfterExternalFix fx ack
  | "retry-parked-step" =>
    let _ ← checkStrict ["kind"]
    return .retryParkedStep
  | "retry-cleanup" =>
    let _ ← checkStrict ["kind"]
    return .retryCleanup
  | "override-blocking-ci" =>
    let es ← checkStrict ["kind", "rationale"]
    let rat ← parseRequiredRationaleField es "owner_resolution"
    return .overrideBlockingCI rat
  | "approve-protected-path" =>
    let es ← checkStrict ["kind", "rationale"]
    let rat ← parseRequiredRationaleField es "owner_resolution"
    return .approveProtectedPathModification rat
  | "abort-run" =>
    let es ← checkStrict ["kind", "reason"]
    let rawReason ← match jsonReqString es "reason" "owner_resolution.reason" with
      | .ok s => .ok s | .error e => .error (reprStr e)
    let reason := trimStr rawReason
    if reason.isEmpty then .error "abort-run requires non-empty 'reason'"
    else return .abortRun reason
  | other => .error s!"unknown owner resolution kind '{other}'"

def unpackJsonItems (wrapperKey : String) (rawJson : String) : Except String (List JsonValue) := do
  let val ← match parseJson rawJson with
    | .ok v => .ok v
    | .error e => .error s!"invalid JSON: {e.format}"
  match val with
  | .arr items => .ok items
  | .obj es =>
    match jsonFindEntry es wrapperKey with
    | some (.arr items) =>
      match jsonObjectStrict wrapperKey val [wrapperKey] with
      | .ok _ => .ok items
      | .error e => .error (reprStr e)
    | some _ => .error s!"expected JSON array for '{wrapperKey}'"
    | none => .ok [val]
  | _ => .error "expected JSON object or array"

def collectJsonPayloads
    (inlineJsons : List String)
    (filePath? : Option String)
    (wrapperKey : String) : IO (Except String (List JsonValue)) := do
  let mut allItems : List JsonValue := []
  for raw in inlineJsons do
    match unpackJsonItems wrapperKey raw with
    | .error e => return .error e
    | .ok xs => allItems := allItems ++ xs
  match filePath? with
  | none => return .ok allItems
  | some path =>
    match ← Context.readRegularFileBoundedCli path with
    | .error e => return .error e
    | .ok content =>
      match unpackJsonItems wrapperKey content with
      | .error e => return .error e
      | .ok xs => return .ok (allItems ++ xs)

def parseDeferralBoundCli (v : JsonValue) : Except String DeferralBound := do
  let es ← match jsonObjectStrict "proposal.bound" v ["kind", "tracking_ref"] with
    | .ok xs => .ok xs
    | .error e => .error (reprStr e)
  let kind ← match jsonReqString es "kind" "proposal.bound.kind" with
    | .ok k => .ok (asciiLower (trimStr k))
    | .error e => .error (reprStr e)
  let trOpt ← match jsonOptString es "tracking_ref" "proposal.bound.tracking_ref" with
    | .ok r => .ok r
    | .error e => .error (reprStr e)
  match kind with
  | "guard-bloat" =>
    if trOpt.isSome then .error "guard-bloat does not accept tracking_ref" else .ok .guardBloat
  | "external-reality-limit" =>
    if trOpt.isSome then .error "external-reality-limit does not accept tracking_ref" else .ok .externalRealityLimit
  | "proportionality" =>
    if trOpt.isSome then .error "proportionality does not accept tracking_ref" else .ok .proportionality
  | "pending-cross-repo-landing" =>
    match trOpt with
    | some r =>
      match TrackingRef.parse r with
      | .ok tr => .ok (.pendingCrossRepoLanding tr)
      | .error e => .error (reprStr e)
    | none => .error "pending-cross-repo-landing requires tracking_ref"
  | other => .error s!"unknown deferral bound '{other}'"

structure ParsedOwnerClosureProposal where
  defectId : DefectId
  instanceAction : InstanceProposal
  systemicAction : SystemicProposal
  fixerActor : Option ActorId
  churnAck : Option NonVacuousRationale
  deriving @[expose] DecidableEq

def ParsedOwnerClosureProposal.withOwnerProof
    (p : ParsedOwnerClosureProposal)
    (ownerProof : OwnerAuthorityProof) : ClosureProposal :=
  { defectId := p.defectId
    instanceAction := p.instanceAction
    systemicAction := p.systemicAction
    certifier := .owner ownerProof
    fixerActor := p.fixerActor
    churnAck := p.churnAck }

def parseOwnerClosureProposalSchema
    (defaultFixer : ActorId)
    (v : JsonValue) : Except String ParsedOwnerClosureProposal := do
  let es ← match jsonObjectStrict "proposal" v
      [ "defect_id", "instance_action", "instance_rationale",
        "systemic_action", "forms", "landed_commit", "bounds",
        "systemic_rationale", "fixer_actor", "churn_ack" ] with
    | .ok xs => .ok xs
    | .error e => .error (reprStr e)
  let didStr ← match jsonReqString es "defect_id" "proposal.defect_id" with
    | .ok s => .ok s | .error e => .error (reprStr e)
  let did ← match DefectId.parse didStr with
    | .ok d => .ok d | .error e => .error (reprStr e)
  let instRaw ← match jsonReqString es "instance_action" "proposal.instance_action" with
    | .ok s => .ok (asciiLower (trimStr s)) | .error e => .error (reprStr e)
  let instRatOpt ← match jsonOptString es "instance_rationale" "proposal.instance_rationale" with
    | .ok r => .ok r | .error e => .error (reprStr e)
  let instanceAction : InstanceProposal ←
    match instRaw with
    | "fixed-before-landing" =>
      if instRatOpt.isSome then .error "fixed-before-landing proposal does not accept instance_rationale"
      else .ok .fixedBeforeLanding
    | "scoped-shipped-exception" =>
      match instRatOpt with
      | some r =>
        match NonVacuousRationale.parse r with
        | .ok rat => .ok (.requestScopedShippedException rat)
        | .error e => .error (reprStr e)
      | none => .error "scoped-shipped-exception proposal requires instance_rationale"
    | other => .error s!"unknown instance_action '{other}'"
  let sysRaw ← match jsonReqString es "systemic_action" "proposal.systemic_action" with
    | .ok s => .ok (asciiLower (trimStr s)) | .error e => .error (reprStr e)
  let sysRatOpt ← match jsonOptString es "systemic_rationale" "proposal.systemic_rationale" with
    | .ok r => .ok r | .error e => .error (reprStr e)
  let landedCommitOpt ← match jsonOptString es "landed_commit" "proposal.landed_commit" with
    | .ok c => .ok c | .error e => .error (reprStr e)
  let formStrs ← match jsonOptStringArray es "forms" "proposal.forms" with
    | .ok fs => .ok fs | .error e => .error (reprStr e)
  let boundsRaw? ← match jsonFindEntry es "bounds" with
    | none | some .null => .ok none
    | some (.arr bs) => .ok (some bs)
    | some _ => .error "proposal.bounds must be a JSON array or null"
  let systemicAction : SystemicProposal ←
    match sysRaw with
    | "keep-standing" =>
      if sysRatOpt.isSome || landedCommitOpt.isSome || !formStrs.isEmpty ||
         (boundsRaw?.map (fun bs => !bs.isEmpty) |>.getD false) then
        .error "keep-standing proposal does not accept forms, landed_commit, bounds, or systemic_rationale"
      else .ok .keepStanding
    | "eliminated-upstream" =>
      if sysRatOpt.isSome || (boundsRaw?.map (fun bs => !bs.isEmpty) |>.getD false) then
        .error "eliminated-upstream proposal does not accept bounds or systemic_rationale"
      let parsed ← match mapExcept EliminationForm.parse formStrs with
        | .ok fs => .ok fs | .error e => .error (reprStr e)
      let nel ← match NonEmptyList.ofList? parsed with
        | some n => .ok n | none => .error "eliminated-upstream proposal requires forms"
      let shaRaw ← match landedCommitOpt with
        | some s => .ok s | none => .error "eliminated-upstream proposal requires landed_commit"
      let sha ← match CommitSha.parse shaRaw with
        | .ok s => .ok s | .error e => .error (reprStr e)
      .ok (.proposeEliminatedUpstream nel sha)
    | "deferred-within-bounds" =>
      if sysRatOpt.isSome || landedCommitOpt.isSome || !formStrs.isEmpty then
        .error "deferred-within-bounds proposal does not accept forms, landed_commit, or systemic_rationale"
      match boundsRaw? with
      | some bs =>
        let parsed ← mapExcept parseDeferralBoundCli bs
        match NonEmptyList.ofList? parsed with
        | some nel => .ok (.proposeDeferredWithinBounds nel)
        | none => .error "deferred-within-bounds proposal requires non-empty bounds"
      | none => .error "deferred-within-bounds proposal requires bounds array"
    | "owner-accepted-risk" =>
      if landedCommitOpt.isSome || !formStrs.isEmpty ||
         (boundsRaw?.map (fun bs => !bs.isEmpty) |>.getD false) then
        .error "owner-accepted-risk proposal does not accept forms, landed_commit, or bounds"
      match sysRatOpt with
      | some r =>
        match NonVacuousRationale.parse r with
        | .ok rat => .ok (.requestOwnerAcceptedRisk rat)
        | .error e => .error (reprStr e)
      | none => .error "owner-accepted-risk proposal requires systemic_rationale"
    | other => .error s!"unknown systemic_action '{other}'"
  let fixerRaw? ← match jsonOptString es "fixer_actor" "proposal.fixer_actor" with
    | .ok v => .ok v | .error e => .error (reprStr e)
  let fixerActor? : Option ActorId ←
    match fixerRaw? with
    | some s =>
      match ActorId.parse s with | .ok a => .ok (some a) | .error e => .error (reprStr e)
    | none =>
      match instanceAction with
      | .fixedBeforeLanding => .ok (some defaultFixer)
      | .requestScopedShippedException _ => .ok none
  let churnAck? ← parseOptionalChurnAckField es "proposal"
  return
    { defectId := did
      instanceAction := instanceAction
      systemicAction := systemicAction
      fixerActor := fixerActor?
      churnAck := churnAck? }

def parseOwnerClosureProposal
    (ownerProof : OwnerAuthorityProof)
    (defaultFixer : ActorId)
    (v : JsonValue) : Except String ClosureProposal :=
  (parseOwnerClosureProposalSchema defaultFixer v).map (·.withOwnerProof ownerProof)

def driveCommandsToQuiescence
    (cfg : Driver.DriverConfig)
    (rt : Driver.DriverRuntime)
    (store : Store.StoreHandle)
    (runLease : Locks.RunLease)
    (ownership : RepoOwnership)
    (runId : RunId)
    (state : KernelState)
    (cmds : List EffectCommand) : Nat → IO (Except Driver.DriverError Driver.DriverResult)
  | 0 => pure (.error (.stepLimitExceeded cfg.maxDriverSteps))
  | fuel + 1 => do
    if cmds.isEmpty then
      let cmdsExec ← rt.commandsExecutedRef.get
      let wtDir? := (findBranchRunByRunId? state runId).bind fun br =>
        (activeWorktreeId? br).map (Driver.worktreeDirForId rt.paths)
      return .ok
        { runId := runId
          finalSeqNo := state.seqNo
          status := projectRunStatus state runId
          receipt := projectAuditReceipt state runId
          worktreeDir := wtDir?
          commandsExecuted := cmdsExec }
    match ← Driver.executeCommandBatchLoop cfg rt state runId [] false cmds with
    | .error e => return .error e
    | .ok nextEv =>
      match ← Driver.applyEventAtomic cfg store runLease ownership nextEv with
      | .error e => return .error e
      | .ok (s', nextCmds) =>
        driveCommandsToQuiescence cfg rt store runLease ownership runId s' nextCmds fuel

def resolveRunAndBranchTarget
    (vandvHome : String)
    (ctx : Context.RepoContext)
    (runIdOpt? : Option String)
    (branchOpt? : Option String)
    (defaultBranch : String) : IO (Except String (RunId × BranchRef × Locks.StatusProbeResult)) := do
  match runIdOpt? with
  | some rawRid =>
    let rid ← match RunId.parse rawRid with
      | .ok r => pure r
      | .error e => return .error s!"invalid --run '{rawRid}': {reprStr e}"
    let probe ← match ← Locks.probeRunLiveness vandvHome ctx.repoId rid with
      | .ok p => pure p
      | .error e => return .error s!"failed probing run '{rid.value}': {reprStr e}"
    let bName ←
      match branchOpt?, probe.status.bind (·.branch) with
      | some b, some br =>
        let stripped := BranchRef.stripHeadsPrefix (trimStr b)
        if stripped != br.branch then
          return .error s!"run '{rid.value}' belongs to branch '{br.branch}', not '{stripped}'"
        else
          pure br.branch
      | some b, none => pure b
      | none, some br => pure br.branch
      | none, none =>
        match ctx.currentBranch with
        | some cb => pure cb
        | none => return .error s!"could not determine branch for run '{rid.value}' (pass --branch <name>)"
    let branchRef ← match BranchRef.parse bName defaultBranch with
      | .ok b => pure b
      | .error e => return .error s!"invalid branch '{bName}': {reprStr e}"
    return .ok (rid, branchRef, probe)
  | none =>
    let bName ←
      match branchOpt? with
      | some b => pure b
      | none =>
        match ctx.currentBranch with
        | some cb => pure cb
        | none => return .error "detached HEAD; pass --run <id> or --branch <name>"
    let branchRef ← match BranchRef.parse bName defaultBranch with
      | .ok b => pure b
      | .error e => return .error s!"invalid branch '{bName}': {reprStr e}"
    let probe ← match ← Locks.probeBranchStatusWithLiveness vandvHome ctx.repoId branchRef.branch with
      | .ok p => pure p
      | .error e => return .error s!"failed probing branch '{branchRef.branch}': {reprStr e}"
    match probe.status.bind (·.runId) with
    | some rid => return .ok (rid, branchRef, probe)
    | none => return .error s!"no active or recorded run found on branch '{branchRef.branch}'"

def parkingReasonDefectSource? (reason : ParkingReason) : Option DefectSource :=
  open ParkingReason in
  match reason with
  | ownerAcceptedRiskApproval s => some s
  | deferredExpired s => some s
  | eliminationFalsified s => some s
  | reopenedByOwner s => some s
  | chronicChurn s => some s
  | recurrenceOwnerResolution s => some s
  | _ => none

def inferPayloadFromAction
    (opts : RespondOptions)
    (probe : Locks.StatusProbeResult)
    (defaultFixer : ActorId) : Except String Driver.OwnerCommandPayload := do
  let reasons := (probe.status.map (·.parkingReasons)).getD []
  let activeStep := probe.status.bind (·.activeStep)
  let parseOptAck := fun () =>
    match opts.reason with
    | none => .ok none
    | some raw =>
      if (trimStr raw).isEmpty then .ok none
      else match NonVacuousRationale.parse raw with
        | .ok r => .ok (some r)
        | .error e => .error s!"invalid --reason rationale: {reprStr e}"
  let parseReqRat := fun () =>
    match opts.reason with
    | none => .error "--action approve requires non-vacuous --reason <text>"
    | some raw =>
      match NonVacuousRationale.parse raw with
      | .ok r => .ok r
      | .error e => .error s!"invalid rationale: {reprStr e}"
  match opts.action with
  | none => .error "missing --action"
  | some .abortAction =>
    let why := trimStr (opts.reason.getD "")
    if why.isEmpty then .error "--action abort requires non-empty --reason <text>"
    else .ok (.abortRun why)
  | some .retryAction =>
    .ok .retryParkedStep
  | some .fixAction =>
    let fx ← match opts.fixer with
      | some raw => match ActorId.parse raw with | .ok a => .ok a | .error e => .error (reprStr e)
      | none => .ok defaultFixer
    let ack ← parseOptAck ()
    let hasExtFix := opts.externalFix || reasons.any fun
      | .externalFixRequired _ _ => true
      | _ => false
    if hasExtFix then
      .ok (.resumeAfterExternalFix fx ack)
    else
      let st := activeStep.getD .review
      .ok (.directRepair st fx ack)
  | some .approveAction =>
    if reasons.any (fun | .cleanVerifyNoSurface _ => true | _ => false) then
      .ok .approveCleanNoSurface
    else if reasons.any (fun | .protectedPathModified _ => true | _ => false) then
      .ok (.approveProtectedPathModification (← parseReqRat ()))
    else if reasons.any (fun | .forgeCIBlocking _ => true | _ => false) then
      .ok (.overrideBlockingCI (← parseReqRat ()))
    else
      match reasons.findSome? (fun | .scopedShippedExceptionApproval did => some did | _ => none) with
      | some did => .ok (.approveScopedShippedException did (← parseReqRat ()))
      | none =>
        match reasons.findSome? parkingReasonDefectSource? with
        | some src => .ok (.acceptSystemicRisk src (← parseReqRat ()))
        | none => .error "cannot infer approve target from parking reasons; supply --owner-resolution <json>"

def submitOwnerProposalsAndDrive
    (cfg : Driver.DriverConfig)
    (ownership : RepoOwnership)
    (branchRef : BranchRef)
    (runId : RunId)
    (actor : ActorId)
    (principal : Principal)
    (parsedProposals : NonEmptyList ParsedOwnerClosureProposal) : IO (Except String Driver.DriverResult) := do
  let paths ← match Driver.resolveDriverPaths cfg.vandvHome ownership.repo with
    | .ok p => pure p
    | .error e => return .error e.describe
  let rt ← Driver.mkDriverRuntime paths
  let resRef ← IO.mkRef (Except.error "uninitialized" : Except String Driver.DriverResult)
  match ← Locks.withBranchAndRunLease cfg.vandvHome ownership.repo branchRef.branch runId .blockingRespond (fun runLease => do
    let store ← match ← Store.openReadWrite cfg.vandvHome cfg.dbRelName cfg.storeConfig with
      | .ok s => pure s
      | .error e =>
        resRef.set (.error s!"store open failed: {reprStr e}")
        return .ok ()
    try
      let state ← match ← Store.rehydrateRepoState store ownership with
        | .ok s => pure s
        | .error e =>
          resRef.set (.error s!"rehydrate failed: {reprStr e}")
          return .ok ()
      let br ← match findBranchRunByRunId? state runId with
        | some b => pure b
        | none =>
          resRef.set (.error s!"run '{runId.value}' not found")
          return .ok ()
      if br.branch.branch != branchRef.branch then
        resRef.set (.error s!"run '{runId.value}' belongs to branch '{br.branch.branch}', not '{branchRef.branch}'")
        return .ok ()
      let authors := allActiveAuthorsForRun state.ledger br
      let ownerProof ← match ← Auth.authenticateOwner cfg.authConfig ownership actor principal authors with
        | .ok p => pure p
        | .error e =>
          resRef.set (.error s!"owner authentication failed: {reprStr e}")
          return .ok ()
      let propsNel := parsedProposals.map (·.withOwnerProof ownerProof)
      match ← Driver.applyEventAtomic cfg store runLease ownership (.submitClosureProposals runId propsNel) with
      | .error e =>
        resRef.set (.error e.describe)
        return .ok ()
      | .ok (s', cmds) =>
        match ← driveCommandsToQuiescence cfg rt store runLease ownership runId s' cmds cfg.maxDriverSteps with
        | .ok drvRes => resRef.set (.ok drvRes)
        | .error e => resRef.set (.error e.describe)
        return .ok ()
    finally
      let _ ← store.close) with
  | .error e => return .error s!"lock error: {reprStr e}"
  | .ok () => resRef.get

def exitCodeForDriverResult (res : Driver.DriverResult) (expectAbort : Bool := false) : UInt32 :=
  if expectAbort then
    exitOk
  else if res.receipt.passed then
    exitOk
  else if res.status.parked then
    exitParked
  else
    exitFailed

def loadRunAuthorsReadOnly
    (vandvHome dbRelName : String)
    (ownership : RepoOwnership)
    (runId : RunId) : IO (Except String (List ActorId)) := do
  match ← Store.withReadOnlyStore vandvHome dbRelName (fun ro => Store.rehydrateRepoStateReadOnly ro ownership) with
  | .error e => return .error s!"failed rehydrating run state for owner authorization: {reprStr e}"
  | .ok state =>
    match findBranchRunByRunId? state runId with
    | none => return .error s!"run '{runId.value}' not found in repository state"
    | some br => return .ok (allActiveAuthorsForRun state.ledger br)

def loadTreeIndexForRespond
    (vandvHome dbRelName : String)
    (ctx : Context.RepoContext)
    (ownership : RepoOwnership)
    (branchRef : BranchRef)
    (runId : RunId)
    (defaultBranch : String) : IO (Except String Driver.RepoTreeIndex) := do
  let paths ← match Driver.resolveDriverPaths vandvHome ctx.repoId with
    | .ok p => pure p
    | .error e => return .error e.describe
  let wtDirRes : Except String (Option String) ←
    match ← Store.withReadOnlyStore vandvHome dbRelName (fun ro => Store.rehydrateRepoStateReadOnly ro ownership) with
    | .error .notFound => pure (.ok none)
    | .error e => pure (.error s!"failed rehydrating run state for scope validation: {reprStr e}")
    | .ok state =>
      match (findBranchRunByRunId? state runId).bind activeWorktreeId? with
      | none => pure (.ok none)
      | some wtId =>
        match ← Posix.lstatPath paths.worktreeParentDir with
        | .error .notFound => pure (.ok none)
        | .error e => pure (.error s!"failed inspecting worktree parent dir '{paths.worktreeParentDir}': {reprStr e}")
        | .ok wst =>
          if wst.kind == .symlink then
            pure (.error s!"refusing symlink at worktree parent dir '{paths.worktreeParentDir}'")
          else if wst.kind != .dir then
            pure (.error s!"worktree parent dir '{paths.worktreeParentDir}' is not a directory")
          else
            let cand := Driver.worktreeDirForId paths wtId
            match ← Posix.resolveConfined paths.worktreeParentDir cand with
            | .error .notFound => pure (.ok none)
            | .error e => pure (.error s!"active worktree confinement check failed for '{cand}': {reprStr e}")
            | .ok confined =>
              match ← Posix.lstatPath confined with
              | .error .notFound => pure (.ok none)
              | .error e => pure (.error s!"failed inspecting active worktree '{confined}': {reprStr e}")
              | .ok st =>
                if st.kind == .symlink then
                  pure (.error s!"refusing symlink at active worktree '{confined}'")
                else if st.kind != .dir then
                  pure (.error s!"active worktree '{confined}' is not a directory")
                else
                  pure (.ok (some confined))
  let wtDir? ← match wtDirRes with
    | .error msg => return .error msg
    | .ok v => pure v
  match wtDir? with
  | some wtDir =>
    match ← Git.revParseCommit {} wtDir "HEAD" with
    | .ok sha =>
      match ← Driver.loadRepoTreeIndex {} wtDir sha with
      | .ok idx => return .ok idx
      | .error e => return .error s!"failed loading worktree file index: {e.describe}"
    | .error e => return .error s!"failed resolving worktree HEAD for scope validation: {reprStr e}"
  | none =>
    let refCand ←
      match ← Git.revParseCommit {} ctx.layout.repoDir ("refs/heads/" ++ branchRef.branch) with
      | .ok sha => pure (Except.ok sha)
      | .error _ =>
        match ← Git.revParseCommit {} ctx.layout.repoDir ("refs/heads/" ++ defaultBranch) with
        | .ok sha => pure (Except.ok sha)
        | .error e => pure (Except.error s!"cannot resolve branch '{branchRef.branch}' or '{defaultBranch}' for scope validation: {reprStr e}")
    match refCand with
    | .error msg => return .error msg
    | .ok sha =>
      match ← Driver.loadRepoTreeIndex {} ctx.layout.repoDir sha with
      | .ok idx => return .ok idx
      | .error e => return .error s!"failed loading repository file index: {e.describe}"

def isAbortPayload : Driver.OwnerCommandPayload → Bool
  | .abortRun _ => true
  | _ => false

def classifyActorOwnershipError (optsActor : Option String) (optsOwners : List String) : UInt32 :=
  let effectiveActor? := optsActor.orElse (fun _ => optsOwners.head?)
  let actorBad := match effectiveActor? with
    | some raw => !(ActorId.parse raw).isOk
    | none => false
  let ownersBad := !optsOwners.isEmpty && !(decodeActorList "owners" optsOwners).isOk
  if actorBad || ownersBad then exitUsage else exitFailed

def runRespond (opts : RespondOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoRoot ← match ← Context.findRepoRoot opts.repoPath with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok none => return ← Format.emitError opts.json nofileLimit? exitFailed "not inside a git repository (pass --repo <path>)"
    | .ok (some r) => pure r
  let ctx ← match ← Context.resolveRepoContextFast repoRoot opts.remote with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let defaultBranch ← match ← Context.detectDefaultBranch ctx opts.defaultBranch with
    | .ok b => pure b
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let gcfg ← match ← Context.loadGlobalConfigReadOnly vandvHome with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let drvCfg ← match ← Context.buildDriverConfig vandvHome ctx gcfg with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let (actor, ownership) ← match ← Context.resolveActorAndOwnership vandvHome ctx.repoId opts.actor opts.owners opts.humanOnly with
    | .ok pair => pure pair
    | .error msg =>
      return ← Format.emitError opts.json nofileLimit? (classifyActorOwnershipError opts.actor opts.owners) msg
  let principal := opts.principal.getD .humanOwner
  let (runId, branchRef, probe) ← match ← resolveRunAndBranchTarget vandvHome ctx opts.runId opts.branch defaultBranch with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let proposalVals ← match ← collectJsonPayloads opts.twoPartProposals opts.twoPartProposalsFile "proposals" with
    | .ok xs => pure xs
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitUsage msg
  let parsedProposals ← match mapExcept (parseOwnerClosureProposalSchema drvCfg.fixerActor) proposalVals with
    | .ok ps => pure ps
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitUsage msg
  let resolutionVals ← match ← collectJsonPayloads opts.ownerResolutions opts.ownerResolutionsFile "resolutions" with
    | .ok xs => pure xs
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitUsage msg
  let resolutionPayloads ←
    if resolutionVals.isEmpty then
      pure []
    else
      let treeIdx ← match ← loadTreeIndexForRespond vandvHome drvCfg.dbRelName ctx ownership branchRef runId defaultBranch with
        | .ok idx => pure idx
        | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
      match mapExcept (parseOwnerResolutionItem ctx.repoId drvCfg.fixerActor treeIdx.pathExists) resolutionVals with
      | .ok ps => pure ps
      | .error msg => return ← Format.emitError opts.json nofileLimit? exitUsage msg
  let mut lastResult? : Option Driver.DriverResult := none
  let mut isAbort := false
  match NonEmptyList.ofList? parsedProposals with
  | some propsNel =>
    match ← submitOwnerProposalsAndDrive drvCfg ownership branchRef runId actor principal propsNel with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok r => lastResult? := some r
  | none => pure ()
  for payload in resolutionPayloads do
    isAbort := isAbortPayload payload
    match ← Driver.respondOwner drvCfg ownership branchRef runId { actor, principal, payload } with
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed e.describe
    | .ok r => lastResult? := some r
  if opts.action.isSome && proposalVals.isEmpty && resolutionVals.isEmpty then
    if opts.action == some .retryAction && probe.observed == .dead then
      let authors ← match ← loadRunAuthorsReadOnly vandvHome drvCfg.dbRelName ownership runId with
        | .ok as => pure as
        | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
      match ← Auth.authenticateOwner drvCfg.authConfig ownership actor principal authors with
      | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"owner authentication failed: {reprStr e}"
      | .ok _ =>
        match ← Driver.recoverAndDrive drvCfg ownership branchRef runId with
        | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed e.describe
        | .ok r => lastResult? := some r
    else
      let payload ← match inferPayloadFromAction opts probe drvCfg.fixerActor with
        | .ok p => pure p
        | .error msg => return ← Format.emitError opts.json nofileLimit? exitUsage msg
      isAbort := isAbortPayload payload
      match ← Driver.respondOwner drvCfg ownership branchRef runId { actor, principal, payload } with
      | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed e.describe
      | .ok r => lastResult? := some r
  match lastResult? with
  | none => return ← Format.emitError opts.json nofileLimit? exitUsage "no respond action, proposal, or resolution executed"
  | some res =>
    let nowMs ← Context.currentWallClockMs
    Format.emitView opts.json (Format.driverResultToJson res nowMs)
    return exitCodeForDriverResult res isAbort

def runAbort (opts : AbortOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoRoot ← match ← Context.findRepoRoot opts.repoPath with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok none => return ← Format.emitError opts.json nofileLimit? exitFailed "not inside a git repository (pass --repo <path>)"
    | .ok (some r) => pure r
  let ctx ← match ← Context.resolveRepoContextFast repoRoot opts.remote with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let defaultBranch ← match ← Context.detectDefaultBranch ctx opts.defaultBranch with
    | .ok b => pure b
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let gcfg ← match ← Context.loadGlobalConfigReadOnly vandvHome with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let drvCfg ← match ← Context.buildDriverConfig vandvHome ctx gcfg with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let (actor, ownership) ← match ← Context.resolveActorAndOwnership vandvHome ctx.repoId opts.actor opts.owners opts.humanOnly with
    | .ok pair => pure pair
    | .error msg =>
      return ← Format.emitError opts.json nofileLimit? (classifyActorOwnershipError opts.actor opts.owners) msg
  let principal := opts.principal.getD .humanOwner
  let (runId, branchRef, _) ← match ← resolveRunAndBranchTarget vandvHome ctx opts.runId opts.branch defaultBranch with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  match ← Driver.abortOwner drvCfg ownership branchRef runId actor principal (trimStr opts.reason) with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed e.describe
  | .ok res =>
    let nowMs ← Context.currentWallClockMs
    Format.emitView opts.json (.obj
      [ ("ok", .bool true)
      , ("run_id", .str res.runId.value)
      , ("branch", .str branchRef.branch)
      , ("reason", .str (trimStr opts.reason))
      , ("status", res.status.toJson nowMs)
      , ("receipt", Format.auditReceiptToJson res.receipt) ])
    return exitOk

def runEjectChange (opts : EjectChangeOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoRoot ← match ← Context.findRepoRoot opts.repoPath with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok none => return ← Format.emitError opts.json nofileLimit? exitFailed "not inside a git repository (pass --repo <path>)"
    | .ok (some r) => pure r
  let ctx ← match ← Context.resolveRepoContextFast repoRoot opts.remote with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let defaultBranch ← match ← Context.detectDefaultBranch ctx opts.defaultBranch with
    | .ok b => pure b
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let gcfg ← match ← Context.loadGlobalConfigReadOnly vandvHome with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let drvCfg ← match ← Context.buildDriverConfig vandvHome ctx gcfg with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let (actor, ownership) ← match ← Context.resolveActorAndOwnership vandvHome ctx.repoId opts.actor opts.owners opts.humanOnly with
    | .ok pair => pure pair
    | .error msg =>
      return ← Format.emitError opts.json nofileLimit? (classifyActorOwnershipError opts.actor opts.owners) msg
  let principal := opts.principal.getD .humanOwner
  let changeId ← match ChangeId.parse opts.changeId with
    | .ok c => pure c
    | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"invalid --change: {reprStr e}"
  let nowMs ← Context.currentWallClockMs
  let destCsRaw := s!"cs-ejected-{changeId.value}-{nowMs}"
  let destCs ← match ChangeSetId.parse destCsRaw with
    | .ok c => pure c
    | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"failed deriving destination changeset id: {reprStr e}"
  let (runId, branchRef, _) ← match ← resolveRunAndBranchTarget vandvHome ctx opts.runId opts.branch defaultBranch with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let paths ← match Driver.resolveDriverPaths vandvHome ctx.repoId with
    | .ok p => pure p
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed e.describe
  let rt ← Driver.mkDriverRuntime paths
  let resRef ← IO.mkRef (Except.error "uninitialized" : Except String Driver.DriverResult)
  match ← Locks.withBranchAndRunLease vandvHome ctx.repoId branchRef.branch runId .blockingRespond (fun runLease => do
    let store ← match ← Store.openReadWrite vandvHome drvCfg.dbRelName drvCfg.storeConfig with
      | .ok s => pure s
      | .error e =>
        resRef.set (.error s!"store open failed: {reprStr e}")
        return .ok ()
    try
      let state ← match ← Store.rehydrateRepoState store ownership with
        | .ok s => pure s
        | .error e =>
          resRef.set (.error s!"rehydrate failed: {reprStr e}")
          return .ok ()
      let br ← match findBranchRunByRunId? state runId with
        | some b => pure b
        | none =>
          resRef.set (.error s!"run '{runId.value}' not found")
          return .ok ()
      if br.branch.branch != branchRef.branch then
        resRef.set (.error s!"run '{runId.value}' belongs to branch '{br.branch.branch}', not '{branchRef.branch}'")
        return .ok ()
      let authors := allActiveAuthorsForRun state.ledger br
      match ← Auth.authenticateOwner drvCfg.authConfig ownership actor principal authors with
      | .error e =>
        resRef.set (.error s!"owner authentication failed: {reprStr e}")
        return .ok ()
      | .ok _ =>
        match ← Driver.applyEventAtomic drvCfg store runLease ownership (.ejectChange runId changeId destCs) with
        | .error e =>
          resRef.set (.error e.describe)
          return .ok ()
        | .ok (s', cmds) =>
          match ← driveCommandsToQuiescence drvCfg rt store runLease ownership runId s' cmds drvCfg.maxDriverSteps with
          | .ok drvRes => resRef.set (.ok drvRes)
          | .error e => resRef.set (.error e.describe)
          return .ok ()
    finally
      let _ ← store.close) with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"lock error: {reprStr e}"
  | .ok () =>
    match ← resRef.get with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok drvRes =>
      let afterMs ← Context.currentWallClockMs
      Format.emitView opts.json (.obj
        [ ("ok", .bool true)
        , ("repo", .str ctx.repoId.value)
        , ("run_id", .str runId.value)
        , ("branch", .str branchRef.branch)
        , ("ejected_change_id", .str changeId.value)
        , ("destination_changeset_id", .str destCs.value)
        , ("reason", .str (trimStr opts.reason))
        , ("status", drvRes.status.toJson afterMs)
        , ("receipt", Format.auditReceiptToJson drvRes.receipt) ])
      return exitOk

end VandVCLI.Respond
