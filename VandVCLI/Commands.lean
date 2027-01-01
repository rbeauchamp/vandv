module

public import VandVCLI.Doctor
public import VandVCLI.Hook
public import VandVCLI.Migrate
public import VandVCLI.Respond

open VandVCore
open VandVShell

public section

namespace VandVCLI.Commands

def splitChangeSpec (spec : String) : Option (String × Option String) :=
  let t := trimStr spec
  if t.isEmpty then none
  else
    match t.splitOn "=" with
    | idPart :: valFirst :: valRest =>
      some (trimStr idPart, some (trimStr (String.intercalate "=" (valFirst :: valRest))))
    | _ => some (t, none)

def buildRawChangeEntries
    (branchName : String)
    (headSha : CommitSha)
    (fallbackIntent? : Option String)
    (changeSpecs : List String)
    (authors : List String) : Except String (List RawChangeEntry) := do
  if changeSpecs.isEmpty then
    let intentText ← match fallbackIntent? with
      | some s => .ok s
      | none => .error "run requires --intent <text> or --intent-file <path>"
    let slug := Context.sanitizeIdSegment branchName "change" 24
    let h8 := String.ofList (headSha.value.toList.take 8)
    return [{ changeId := s!"chg-{slug}-{h8}", intent := intentText, authorsAndFixers := authors }]
  else
    let mut out : List RawChangeEntry := []
    for spec in changeSpecs do
      let (cid, inlineIntent?) ← match splitChangeSpec spec with
        | some pair => .ok pair
        | none => .error "--change spec must not be empty"
      let intentText ← match inlineIntent?.orElse (fun _ => fallbackIntent?) with
        | some s => .ok s
        | none => .error s!"--change '{cid}' requires inline intent (<id>=<intent>) or --intent/--intent-file"
      out := out ++ [{ changeId := cid, intent := intentText, authorsAndFixers := authors }]
    return out

def resolveIntentInput (opts : RunOptions) : IO (Except String (Option String)) := do
  match opts.intent, opts.intentFile with
  | some _, some _ => return .error "--intent and --intent-file are mutually exclusive"
  | some raw, none => return .ok (some raw)
  | none, some path =>
    match ← Context.readRegularFileBoundedCli path 65536 with
    | .ok content => return .ok (some content)
    | .error e => return .error e
  | none, none => return .ok none

def classifyRunDriverError : Driver.DriverError → UInt32
  | .lockError (.contentionRejected _ _) => exitContention
  | .domainRejection (.branchHasNonTerminalRun _ _) => exitContention
  | .decodeError _ => exitUsage
  | _ => exitFailed

def runGateCmd (opts : RunOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let validatedTitle? ←
    match opts.title with
    | none => pure none
    | some rawTitle =>
      match GitHub.checkPRTitleOutboundHygiene rawTitle none with
      | .ok cleanTitle => pure (some cleanTitle)
      | .error err => return ← Format.emitError opts.json nofileLimit? exitUsage err.describe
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
  let branchName ← match opts.branch.orElse (fun _ => ctx.currentBranch) with
    | some b => pure b
    | none => return ← Format.emitError opts.json nofileLimit? exitUsage "detached HEAD; pass --branch <name>"
  let headSha ← match ← Git.revParseCommit {} ctx.layout.repoDir ("refs/heads/" ++ branchName) with
    | .ok s => pure s
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"local branch ref 'refs/heads/{branchName}' does not exist: {reprStr e}"
  let fallbackIntent? ← match ← resolveIntentInput opts with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitUsage msg
  let defOwner ← Context.resolveDefaultOwnerActor
  let ownership ← match ← Context.resolveOwnership vandvHome ctx.repoId opts.owners opts.humanOnly with
    | .ok o => pure o
    | .error msg =>
      let code := if opts.owners.isEmpty then exitFailed else exitUsage
      return ← Format.emitError opts.json nofileLimit? code msg
  let owners := ownership.owners.toList.map (·.value)
  let authors := if opts.authors.isEmpty then [defOwner.value] else opts.authors
  let rawChanges ← match buildRawChangeEntries branchName headSha fallbackIntent? opts.changes authors with
    | .ok cs => pure cs
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitUsage msg
  let runIdRaw ← Context.generateRunId branchName
  let csIdRaw ← Context.generateChangeSetId branchName headSha
  let nestedReason? ← Context.checkNestedGateContext
  let rawReq : RawGateEntryRequest :=
    { repoId := ctx.repoId.value
      changeSetId := csIdRaw
      runId := runIdRaw
      branch := branchName
      defaultBranch := defaultBranch
      submittedHeadSha := headSha.value
      repoOwners := owners
      humanOnlyGovernance := ownership.humanOnlyGovernance
      changes := rawChanges
      nestedGateContext := nestedReason?.isSome
      closingRefs := opts.closes }
  let gcfg ← match ← Context.loadGlobalConfigReadOnly vandvHome with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let drvCfg ← match ← Context.buildDriverConfig vandvHome ctx gcfg validatedTitle? with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let decodedReq ← match decodeGateEntryRequest rawReq with
    | .ok r => pure r
    | .error e =>
      return ← Format.emitError opts.json nofileLimit? exitUsage (Driver.DriverError.decodeError e).describe
  let skipPreflightForContention ←
    match ← Locks.isBranchLockHeldReadOnly vandvHome ctx.repoId decodedReq.branch.branch with
    | .ok true => pure true
    | .error _ => pure true
    | .ok false =>
      match ← Locks.probeBranchStatusWithLiveness vandvHome ctx.repoId decodedReq.branch.branch with
      | .ok probe =>
        pure (probe.lockState == .heldByWriter ||
          match probe.observed with
          | .working | .parked | .dead => true
          | .idle | .terminal => false)
      | .error _ => pure true
  if !skipPreflightForContention then
    match ← Custody.probePreEntryRemoteContainment drvCfg.gitConfig ctx.layout.repoDir ctx.remoteName decodedReq.branch decodedReq.submittedHead ctx.transports with
    | .error e =>
      return ← Format.emitError opts.json nofileLimit? exitFailed s!"pre-entry remote containment preflight failed: {reprStr e}"
    | .ok probeRes =>
      match probeRes.verdict with
      | .contained _ => pure ()
      | .diverged subHead remHead =>
        let msg := Custody.formatPreEntryDivergenceError ctx.remoteName decodedReq.branch subHead remHead
        return ← Format.emitError opts.json nofileLimit? exitFailed msg
  match ← Driver.runGate drvCfg rawReq with
  | .error err =>
    return ← Format.emitError opts.json nofileLimit? (classifyRunDriverError err) err.describe
  | .ok res =>
    let nowMs ← Context.currentWallClockMs
    Format.emitView opts.json (Format.driverResultToJson res nowMs)
    return Respond.exitCodeForDriverResult res false

def lookupCachedOwnership
    (ro : Store.ReadOnlyStore)
    (cache : List (RepoId × Option RepoOwnership))
    (repo : RepoId) :
    IO (Except Store.StoreError (Option RepoOwnership × List (RepoId × Option RepoOwnership))) := do
  match cache.find? fun p => p.1 == repo with
  | some (_, own?) => return .ok (own?, cache)
  | none =>
    match ← Store.withReadTx ro.db (Context.inferPersistedOwnershipFromReadOnlyStore ro repo) with
    | .error e => return .error e
    | .ok own? => return .ok (own?, (repo, own?) :: cache)

def runStatusAllCmd (opts : StatusOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let nowMs ← Context.currentWallClockMs
  let repoRoot? ← match ← Context.findRepoRoot opts.repoPath with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoFilter? ←
    match repoRoot? with
    | none => pure none
    | some root =>
      match ← Context.resolveRepoContextFast root opts.remote with
      | .ok ctx => pure (some ctx.repoId)
      | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoLabel? := repoFilter?.map (·.value)
  match ← Locks.inspectReadOnlyHome vandvHome with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"inspect VANDV_HOME failed: {reprStr e}"
  | .ok none =>
    Format.emitView opts.json (Format.statusAllToJson repoLabel? true [] nowMs)
    return exitOk
  | .ok (some resolvedHome) =>
    match ← Locks.inspectReadOnlyLocksDir resolvedHome with
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"status probe failed: {reprStr e}"
    | .ok _ => pure ()
    let readRes ← Store.withReadOnlyStore resolvedHome Store.defaultDbFileName fun ro => do
      let mut ownCache : List (RepoId × Option RepoOwnership) := []
      match repoFilter? with
      | some targetRepo =>
        match ← lookupCachedOwnership ro ownCache targetRepo with
        | .error e =>
          return .ok (Except.error s!"failed reading persisted ownership: {reprStr e}")
        | .ok (_, cache') =>
          ownCache := cache'
      | none => pure ()
      match ← Locks.probeNonTerminalRunsOnStore resolvedHome ro repoFilter? with
      | .error e =>
        return .ok (Except.error s!"status probe failed: {reprStr e}")
      | .ok probedRuns =>
        let mut out : List (Locks.NonTerminalRunProbe × Option RepoOwnership) := []
        for entry in probedRuns do
          match ← lookupCachedOwnership ro ownCache entry.repo with
          | .error e =>
            return .ok (Except.error s!"failed reading persisted ownership: {reprStr e}")
          | .ok (own?, cache') =>
            ownCache := cache'
            out := out ++ [(entry, own?)]
        return .ok (Except.ok out)
    match readRes with
    | .error .notFound =>
      Format.emitView opts.json (Format.statusAllToJson repoLabel? false [] nowMs)
      return exitOk
    | .error e =>
      return ← Format.emitError opts.json nofileLimit? exitFailed s!"status probe failed: {reprStr e}"
    | .ok (.error msg) =>
      return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok (.ok entries) =>
      Format.emitView opts.json (Format.statusAllToJson repoLabel? false entries nowMs)
      return exitOk

def runStatusCmd (opts : StatusOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  match opts.selector with
  | .allNonTerminal => runStatusAllCmd opts nofileLimit?
  | .single branchOpt? runIdOpt? =>
    let vandvHome ← match ← Context.resolveVandvHomeCli with
      | .ok h => pure h
      | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    let nowMs ← Context.currentWallClockMs
    let repoRoot? ← match ← Context.findRepoRoot opts.repoPath with
      | .ok v => pure v
      | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    match repoRoot? with
    | none =>
      let coldProbe : Locks.StatusProbeResult :=
        { observed := .idle, status := none, lockState := .missing, reprobed := false }
      Format.emitView opts.json (Format.statusProbeToJson "" branchOpt? coldProbe nowMs none)
      return exitOk
    | some root =>
      let ctx ← match ← Context.resolveRepoContextFast root opts.remote with
        | .ok c => pure c
        | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
      let probeRes ←
        match runIdOpt? with
        | some rawRid =>
          match RunId.parse rawRid with
          | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"invalid --run: {reprStr e}"
          | .ok rid => Locks.probeRunLiveness vandvHome ctx.repoId rid
        | none =>
          match branchOpt?.orElse (fun _ => ctx.currentBranch) with
          | some b => Locks.probeBranchStatusWithLiveness vandvHome ctx.repoId b
          | none =>
            pure (.ok { observed := .idle, status := none, lockState := .missing, reprobed := false })
      match probeRes with
      | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"status probe failed: {reprStr e}"
      | .ok probe =>
        let persistedOwnership? ← match ← Context.loadPersistedOwnershipReadOnly vandvHome ctx.repoId with
          | .ok own? => pure own?
          | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
        let fallbackBr := branchOpt?.orElse (fun _ => ctx.currentBranch)
        Format.emitView opts.json (Format.statusProbeToJson ctx.repoId.value fallbackBr probe nowMs persistedOwnership?)
        return exitOk

def readArtifactLogsReadOnly (resolvedHome : String) (repo : RepoId) (runId? : Option RunId) :
    IO (List JsonValue) := do
  match runId? with
  | none => return []
  | some rid =>
    match Locks.runLockKey repo rid with
    | .error _ => return []
    | .ok runKey =>
      let artDir := Context.joinCliPath resolvedHome Locks.artifactsDirName
      match ← Posix.lstatPath artDir with
      | .ok st =>
        if st.kind != .dir then return []
        let names ← try
            let es ← (System.FilePath.mk artDir).readDir
            pure ((es.toList.map (·.fileName)).mergeSort (· <= ·))
          catch _ => pure []
        let mut logs : List JsonValue := []
        for nm in names do
          if Locks.parseRunArtifactKeyFromEntryName? nm == some runKey then
            let full := Context.joinCliPath artDir nm
            match ← Posix.resolveConfined artDir full with
            | .ok confined =>
              match ← Git.readUtf8FileNoFollowBounded confined 65536 with
              | .ok txt =>
                logs := logs ++ [.obj [("file", .str nm), ("content", .str (Format.redactSecretsForLog txt))]]
              | .error _ => pure ()
            | .error _ => pure ()
        return logs
      | .error _ => return []

inductive LogsTarget where
  | all
  | forRun (rid : RunId)
  | empty
  deriving @[expose] DecidableEq

private def collectDefectsForLogs
    (target : LogsTarget)
    (state? : Option KernelState)
    (filteredEntries : List JournalEntry) : List JsonValue :=
  match target with
  | .empty => []
  | .forRun rid =>
    match state?.bind (fun st => findBranchRunByRunId? st rid) with
    | some br => br.defects.map (Format.defectToLogJson br.runId (some br.branch.branch))
    | none => Format.extractHistoricalDefectsFromEntries filteredEntries []
  | .all =>
    let (liveDefects, coveredRuns) :=
      match state? with
      | some st =>
        let ds := st.branchRuns.flatMap fun br =>
          br.defects.map (Format.defectToLogJson br.runId (some br.branch.branch))
        let rids := st.branchRuns.map (·.runId)
        (ds, rids)
      | none => ([], [])
    liveDefects ++ Format.extractHistoricalDefectsFromEntries filteredEntries coveredRuns

def runLogsCmd (opts : LogsOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoRoot? ← match ← Context.findRepoRoot opts.repoPath with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let (repoId?, fallbackBr?) ←
    match repoRoot? with
    | none => pure (none, opts.branch)
    | some root =>
      match ← Context.resolveRepoContextFast root opts.remote with
      | .ok ctx => pure (some ctx.repoId, opts.branch.orElse (fun _ => ctx.currentBranch))
      | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoLabel := (repoId?.map (·.value)).getD ""
  match ← Locks.inspectReadOnlyHome vandvHome with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"inspect VANDV_HOME failed: {reprStr e}"
  | .ok none =>
    Format.emitView opts.json (Format.logsViewToJson repoLabel none true none false [] [] [] [])
    return exitOk
  | .ok (some resolvedHome) =>
    match repoId? with
    | none =>
      Format.emitView opts.json (Format.logsViewToJson "" none false none false [] [] [] [])
      return exitOk
    | some repoId =>
      let explicitRunId? ← match opts.runId with
        | none => pure none
        | some raw =>
          match RunId.parse raw with
          | .ok r => pure (some r)
          | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"invalid --run: {reprStr e}"
      let dbRead ← Store.withReadOnlyStore resolvedHome Store.defaultDbFileName fun ro => do
        let targetRes : Except Store.StoreError LogsTarget ←
          if opts.showAll then pure (.ok .all)
          else match explicitRunId? with
            | some r => pure (.ok (.forRun r))
            | none =>
              match fallbackBr? with
              | none => pure (.ok .empty)
              | some b =>
                match ← ro.probeBranchStatus repoId b with
                | .error e => pure (.error e)
                | .ok none => pure (.ok .empty)
                | .ok (some v) =>
                  match v.runId with
                  | some rid => pure (.ok (.forRun rid))
                  | none => pure (.ok .empty)
        match targetRes with
        | .error e => return .error e
        | .ok target =>
          match target with
          | .empty => return .ok (.empty, [], none)
          | .all | .forRun _ =>
            match ← Store.loadJournalEntriesFromDb ro.db repoId 0 with
            | .error e => return .error e
            | .ok allEntries =>
              match ← Context.inferPersistedOwnershipFromReadOnlyStore ro repoId with
              | .error e => return .error e
              | .ok none => return .ok (target, allEntries, none)
              | .ok (some own) =>
                match ← Store.rehydrateFromDb ro.db own with
                | .error e => return .error e
                | .ok st => return .ok (target, allEntries, some st)
      match dbRead with
      | .error .notFound =>
        Format.emitView opts.json (Format.logsViewToJson repoId.value explicitRunId? false none false [] [] [] [])
        return exitOk
      | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"logs read failed: {reprStr e}"
      | .ok (target, allEntries, state?) =>
        let (filtered, runIdOpt?) :=
          match target with
          | .all => (allEntries, none)
          | .forRun rid => (allEntries.filter (fun e => Store.eventRunId? e.event == some rid), some rid)
          | .empty => ([], none)
        let (status?, parked, parkingReasons) ←
          match runIdOpt? with
          | none => pure (none, false, [])
          | some rid =>
            match ← Locks.probeRunLiveness vandvHome repoId rid with
            | .ok probe =>
              let isParked := (probe.status.map (·.parked)).getD false
              let reasons := (probe.status.map fun v => v.parkingReasons.map reprStr).getD []
              pure (some probe.observed.wireName, isParked, reasons)
            | .error e =>
              return ← Format.emitError opts.json nofileLimit? exitFailed s!"logs liveness probe failed: {reprStr e}"
        let defects := collectDefectsForLogs target state? filtered
        let stepLogs ← readArtifactLogsReadOnly resolvedHome repoId runIdOpt?
        Format.emitView opts.json
          (Format.logsViewToJson repoId.value runIdOpt? false status? parked parkingReasons defects filtered stepLogs)
        return exitOk

def runSyncCmd (opts : SyncOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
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
  let branchName ← match opts.branch.orElse (fun _ => ctx.currentBranch) with
    | some b => pure b
    | none => return ← Format.emitError opts.json nofileLimit? exitUsage "detached HEAD; pass --branch <name>"
  let branchRef ← match BranchRef.parse branchName defaultBranch with
    | .ok b => pure b
    | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"invalid branch '{branchName}': {reprStr e}"
  let paths ← match Driver.resolveDriverPaths vandvHome ctx.repoId with
    | .ok p => pure p
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed e.describe
  let ownership ← match ← Context.resolveOwnership vandvHome ctx.repoId opts.owners opts.humanOnly with
    | .ok o => pure o
    | .error msg =>
      let code := if opts.owners.isEmpty then exitFailed else exitUsage
      return ← Format.emitError opts.json nofileLimit? code msg
  let outRef ← IO.mkRef (Except.error "uninitialized" : Except String Custody.SyncRecoveryOutcome)
  match ← Locks.withBranchLease vandvHome ctx.repoId branchRef.branch .failFastRun (fun _ => do
    let expectedFullRef := "refs/heads/" ++ branchRef.branch
    match ← Git.currentBranchRef {} ctx.layout.repoDir with
    | .error e =>
      outRef.set (.error s!"cannot inspect checked-out branch: {reprStr e}")
      return .ok ()
    | .ok none =>
      outRef.set (.error s!"detached HEAD; check out '{branchRef.branch}' before running sync")
      return .ok ()
    | .ok (some actualRef) =>
      if actualRef != expectedFullRef then
        outRef.set (.error s!"checked-out branch '{actualRef}' does not match requested '{expectedFullRef}'")
        return .ok ()
    let localHead ← match ← Git.revParseCommit {} ctx.layout.repoDir expectedFullRef with
      | .ok s => pure s
      | .error e =>
        outRef.set (.error s!"local branch ref '{expectedFullRef}' does not exist: {reprStr e}")
        return .ok ()
    let custodyRes ←
      match ← Locks.inspectReadOnlyHome vandvHome with
      | .error e => pure (Except.error s!"inspect VANDV_HOME failed: {reprStr e}")
      | .ok none => pure (Except.ok none)
      | .ok (some resolvedHome) =>
        match ← Store.withReadOnlyStore resolvedHome Store.defaultDbFileName (fun ro => Store.rehydrateRepoStateReadOnly ro ownership) with
        | .error .notFound => pure (Except.ok none)
        | .error e => pure (Except.error s!"failed reading persisted custody state: {reprStr e}")
        | .ok st => pure (Except.ok ((findBranchRunByBranch? st branchRef.branch).bind (·.custody)))
    match custodyRes with
    | .error msg =>
      outRef.set (.error msg)
      return .ok ()
    | .ok custodyFromDb =>
      let curCustody := custodyFromDb.getD (.userOwned localHead)
      let gateDirRes : Except String (Option String) ←
        match ← Posix.lstatPath paths.reposDir with
        | .error .notFound => pure (.ok none)
        | .error e => pure (.error s!"failed inspecting repos dir '{paths.reposDir}': {reprStr e}")
        | .ok rst =>
          if rst.kind == .symlink then
            pure (.error s!"refusing symlink at repos dir '{paths.reposDir}'")
          else if rst.kind != .dir then
            pure (.error s!"repos dir '{paths.reposDir}' is not a directory")
          else
            match ← Posix.resolveConfined paths.reposDir paths.bareGateDir with
            | .error .notFound => pure (.ok none)
            | .error e => pure (.error s!"failed inspecting bare gate repo '{paths.bareGateDir}': {reprStr e}")
            | .ok confined =>
              match ← Posix.lstatPath confined with
              | .error .notFound => pure (.ok none)
              | .error e => pure (.error s!"failed statting bare gate repo '{confined}': {reprStr e}")
              | .ok st =>
                if st.kind == .symlink then
                  pure (.error s!"refusing symlink at bare gate repo '{confined}'")
                else if st.kind != .dir then
                  pure (.error s!"bare gate repo '{confined}' is not a directory")
                else
                  pure (.ok (some confined))
      match gateDirRes with
      | .error msg =>
        outRef.set (.error msg)
        return .ok ()
      | .ok gateDir? =>
        match ← Custody.executeSyncRecovery {} ctx.layout.repoDir gateDir? ctx.remoteUrl branchRef curCustody opts.mode ctx.transports with
        | .ok outcome => outRef.set (.ok outcome)
        | .error e => outRef.set (.error s!"sync failed: {reprStr e}")
        return .ok ()) with
  | .error (.contentionRejected _ b) =>
    return ← Format.emitError opts.json nofileLimit? exitContention s!"branch '{b}' is currently locked by an active gate run"
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"lock error: {reprStr e}"
  | .ok () =>
    match ← outRef.get with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok outcome =>
      Format.emitView opts.json (Format.syncOutcomeToJson ctx.repoId branchRef.branch outcome)
      return exitOk

def deriveEscapeScope
    (repoDir : String)
    (repoId : RepoId)
    (commitSha : CommitSha)
    (clsOpt? : Option String)
    (scopeOpt? : Option String) : IO (Except String DefectSource) := do
  let treeIdx ← match ← Driver.loadRepoTreeIndex {} repoDir commitSha with
    | .ok idx => pure idx
    | .error e => return .error s!"failed loading repository tree index for {commitSha.value}: {e.describe}"
  let cls? ← match clsOpt? with
    | none => pure none
    | some raw =>
      match DefectClass.parse (trimStr raw) with
      | .ok c => pure (some c)
      | .error e => return .error s!"invalid --defect-class '{raw}': {reprStr e}"
  let scope? ← match scopeOpt? with
    | none =>
      if cls?.isSome then pure none
      else
        match ← Git.runGitOnRepoChecked {} repoDir #["diff-tree", "--no-commit-id", "--name-only", "-r", "--root", "-m", commitSha.value] with
        | .error e =>
          return .error s!"failed deriving scope from commit {commitSha.value} (pass --scope or --defect-class): {reprStr e}"
        | .ok out =>
          let files := (out.splitOn "\n").filter (fun s => !(trimStr s).isEmpty)
          let found? := files.findSome? fun rawF =>
            let tf := trimStr rawF
            match SpecificScope.parseRepoFile tf (treeIdx.pathExists tf) with
            | .ok sc => some sc
            | .error _ => none
          match found? with
          | some sc => pure (some sc)
          | none =>
            return .error s!"cannot derive existing repo file scope from commit {commitSha.value}; pass --scope <kind:value> or --defect-class <class>"
    | some raw =>
      match Respond.parseScopeString raw treeIdx.pathExists with
      | .ok sc => pure (some sc)
      | .error e => return .error e
  match DefectSource.construct repoId cls? scope? with
  | .ok src => return .ok src
  | .error e => return .error s!"invalid escape defect source: {reprStr e}"

def runGateEscapeCmd (opts : GateEscapeOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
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
  let escapeId ← match DefectId.parse opts.defectId with
    | .ok d => pure d
    | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"invalid --defect: {reprStr e}"
  let commitSha ← match CommitSha.parse opts.commitSha with
    | .ok s => pure s
    | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"invalid --commit: {reprStr e}"
  match ← Git.commitObjectExists {} ctx.layout.repoDir commitSha with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"git commit verification failed: {reprStr e}"
  | .ok false => return ← Format.emitError opts.json nofileLimit? exitFailed s!"commit {commitSha.value} not found in repository"
  | .ok true => pure ()
  let source ← match ← deriveEscapeScope ctx.layout.repoDir ctx.repoId commitSha opts.defectClass opts.scope with
    | .ok s => pure s
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitUsage msg
  let ownership ← match ← Context.resolveOwnership vandvHome ctx.repoId opts.owners opts.humanOnly with
    | .ok o => pure o
    | .error msg =>
      let code := if opts.owners.isEmpty then exitFailed else exitUsage
      return ← Format.emitError opts.json nofileLimit? code msg
  let outRef ← IO.mkRef (Except.error "uninitialized" : Except String JsonValue)
  match ← Locks.withRepoCommitLeaseStandalone vandvHome ctx.repoId (fun _ => do
    let store ← match ← Store.openReadWrite vandvHome Store.defaultDbFileName {} with
      | .ok s => pure s
      | .error e =>
        outRef.set (.error s!"store open failed: {reprStr e}")
        return .ok ()
    try
      let state ← match ← Store.rehydrateRepoState store ownership with
        | .ok s => pure s
        | .error e =>
          outRef.set (.error s!"rehydrate failed: {reprStr e}")
          return .ok ()
      let originCs ←
        match opts.changeSetId with
        | some rawCs =>
          match ChangeSetId.parse rawCs with
          | .ok cs => pure cs
          | .error e =>
            outRef.set (.error s!"invalid --changeset: {reprStr e}")
            return .ok ()
        | none =>
          match state.ledger.passedChangeSets.reverse.head? with
          | some cs => pure cs
          | none =>
            outRef.set (.error "no passed changeset recorded in RepoLedger (pass --changeset <id> after a gate-passed run)")
            return .ok ()
      let changeIds ←
        if !opts.changes.isEmpty then
          match mapExcept ChangeId.parse opts.changes with
          | .ok cs => pure cs
          | .error e =>
            outRef.set (.error s!"invalid --change: {reprStr e}")
            return .ok ()
        else
          let fromRuns :=
            (state.branchRuns.filter fun br => br.changeSetId == originCs).flatMap fun br =>
              br.changes.map (·.changeId)
          if fromRuns.isEmpty then
            outRef.set (.error s!"cannot infer --change for changeset '{originCs.value}' (no matching branch run found); pass --change <id>")
            return .ok ()
          else
            pure fromRuns
      let occ ← match NonEmptyList.ofList? changeIds with
        | some nel => pure (OccurrenceKey.normalize nel)
        | none =>
          outRef.set (.error "no attributable change_id found for gate escape")
          return .ok ()
      let esc : GateEscape :=
        { escapeId := escapeId
          repo := ctx.repoId
          originChangeSetId := originCs
          attributedChanges := occ
          source := source
          description := trimStr opts.reason }
      let wallMs ← Context.currentWallClockMs
      let nowMs := max wallMs state.lastTimestampMs
      match VandVCore.step state nowMs (.recordGateEscape esc) with
      | .error rej =>
        outRef.set (.error s!"gate-escape rejected: {reprStr rej}")
        return .ok ()
      | .ok disp =>
        match ← Store.commitStepDisposition store nowMs (.recordGateEscape esc) disp (some state) false with
        | .error e =>
          outRef.set (.error s!"store commit failed: {reprStr e}")
          return .ok ()
        | .ok (s', _) =>
          let _ ← Store.refreshRollingFVMetrics store s' nowMs
          outRef.set (.ok (.obj
            [ ("ok", .bool true)
            , ("escape_id", .str escapeId.value)
            , ("repo", .str ctx.repoId.value)
            , ("commit", .str commitSha.value)
            , ("origin_changeset_id", .str originCs.value)
            , ("attributed_changes", .arr (occ.toList.map fun c => .str c.value))
            , ("source", .str source.render)
            , ("description", .str (trimStr opts.reason))
            , ("gate_escape_count", JsonValue.ofNat s'.ledger.gateEscapes.length) ]))
          return .ok ()
    finally
      let _ ← store.close) with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"lock error: {reprStr e}"
  | .ok () =>
    match ← outRef.get with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok payload =>
      Format.emitView opts.json payload
      return exitOk

def emptyRollingFV (repo : RepoId) (nowMs : Nat) : IO RollingFVMetricsView := do
  let owner ← Context.resolveDefaultOwnerActor
  let ownership : RepoOwnership :=
    { repo := repo, owners := NonEmptyList.singleton owner, humanOnlyGovernance := false }
  return projectRollingFVMetrics (VandVCore.init ownership) [] nowMs

def runStatsCmd (opts : StatsOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let nowMs ← Context.currentWallClockMs
  let repoRoot? ← match ← Context.findRepoRoot opts.repoPath with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoId ←
    match repoRoot? with
    | some root =>
      match ← Context.resolveRepoContextFast root opts.remote with
      | .ok ctx => pure ctx.repoId
      | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | none =>
      match RepoId.parse "local/uninitialized" with
      | .ok r => pure r
      | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed (reprStr e)
  match ← Locks.inspectReadOnlyHome vandvHome with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"inspect VANDV_HOME failed: {reprStr e}"
  | .ok none =>
    let zero ← emptyRollingFV repoId nowMs
    Format.emitView opts.json (Store.Codec.encodeRollingFVMetricsView zero)
    return exitOk
  | .ok (some resolvedHome) =>
    let res ← Store.withReadOnlyStore resolvedHome Store.defaultDbFileName fun ro => do
      let summary? ← match ← ro.probeFVMetrics repoId with
        | .ok s => pure s
        | .error e => return .error e
      let entries ← match ← Store.loadJournalEntriesFromDb ro.db repoId 0 with
        | .ok es => pure es
        | .error e => return .error e
      return .ok (summary?, entries)
    match res with
    | .error .notFound =>
      let zero ← emptyRollingFV repoId nowMs
      Format.emitView opts.json (Store.Codec.encodeRollingFVMetricsView zero)
      return exitOk
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"stats read failed: {reprStr e}"
    | .ok (none, _) =>
      let zero ← emptyRollingFV repoId nowMs
      Format.emitView opts.json (Store.Codec.encodeRollingFVMetricsView zero)
      return exitOk
    | .ok (some summary, entries) =>
      let rolling : RollingFVMetricsView :=
        if entries.isEmpty then
          match summary.rolling with
          | some r => r
          | none =>
            { lifetime := summary.lifetime
              window7d := projectWindowFVMetrics entries nowMs 7
              window30d := projectWindowFVMetrics entries nowMs 30 }
        else
          { lifetime := summary.lifetime
            window7d := projectWindowFVMetrics entries nowMs 7
            window30d := projectWindowFVMetrics entries nowMs 30 }
      Format.emitView opts.json (Store.Codec.encodeRollingFVMetricsView rolling)
      return exitOk

def runAdmitCmd (action : Admit.AdmitCliAction) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg =>
      let isJson := match action with | .status j => j | .run _ _ _ _ _ => false
      return ← Format.emitError isJson nofileLimit? exitFailed msg
  let gcfg ← match ← Context.loadGlobalConfigReadOnly vandvHome with
    | .ok c => pure c
    | .error msg =>
      let isJson := match action with | .status j => j | .run _ _ _ _ _ => false
      return ← Format.emitError isJson nofileLimit? exitFailed msg
  let cfg := Context.admitConfigFromGlobal vandvHome gcfg
  match action with
  | .status asJson =>
    match ← Admit.admitStatus cfg with
    | .error e => return ← Format.emitError asJson nofileLimit? exitFailed e.format
    | .ok st =>
      if asJson then
        IO.println (Admit.renderAdmitStatusJson st)
      else
        IO.println (Admit.renderAdmitStatusText st)
      return exitOk
  | .run memBytes limitPolicy timeoutMs? exe cmdArgs =>
    let cwdStr ← try
        let d ← IO.currentDir
        pure d.toString
      catch _ => pure ""
    let req : Admit.AdmitRequest :=
      { memoryBytes := memBytes
        limit := limitPolicy
        timeoutMs := timeoutMs?
        worktree := cwdStr }
    let cmdSpec : Admit.CommandSpec :=
      { exe := exe
        args := cmdArgs
        inheritEnv := true
        cwd := cwdStr }
    let runRes ← Admit.runWithAdmission cfg req cmdSpec
    match runRes with
    | .error e =>
      IO.eprintln (Format.annotateNofileError nofileLimit? e.format)
      return Admit.admitExitCode (.error e)
    | .ok r =>
      return Admit.admitExitCode (.ok r)

def runGcCmd (opts : GcOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let nowMs ← Context.currentWallClockMs
  let repoRoot? ← match ← Context.findRepoRoot opts.repoPath with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoCtx? ←
    match repoRoot? with
    | none => pure none
    | some root =>
      match ← Context.resolveRepoContextFast root opts.remote with
      | .ok ctx =>
        pure (some
          { repoId := ctx.repoId
            repoDir := ctx.layout.repoDir
            remoteName := ctx.remoteName
            remoteConfigured := ctx.remoteUrl.isSome
            transports := ctx.transports })
      | .error msg =>
        if opts.repoPath.isSome then
          return ← Format.emitError opts.json nofileLimit? exitFailed msg
        else
          pure none
  let gcCfg : GC.GCConfig :=
    { retentionMs := opts.retentionMs.getD GC.defaultRetentionMs
      repoContext := repoCtx? }
  match ← GC.runGC vandvHome nowMs gcCfg with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"gc failed: {reprStr e}"
  | .ok receipt =>
    Format.emitView opts.json (Format.gcReceiptToJson receipt)
    return exitOk

def dispatchCommand (cmd : Command) (nofileLimit? : Option UInt64) : IO UInt32 :=
  match cmd with
  | .version => do
    IO.println VandVCore.versionLine
    return exitOk
  | .help => do
    IO.println cliUsageText
    return exitOk
  | .capabilities asJson => do
    Format.emitView asJson Format.capabilitiesValue
    return exitOk
  | .init opts => Hook.runInit opts nofileLimit?
  | .admitPush opts => Hook.runAdmitPush opts nofileLimit?
  | .run opts => runGateCmd opts nofileLimit?
  | .respond opts => Respond.runRespond opts nofileLimit?
  | .status opts => runStatusCmd opts nofileLimit?
  | .logs opts => runLogsCmd opts nofileLimit?
  | .sync opts => runSyncCmd opts nofileLimit?
  | .abort opts => Respond.runAbort opts nofileLimit?
  | .ejectChange opts => Respond.runEjectChange opts nofileLimit?
  | .gateEscape opts => runGateEscapeCmd opts nofileLimit?
  | .stats opts => runStatsCmd opts nofileLimit?
  | .doctor opts => Doctor.runDoctor opts nofileLimit?
  | .admit act => runAdmitCmd act nofileLimit?
  | .gc opts => runGcCmd opts nofileLimit?
  | .migrateDb opts => Migrate.runMigrateDbCmd opts nofileLimit?
  | .migrateConfig opts => Migrate.runMigrateConfigCmd opts nofileLimit?

end VandVCLI.Commands
