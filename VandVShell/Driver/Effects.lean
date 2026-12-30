module

public import VandVShell.Driver.Commands
public import VandVShell.Driver.Prompts
public import VandVShell.GitHub

open VandVCore

public section

namespace VandVShell.Driver

def requireRunAndPolicy
    (state : KernelState)
    (runId : RunId) : Except DriverError (BranchRunState × TrustedPolicySnapshot) := do
  let br ← match findBranchRunByRunId? state runId with
    | some b => .ok b
    | none => .error (.missingRunState runId)
  let pol ← match br.policy with
    | some p => .ok p
    | none => .error (.missingPolicy runId)
  .ok (br, pol)

private def requireRunWorktreeDir
    (paths : DriverPaths)
    (br : BranchRunState) : Except DriverError (String × String) :=
  match activeWorktreeId? br with
  | some wtId => .ok (wtId, worktreeDirForId paths wtId)
  | none => .error (.missingWorktree br.runId)

def requirePendingKey
    (state : KernelState)
    (runId : RunId) : Except DriverError IdempotencyKey :=
  match projectPendingRecovery state runId with
  | .probePendingEffect pend => .ok pend.idempotencyKey
  | _ => .error (.missingPendingEffect runId)

private def confirmedDefectsOf (findings : List GateFinding) : List ConfirmedDefectFinding :=
  findings.filterMap fun
    | .confirmedDefect f => some f
    | _ => none

private def firstInfrastructureFlake? (findings : List GateFinding) : Option String :=
  findings.findSome? fun
    | .infrastructureFlake _ _ src _ => some src
    | _ => none

def decodeReadOnlyDocOrLintOutput
    (boundary : String)
    (pol : TrustedPolicySnapshot)
    (expectedHead : CommitSha)
    (pathExists : String → Bool)
    (payload : BoundaryPayload) : Except DecodeError DocumentStepReport := do
  let report ← decodeDocumentOutputJson pol pathExists payload
  if report.headSha != expectedHead then
    throw (.schemaViolation s!"{boundary}.head_sha"
      s!"head_sha mismatch: expected {expectedHead.value}, got {report.headSha.value}")
  let confirmed := confirmedDefectsOf report.findings
  if confirmed.length > 1 then
    throw (.schemaViolation s!"{boundary}.findings"
      s!"expected at most 1 confirmed-defect finding per {boundary} report, got {confirmed.length}")
  .ok report

def requireConfinedActiveWorktree
    (cfg : DriverConfig)
    (paths : DriverPaths)
    (br : BranchRunState) : IO (Except DriverError (String × String)) := do
  let (wtId, rawWtDir) ← match requireRunWorktreeDir paths br with
    | .ok v => pure v
    | .error e => return .error e
  match ← verifyConfinedWorktreeDir cfg paths rawWtDir false with
  | .error e => return .error e
  | .ok none => return .error (.missingWorktree br.runId)
  | .ok (some confinedDir) => return .ok (wtId, confinedDir)

private def resolveConfinedUpstreamProbeDir
    (cfg : DriverConfig)
    (paths : DriverPaths)
    (br : BranchRunState) : IO (Except DriverError String) := do
  match activeWorktreeId? br with
  | some _ =>
    match ← requireConfinedActiveWorktree cfg paths br with
    | .ok (_, wtDir) => return .ok wtDir
    | .error e => return .error e
  | none =>
    match ← Posix.resolveConfined paths.reposDir paths.bareGateDir with
    | .ok bareDir => return .ok bareDir
    | .error e => return .error (.posixError s!"resolve bare gate repo {paths.bareGateDir}" e)

private def probeWorktreeHeadAndCleanliness
    (cfg : DriverConfig)
    (wtDir : String) : IO (Except DriverError (CommitSha × WorktreeCleanliness)) := do
  let headSha ← match ← Git.revParseCommit cfg.gitConfig wtDir "HEAD" with
    | .ok h => pure h
    | .error e => return .error (.gitError e)
  let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig wtDir with
    | .ok c => pure c
    | .error e => return .error (.gitError e)
  return .ok (headSha, cl)

private def isConventionalPrefixToken (tok : String) : Bool :=
  match tok.toList.reverse with
  | ':' :: beforeColonRev =>
    let body :=
      match beforeColonRev with
      | '!' :: restRev => restRev.reverse
      | _ => beforeColonRev.reverse
    let typeChars := body.takeWhile isAsciiLetter
    if typeChars.isEmpty then false
    else
      match body.drop typeChars.length with
      | [] => true
      | '(' :: afterOpen =>
        match afterOpen.reverse with
        | ')' :: scopeRev =>
          !scopeRev.isEmpty && scopeRev.all (fun c =>
            isAsciiLetter c || isAsciiDigit c || c == '-' || c == '_' || c == '/' || c == '.' || c == ',')
        | _ => false
      | _ => false
  | _ => false

private def isTrailingTitleSeparator (c : Char) : Bool :=
  c == ',' || c == ';' || c == ':' || c == '-' || c == '/' ||
  c == '+' || c == '&' || c == '|' || c == '(' || c == '[' || c == '{' ||
  isUnicodeWhitespace c

private def trimTrailingTitleSeparators (s : String) : String :=
  let rev := s.toList.reverse.dropWhile isTrailingTitleSeparator
  String.ofList rev.reverse

private def firstNonEmptyLine (raw : String) : String :=
  let norm := Host.normalizeNewlines raw
  match (norm.splitOn "\n").find? (fun l => !(trimStr l).isEmpty) with
  | some l => l
  | none => ""

private def takeWordsWithinLimit (maxLen : Nat) (words : List String) : List String :=
  let rec go (accRev : List String) (curLen : Nat) : List String → List String
    | [] => accRev.reverse
    | w :: rest =>
      let wLen := w.length
      let added := if accRev.isEmpty then wLen else curLen + 1 + wLen
      if added <= maxLen then
        go (w :: accRev) added rest
      else
        accRev.reverse
  go [] 0 words

private def truncateTitleLine (cleaned : String) (maxLen : Nat) : String :=
  if cleaned.length <= maxLen then
    cleaned
  else
    let words := splitWhitespaceFields cleaned
    let kept := takeWordsWithinLimit maxLen words
    let hardCut := String.ofList (cleaned.toList.take maxLen)
    match kept with
    | [] => hardCut
    | [onlyWord] =>
      if isConventionalPrefixToken onlyWord then hardCut
      else
        let trimmed := trimTrailingTitleSeparators onlyWord
        if trimmed.isEmpty then onlyWord else trimmed
    | w0 :: rest =>
      if isConventionalPrefixToken w0 then
        let trimmedSubj := trimTrailingTitleSeparators (String.intercalate " " rest)
        if trimmedSubj.isEmpty then hardCut
        else w0 ++ " " ++ trimmedSubj
      else
        let joined := String.intercalate " " kept
        let trimmed := trimTrailingTitleSeparators joined
        if trimmed.isEmpty then joined else trimmed

def sanitizeSingleLineTitle (raw : String) (fallback : String) (maxLen : Nat := 72) : String :=
  let firstLine := firstNonEmptyLine raw
  let cleaned := trimStr (String.intercalate " " (splitWhitespaceFields firstLine))
  if !cleaned.isEmpty then
    truncateTitleLine cleaned maxLen
  else
    let fbLine := firstNonEmptyLine fallback
    let fbClean := trimStr (String.intercalate " " (splitWhitespaceFields fbLine))
    if fbClean.isEmpty then
      truncateTitleLine "feat: update branch" maxLen
    else
      truncateTitleLine fbClean maxLen

private def buildPRRenderInputWithDraft
    (cfg : DriverConfig)
    (policy : TrustedPolicySnapshot)
    (metaVal : PolicyRuntimeMeta)
    (br : BranchRunState)
    (headSha : CommitSha)
    (closingRefs : List String)
    (draft : PRNarrativeDraft) : GitHub.PRRenderInput :=
  let summary := cfg.prSummaryOverride.getD draft.summary
  let intentCombined :=
    if br.changes.isEmpty then none
    else some (String.intercalate "\n\n" (br.changes.map fun c => c.intent.text))
  { policy := policy
    runId := br.runId
    headSha := headSha
    repoSlug := cfg.repoSlug
    summary := summary
    intentText := intentCombined
    callerPublishIntent := cfg.callerPublishIntent
    trustedTemplate := metaVal.prTemplateContent
    authorNarrative := some draft.authorNarrative
    closingRefs := closingRefs
    verificationSummary := draft.verificationSummary
    riskSummary := draft.riskSummary }

private def resolvePRTitle (cfg : DriverConfig) (br : BranchRunState) : String :=
  let firstIntent := (br.changes.head?.map fun c => c.intent.text).getD ""
  let defaultTitle := sanitizeSingleLineTitle firstIntent s!"feat: update {br.branch.branch}"
  cfg.prTitleOverride.getD defaultTitle

private def synthesizePRContent
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (pol : TrustedPolicySnapshot)
    (metaVal : PolicyRuntimeMeta)
    (br : BranchRunState)
    (effectiveBaseBranch : String)
    (headSha : CommitSha)
    (closingRefs : List String) : IO (Except DriverError Host.PRContent) := do
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let baseSha ← match ← resolveEffectiveDiffBaseSha cfg rt wtDir pol with
    | .ok s => pure s
    | .error e => return .error e
  let (mergeBaseSha, changedPaths, diffStat) ← match ← loadPRDiffSummary cfg.gitConfig wtDir baseSha headSha with
    | .ok v => pure v
    | .error e => return .error e
  let verEv? :=
    match ← rt.lastVerifyEvidenceRef.get with
    | some ev => if ev.headSha == headSha then some ev else none
    | none => none
  let title := resolvePRTitle cfg br
  let requiredHeadings :=
    match metaVal.prTemplateContent with
    | some tpl => GitHub.extractTemplateH1Headings tpl
    | none => []
  let prompt := buildPRNarrativePrompt
    headSha mergeBaseSha br.branch.branch effectiveBaseBranch
    changedPaths diffStat (changeIntentsOf br) verEv? br.defects
    closingRefs metaVal.prTemplateContent requiredHeadings
  let req : Agent.ReadOnlyTurnRequest :=
    { turnKind := .readOnlyDocument
      disableProjectSettings := pol.disableProjectSettings
      targetWorktreePath := wtDir
      prompt := prompt
      timeoutMs := cfg.agentTimeoutMs
      tempRootOverride := cfg.tempRootOverride }
  match Agent.validatePolicyReadOnlyRequest .readOnlyDocument pol req with
  | .error e => return .error (.agentError e)
  | .ok () =>
    let decodeAndRender (payload : BoundaryPayload) : Except DecodeError Host.PRContent := do
      let draft ← decodePRNarrativeDraftJson headSha payload
      let renderIn := buildPRRenderInputWithDraft cfg pol metaVal br headSha closingRefs draft
      match GitHub.renderPullRequest title renderIn with
      | .ok content => .ok content
      | .error hostErr => .error (.schemaViolation "pr_narrative" hostErr.describe)
    match ← Agent.invokeReadOnlyDecoded cfg.harness req decodeAndRender with
    | .error e => return .error (.agentError e)
    | .ok decoded => return .ok decoded.report

def execLoadTrustedPolicy
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (key : IdempotencyKey)
    (repo : RepoId)
    (defaultBranch : String) : IO (Except DriverError InputEvent) := do
  match ← ensureBareGateRepo cfg rt.paths with
  | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  | .ok () =>
    match ← resolveEffectiveRemote cfg with
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
    | .ok remoteUrl =>
      match ← Git.loadTrustedRepoConfig cfg.gitConfig rt.paths.bareGateDir repo remoteUrl defaultBranch cfg.transports with
      | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
      | .ok loaded =>
        match ← syncBareMirrorBaseRefsLocked cfg rt repo defaultBranch loaded.trustedCommitSha true with
        | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
        | .ok () =>
          rt.policyMetaRef.set (some
            { digest := loaded.decoded.policy.digest
              trustedCommitSha := loaded.trustedCommitSha
              resourceHints := loaded.decoded.resourceHints
              verifyInstructions := loaded.decoded.verifyInstructions
              documentInstructions := loaded.decoded.documentInstructions
              prTemplateContent := loaded.prTemplateContent })
          return .ok (.effectCompleted key (.policyLoaded loaded.decoded.policy))

def execPrepareWorktree
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (key : IdempotencyKey)
    (runId : RunId)
    (repo : RepoId)
    (branch : BranchRef)
    (submittedHead : CommitSha) : IO (Except DriverError InputEvent) := do
  match ← ensureBareGateRepo cfg rt.paths with
  | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  | .ok () =>
    let wtName ← match worktreeNameForRun repo runId with
      | .ok w => pure w
      | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
    let stageRef := s!"refs/vandv/probe/submit-{wtName}"
    match ← Custody.fetchCommitBetweenLocalRepos cfg.gitConfig rt.paths.bareGateDir cfg.sourceRepoDir submittedHead stageRef with
    | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
    | .ok () =>
      let wtDir := worktreeDirForId rt.paths wtName
      let preparedDir ←
        match ← verifyConfinedWorktreeDir cfg rt.paths wtDir true with
        | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
        | .ok (some confinedDir) => pure confinedDir
        | .ok none =>
          match ← Git.addDetachedWorktree cfg.gitConfig rt.paths.bareGateDir rt.paths.worktreeParentDir wtName submittedHead with
          | .ok d => pure d
          | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
      match requireRunAndPolicy state runId with
      | .ok (_, pol) =>
        match ← syncBareMirrorBaseRefsLocked cfg rt pol.repo pol.trustedDefaultBranch pol.trustedCommitSha true with
        | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
        | .ok () => pure ()
        match pol.commands.prepare with
        | some prepCmd =>
          let metaVal ← match ← ensurePolicyMeta cfg rt pol with
            | .ok m => pure m
            | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
          match ← runTrustedRepoCommand cfg metaVal.resourceHints preparedDir .rebase "prepare" prepCmd with
          | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
          | .ok rec =>
            if rec.timedOut || rec.exitCode != 0 then
              return .ok (.effectCompleted key (.effectFailed s!"commands.prepare failed (exit={rec.exitCode}): {rec.stderrSummary}"))
        | none => pure ()
      | .error _ => pure ()
      let _ := branch
      let headSha ← match ← Git.revParseCommit cfg.gitConfig preparedDir "HEAD" with
        | .ok h => pure h
        | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
      let cleanliness ← match ← Git.probeWorktreeCleanliness cfg.gitConfig preparedDir with
        | .ok c => pure c
        | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
      return .ok (.effectCompleted key (.worktreePrepared wtName headSha cleanliness))

def execPrepareResweepWorktree
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (key : IdempotencyKey)
    (runId : RunId)
    (branch : BranchRef)
    (parkedHead newHead : CommitSha) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state runId with
    | .ok v => pure v
    | .error e => return .error e
  match ← ensureBareGateRepo cfg rt.paths with
  | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  | .ok () => pure ()
  let (wtId, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  let (curWtHead, curCl) ← match ← probeWorktreeHeadAndCleanliness cfg wtDir with
    | .ok v => pure v
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  if curCl != .clean then
    return .ok (.effectCompleted key (.resweepWorktreePrepared curWtHead curCl false []))
  let archiveRef ← match Custody.mkArchiveRef branch "pre-resweep" curWtHead with
    | .ok r => pure r
    | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  match ← Custody.ensureArchiveRef cfg.gitConfig wtDir archiveRef curWtHead with
  | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  | .ok () => pure ()
  let stageRef := s!"refs/vandv/probe/resweep-{wtId}"
  match ← Custody.fetchCommitBetweenLocalRepos cfg.gitConfig rt.paths.bareGateDir cfg.sourceRepoDir newHead stageRef with
  | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  | .ok () => pure ()
  match ← Git.runGitOnRepoChecked cfg.gitConfig wtDir #["checkout", "--detach", newHead.value] with
  | .error e =>
    match ← probeWorktreeHeadAndCleanliness cfg wtDir with
    | .ok (failHead, failCl) =>
      return .ok (.effectCompleted key (.resweepWorktreePrepared failHead failCl false []))
    | .error _ =>
      return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  | .ok _ => pure ()
  let mut prepOk := true
  match ← syncBareMirrorBaseRefsLocked cfg rt pol.repo pol.trustedDefaultBranch pol.trustedCommitSha true with
  | .error _ => prepOk := false
  | .ok () => pure ()
  if prepOk then
    match pol.commands.prepare with
    | some prepCmd =>
      match ← ensurePolicyMeta cfg rt pol with
      | .error _ => prepOk := false
      | .ok metaVal =>
        match ← runTrustedRepoCommand cfg metaVal.resourceHints wtDir .rebase "prepare" prepCmd with
        | .error _ => prepOk := false
        | .ok rec =>
          if rec.timedOut || rec.exitCode != 0 then
            prepOk := false
    | none => pure ()
  let (afterHead, afterCl) ← match ← probeWorktreeHeadAndCleanliness cfg wtDir with
    | .ok v => pure v
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  let prepOkFinal := prepOk && (afterHead == newHead)
  if afterCl != .clean || !prepOkFinal then
    return .ok (.effectCompleted key (.resweepWorktreePrepared afterHead afterCl prepOkFinal []))
  let mods ← match ← diffNamesBetween cfg.gitConfig wtDir parkedHead afterHead with
    | .ok ms => pure ms
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  return .ok (.effectCompleted key (.resweepWorktreePrepared afterHead afterCl true mods))

def execSweepRebase
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (key : IdempotencyKey)
    (runId : RunId)
    (cmdStr : String) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state runId with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let beforeHead := currentHeadOfRun br
  match ← executeRebaseOrMerge cfg rt wtDir pol beforeHead cmdStr with
  | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  | .ok (newHead, cl, baseAnc, custodyOk, mods) =>
    return .ok (.effectCompleted key (.rebaseCompleted newHead cl baseAnc custodyOk mods))

def execFixerRepair
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (key : IdempotencyKey)
    (spec : AgentInvocationSpec)
    (step : CheckStep)
    (fixerActor : ActorId) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state spec.runId with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let prompt := buildFixerPrompt step fixerActor spec.headSha br.defects spec.changeIntents
  let fixReq : Agent.FixerTurnRequest :=
    { step := step
      fixerActor := fixerActor
      disableProjectSettings := pol.disableProjectSettings
      targetWorktreePath := wtDir
      prompt := prompt
      timeoutMs := cfg.agentTimeoutMs
      tempRootOverride := cfg.tempRootOverride }
  match ← cfg.harness.invokeFixer fixReq with
  | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  | .ok _ =>
    match ← commitWorktreeChanges cfg wtDir spec.headSha fixerActor s!"fix(vandv): repair {checkStepWireName step} defect" with
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
    | .ok (newHead, cl, mods) =>
      if cl == .clean && newHead == spec.headSha then
        return .ok (.effectCompleted key (.effectFailed "fixer completed without advancing commit head"))
      else
        return .ok (.effectCompleted key (.repairCommitLanded newHead cl fixerActor mods))

def execVerifyUpstreamCommit
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (key : IdempotencyKey)
    (runId : RunId)
    (landedCommit targetHead : CommitSha) : IO (Except DriverError InputEvent) := do
  let br ← match findBranchRunByRunId? state runId with
    | some b => pure b
    | none => return .error (.missingRunState runId)
  let probeDir ← match ← resolveConfinedUpstreamProbeDir cfg rt.paths br with
    | .ok d => pure d
    | .error e => return .error e
  match ← Git.verifyUpstreamCommit cfg.gitConfig probeDir landedCommit targetHead with
  | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  | .ok probe =>
    return .ok (.effectCompleted key (.upstreamCommitVerified probe.landedCommit probe.commitExists probe.isAncestorOrPinned))

@[expose] def formatPublishFactsFailure
    (proposedHead : CommitSha)
    (remoteHead? : Option CommitSha)
    (err : Custody.CustodyError) : String :=
  match err with
  | .decodeError .missingContainmentEvidence =>
    let remoteStr :=
      match remoteHead? with
      | some r => r.value
      | none => "<none>"
    s!"{reprStr err} (proposed_head={proposedHead.value}, remote_head={remoteStr})"
  | _ => reprStr err

def execPreparePublishFacts
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (key : IdempotencyKey)
    (runId : RunId)
    (branch : BranchRef)
    (headSha : CommitSha) : IO (Except DriverError InputEvent) := do
  let (br, _) ← match requireRunAndPolicy state runId with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let remoteUrl ← match ← resolveEffectiveRemote cfg with
    | .ok u => pure u
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  let archiveRef ← match Custody.mkArchiveRef branch "pre-push" headSha with
    | .ok r => pure r
    | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  match ← Custody.ensureArchiveRef cfg.gitConfig wtDir archiveRef headSha with
  | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  | .ok () =>
    match ← Custody.probeAndDecodePrePushSafetyPlanWithRemote cfg.gitConfig wtDir remoteUrl branch headSha br.submittedHead none archiveRef cfg.transports br.resweepSubmittedHeads with
    | .error (e, remoteHead?) =>
      return .ok (.effectCompleted key (.effectFailed (formatPublishFactsFailure headSha remoteHead? e)))
    | .ok probeRes =>
      match ← cfg.host.findPullRequestByBranch branch with
      | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
      | .ok livePr =>
        return .ok (.effectCompleted key (.publishFactsReady probeRes.plan livePr))

def execWritePrePushAttestation
    (cfg : DriverConfig)
    (state : KernelState)
    (key : IdempotencyKey)
    (runId : RunId)
    (prRef : PullRequestRef)
    (proposedHead : CommitSha) : IO (Except DriverError InputEvent) := do
  let (_, pol) ← match requireRunAndPolicy state runId with
    | .ok v => pure v
    | .error e => return .error e
  match ← Host.writePrePushAttestation cfg.host runId prRef proposedHead pol.digest with
  | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  | .ok att =>
    match ← Host.verifyPrePushAttestation cfg.host prRef proposedHead (some pol.digest) with
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
    | .ok _ =>
      return .ok (.effectCompleted key (.prePushAttestationWritten att.prRef att.proposedHead))

def execPushWithSafety
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (key : IdempotencyKey)
    (runId : RunId)
    (witness : PushSafetyWitness) : IO (Except DriverError InputEvent) := do
  let (br, _) ← match requireRunAndPolicy state runId with
    | .ok v => pure v
    | .error e => return .error e
  let (wtId, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let remoteUrl ← match ← resolveEffectiveRemote cfg with
    | .ok u => pure u
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  match ← Custody.executeGuardedPush cfg.gitConfig wtDir wtId remoteUrl br.branch witness cfg.transports with
  | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))
  | .ok (.pushed pushedHead _) =>
    return .ok (.effectCompleted key (.pushSucceeded pushedHead))
  | .ok (.casConflict _ _ (some evOutcome)) =>
    return .ok (.effectCompleted key evOutcome)
  | .ok (.casConflict _ _ none) =>
    return .ok (.effectCompleted key (.effectFailed "CAS push conflict without observed remote head"))

def execPublishPullRequest
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (key : IdempotencyKey)
    (runId : RunId)
    (branch : BranchRef)
    (effectiveBaseBranch : String)
    (headSha : CommitSha)
    (closingRefs : List String) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state runId with
    | .ok v => pure v
    | .error e => return .error e
  let metaVal ← match ← ensurePolicyMeta cfg rt pol with
    | .ok m => pure m
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  let prContent ← match ← synthesizePRContent cfg rt pol metaVal br effectiveBaseBranch headSha closingRefs with
    | .ok c => pure c
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  let targetPrRef ← match ← cfg.host.findPullRequestByBranch branch with
    | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
    | .ok none =>
      match ← cfg.host.createPullRequest branch effectiveBaseBranch prContent with
      | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
      | .ok created => pure created.prRef
    | .ok (some existing) =>
      match ← cfg.host.updatePullRequest existing.prRef prContent with
      | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
      | .ok updatedRef => pure updatedRef
  let exp : Host.ReconcileExpectation :=
    { prRef := targetPrRef
      expectedHeadSha := headSha
      expectedPolicyDigest := some pol.digest
      requiredClosingRefs := closingRefs
      repoSlug := cfg.repoSlug }
  match ← Host.reconcilePullRequest cfg.host exp with
  | .error e => return .ok (.effectCompleted key (.effectFailed e.describe))
  | .ok report =>
    return .ok (.effectCompleted key report.toPullRequestPublishedOutcome)

def execCleanupWorktree
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (key : IdempotencyKey)
    (worktreeId : String) : IO (Except DriverError InputEvent) := do
  let wtDir := worktreeDirForId rt.paths worktreeId
  match ← verifyConfinedWorktreeDir cfg rt.paths wtDir false with
  | .error e =>
    return .ok (.effectCompleted key (.effectFailed e.describe))
  | .ok none =>
    return .ok (.effectCompleted key .worktreeCleaned)
  | .ok (some confinedDir) =>
    match ← Git.removeDetachedWorktree cfg.gitConfig rt.paths.bareGateDir rt.paths.worktreeParentDir confinedDir with
    | .ok () => return .ok (.effectCompleted key .worktreeCleaned)
    | .error e => return .ok (.effectCompleted key (.effectFailed (reprStr e)))

def execReadOnlyReview
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (spec : AgentInvocationSpec) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state spec.runId with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let baseSha ← match ← resolveEffectiveDiffBaseSha cfg rt wtDir pol with
    | .ok s => pure s
    | .error e => return .error e
  let allChanged ← match ← deriveChangedPathsFromGit cfg.gitConfig wtDir baseSha spec.headSha with
    | .ok ps => pure ps
    | .error e => return .error e
  let treeIdx ← match ← loadRepoTreeIndex cfg.gitConfig wtDir spec.headSha with
    | .ok idx => pure idx
    | .error e => return .error e
  let req : Agent.ReadOnlyTurnRequest :=
    { turnKind := .readOnlyReview
      disableProjectSettings := pol.disableProjectSettings
      targetWorktreePath := wtDir
      prompt := buildReviewPrompt pol spec allChanged
      timeoutMs := cfg.agentTimeoutMs
      tempRootOverride := cfg.tempRootOverride }
  match ← Agent.invokeReview cfg.harness req pol allChanged treeIdx.pathExists with
  | .error e => return .error (.agentError e)
  | .ok decoded => return .ok (.reviewStepReported spec.runId decoded.report)

def execReadOnlyDocument
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (spec : AgentInvocationSpec) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state spec.runId with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let metaVal ← match ← ensurePolicyMeta cfg rt pol with
    | .ok m => pure m
    | .error e => return .error e
  let baseSha ← match ← resolveEffectiveDiffBaseSha cfg rt wtDir pol with
    | .ok s => pure s
    | .error e => return .error e
  let allChanged ← match ← deriveChangedPathsFromGit cfg.gitConfig wtDir baseSha spec.headSha with
    | .ok ps => pure ps
    | .error e => return .error e
  let treeIdx ← match ← loadRepoTreeIndex cfg.gitConfig wtDir spec.headSha with
    | .ok idx => pure idx
    | .error e => return .error e
  let req : Agent.ReadOnlyTurnRequest :=
    { turnKind := .readOnlyDocument
      disableProjectSettings := pol.disableProjectSettings
      targetWorktreePath := wtDir
      prompt := buildDocumentPrompt spec allChanged metaVal.documentInstructions
      timeoutMs := cfg.agentTimeoutMs
      tempRootOverride := cfg.tempRootOverride }
  match Agent.validatePolicyReadOnlyRequest .readOnlyDocument pol req with
  | .error e => return .error (.agentError e)
  | .ok () =>
    match ← Agent.invokeReadOnlyDecoded cfg.harness req
        (decodeReadOnlyDocOrLintOutput "document_output" pol spec.headSha treeIdx.pathExists) with
    | .error e => return .error (.agentError e)
    | .ok decoded =>
      match decoded.report.autoEditKind with
      | some .lintFactualDefect | some .deterministicMechanicalFormat =>
        return .error (.invalidConfig s!"document step returned invalid auto_edit_kind: {reprStr decoded.report.autoEditKind}")
      | none | some .documentFactualDefect =>
        match confirmedDefectsOf decoded.report.findings with
        | [defect] =>
          return .ok (.pass1AutoEditReported spec.runId .document .documentFactualDefect
            spec.headSha decoded.report.modifiedPaths (some cfg.docEditorActor) (some defect))
        | [] =>
          match firstInfrastructureFlake? decoded.report.findings with
          | some flakeSrc =>
            return .error (.invalidConfig s!"document step reported unresolved infrastructure flake: {flakeSrc}")
          | none =>
            return .ok (.cleanStepCompleted spec.runId .document spec.headSha)
        | extra =>
          return .error (.invalidConfig s!"document step emitted {extra.length} confirmed defects (max 1)")

def execReadOnlyVerify
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (spec : AgentInvocationSpec)
    (cmdRecords : List CommandExecRecord)
    (unexpectedTestsDetected : Bool) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state spec.runId with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let metaVal ← match ← ensurePolicyMeta cfg rt pol with
    | .ok m => pure m
    | .error e => return .error e
  let baseSha ← match ← resolveEffectiveDiffBaseSha cfg rt wtDir pol with
    | .ok s => pure s
    | .error e => return .error e
  let allChanged ← match ← deriveChangedPathsFromGit cfg.gitConfig wtDir baseSha spec.headSha with
    | .ok ps => pure ps
    | .error e => return .error e
  let treeIdx ← match ← loadRepoTreeIndex cfg.gitConfig wtDir spec.headSha with
    | .ok idx => pure idx
    | .error e => return .error e
  let req : Agent.ReadOnlyTurnRequest :=
    { turnKind := .readOnlyVerify
      disableProjectSettings := pol.disableProjectSettings
      targetWorktreePath := wtDir
      prompt := buildVerifyPrompt pol spec allChanged metaVal.verifyInstructions cmdRecords unexpectedTestsDetected
      timeoutMs := cfg.agentTimeoutMs
      tempRootOverride := cfg.tempRootOverride }
  match ← Agent.invokeVerify cfg.harness req pol unexpectedTestsDetected treeIdx.pathExists treeIdx.hasRegularBlob with
  | .error e => return .error (.agentError e)
  | .ok decoded =>
    rt.lastVerifyEvidenceRef.set (some
      { headSha := spec.headSha
        report := decoded.report
        cmdRecords := cmdRecords })
    return .ok (.verifyStepReported spec.runId decoded.report)

def execReadOnlyLintAgent
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (spec : AgentInvocationSpec)
    (lintCmdRecords : List CommandExecRecord)
    (overrideHead? : Option CommitSha := none)
    (overrideModifiedPaths : List String := [])
    (requireDefect : Bool := false) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state spec.runId with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let effHead := overrideHead?.getD spec.headSha
  let baseSha ← match ← resolveEffectiveDiffBaseSha cfg rt wtDir pol with
    | .ok s => pure s
    | .error e => return .error e
  let allChanged ← match ← deriveChangedPathsFromGit cfg.gitConfig wtDir baseSha effHead with
    | .ok ps => pure ps
    | .error e => return .error e
  let treeIdx ← match ← loadRepoTreeIndex cfg.gitConfig wtDir effHead with
    | .ok idx => pure idx
    | .error e => return .error e
  let req : Agent.ReadOnlyTurnRequest :=
    { turnKind := .readOnlyLint
      disableProjectSettings := pol.disableProjectSettings
      targetWorktreePath := wtDir
      prompt := buildLintPrompt { spec with headSha := effHead } allChanged lintCmdRecords overrideModifiedPaths
      timeoutMs := cfg.agentTimeoutMs
      tempRootOverride := cfg.tempRootOverride }
  match Agent.validatePolicyReadOnlyRequest .readOnlyLint pol req with
  | .error e => return .error (.agentError e)
  | .ok () =>
    match ← Agent.invokeReadOnlyDecoded cfg.harness req
        (decodeReadOnlyDocOrLintOutput "lint_output" pol effHead treeIdx.pathExists) with
    | .error e => return .error (.agentError e)
    | .ok decoded =>
      match decoded.report.autoEditKind with
      | some .documentFactualDefect | some .deterministicMechanicalFormat =>
        return .error (.invalidConfig s!"lint step returned invalid auto_edit_kind: {reprStr decoded.report.autoEditKind}")
      | none | some .lintFactualDefect =>
        match confirmedDefectsOf decoded.report.findings with
        | [defect] =>
          let modPaths :=
            if overrideModifiedPaths.isEmpty then decoded.report.modifiedPaths else overrideModifiedPaths
          return .ok (.pass1AutoEditReported spec.runId .lint .lintFactualDefect
            effHead modPaths (some cfg.lintEditorActor) (some defect))
        | [] =>
          if requireDefect then
            return .error (.invalidConfig "trusted format/lint command failed, timed out, or modified files without emitting a confirmed defect")
          match firstInfrastructureFlake? decoded.report.findings with
          | some flakeSrc =>
            return .error (.invalidConfig s!"lint step reported unresolved infrastructure flake: {flakeSrc}")
          | none =>
            return .ok (.cleanStepCompleted spec.runId .lint effHead)
        | extra =>
          return .error (.invalidConfig s!"lint step emitted {extra.length} confirmed defects (max 1)")

def execLintTrustedCommand
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (runId : RunId)
    (cmdStr : String) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state runId with
    | .ok v => pure v
    | .error e => return .error e
  let (wtId, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let metaVal ← match ← ensurePolicyMeta cfg rt pol with
    | .ok m => pure m
    | .error e => return .error e
  let headSha := currentHeadOfRun br
  let isFormatOnly := pol.commands.lint.isNone && pol.commands.format == some cmdStr
  if let some fmtCmd := pol.commands.format then
    let fmtRec ← match ← runTrustedRepoCommand cfg metaVal.resourceHints wtDir .lint "format" fmtCmd with
      | .ok r => pure r
      | .error e => return .error e
    let (fmtHead, clFmt) ← match ← probeWorktreeHeadAndCleanliness cfg wtDir with
      | .ok v => pure v
      | .error e => return .error e
    if fmtHead != headSha then
      return .error (.invalidConfig
        s!"trusted commands.format moved worktree HEAD from {headSha.value} to {fmtHead.value}")
    if fmtRec.timedOut || fmtRec.exitCode != 0 then
      if clFmt != .clean then
        return .error (.invalidConfig s!"failed commands.format left worktree unclean: {reprStr clFmt}")
      let neut ← match resolveStepNeutralization pol .readOnlyLint wtId with
        | .ok n => pure n
        | .error e => return .error (.domainRejection e)
      return ← execReadOnlyLintAgent cfg rt state
        ⟨runId, .readOnlyLint, neut, headSha, changeIntentsOf br, false⟩ [fmtRec] none [] true
    if clFmt != .clean then
      let (newHead, clAfter, mods) ← match ← commitWorktreeChanges cfg wtDir headSha cfg.formatterActor "style(vandv): mechanical format normalization" with
        | .ok v => pure v
        | .error e => return .error e
      if clAfter != .clean then
        return .error (.invalidConfig s!"mechanical format commit left worktree unclean: {reprStr clAfter}")
      if newHead == headSha then
        return .error (.invalidConfig "mechanical format modified worktree without advancing commit head")
      return .ok (.pass1AutoEditReported runId .lint .deterministicMechanicalFormat
        newHead mods (some cfg.formatterActor) none)
  if isFormatOnly then
    return .ok (.cleanStepCompleted runId .lint headSha)
  let lintRec ← match ← runTrustedRepoCommand cfg metaVal.resourceHints wtDir .lint "lint" cmdStr with
    | .ok r => pure r
    | .error e => return .error e
  let (lintHead, clAfterLint) ← match ← probeWorktreeHeadAndCleanliness cfg wtDir with
    | .ok v => pure v
    | .error e => return .error e
  if lintHead != headSha then
    return .error (.invalidConfig
      s!"trusted commands.lint moved worktree HEAD from {headSha.value} to {lintHead.value}")
  if lintRec.timedOut && clAfterLint != .clean then
    return .error (.invalidConfig s!"timed-out commands.lint left worktree unclean: {reprStr clAfterLint}")
  if !lintRec.timedOut && lintRec.exitCode == 0 && clAfterLint == .clean then
    return .ok (.cleanStepCompleted runId .lint headSha)
  let (effHead, modPaths) ←
    if clAfterLint != .clean then
      match ← commitWorktreeChanges cfg wtDir headSha cfg.lintEditorActor "fix(vandv): pass-1 lint repair" with
      | .error e => return .error e
      | .ok (nh, clAfterCommit, ms) =>
        if clAfterCommit != .clean then
          return .error (.invalidConfig s!"pass-1 lint repair commit left worktree unclean: {reprStr clAfterCommit}")
        if nh == headSha then
          return .error (.invalidConfig "pass-1 lint modified worktree without advancing commit head")
        pure (nh, ms)
    else
      pure (headSha, [])
  let neut ← match resolveStepNeutralization pol .readOnlyLint wtId with
    | .ok n => pure n
    | .error e => return .error (.domainRejection e)
  execReadOnlyLintAgent cfg rt state
    ⟨runId, .readOnlyLint, neut, effHead, changeIntentsOf br, false⟩ [lintRec] (some effHead) modPaths true

def execReadOnlyRca
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (spec : AgentInvocationSpec) : IO (Except DriverError InputEvent) := do
  let (br, pol) ← match requireRunAndPolicy state spec.runId with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let req : Agent.ReadOnlyTurnRequest :=
    { turnKind := .readOnlyRca
      disableProjectSettings := pol.disableProjectSettings
      targetWorktreePath := wtDir
      prompt := buildRcaPrompt spec br.defects state.ledger.sm1 (some cfg.fixerActor)
      timeoutMs := cfg.agentTimeoutMs
      tempRootOverride := cfg.tempRootOverride }
  match Agent.validatePolicyReadOnlyRequest .readOnlyRca pol req with
  | .error e => return .error (.agentError e)
  | .ok () =>
    let decode := decodeRcaProposalsJson state br cfg.checkerActor cfg.fixerActor
    match ← Agent.invokeReadOnlyDecoded cfg.harness req decode with
    | .error e => return .error (.agentError e)
    | .ok decoded => return .ok (.submitClosureProposals spec.runId decoded.report)

def execPollForgeCI
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (runId : RunId)
    (prRef : PullRequestRef)
    (headSha : CommitSha) : IO (Except DriverError InputEvent) := do
  let (_, pol) ← match requireRunAndPolicy state runId with
    | .ok v => pure v
    | .error e => return .error e
  let prevPolls ← rt.ciPollCountRef.modifyGet fun n => (n, n + 1)
  if prevPolls > 0 && cfg.ciPollIntervalMs > 0 then
    cfg.sleepMs cfg.ciPollIntervalMs
  match ← cfg.host.pollCheckRuns pol prRef headSha with
  | .error e => return .error (.hostError e)
  | .ok ciOutcome => return .ok (.forgeCIReported runId ciOutcome)

def runHookIfSet
    (hook? : Option (KernelState → EffectCommand → IO (Except DriverError Unit)))
    (state : KernelState)
    (cmd : EffectCommand) : IO (Except DriverError Unit) :=
  match hook? with
  | none => pure (.ok ())
  | some hook => hook state cmd

def executeSingleCommand
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (runId : RunId)
    (cmd : EffectCommand)
    (verifyCmdRecords : List CommandExecRecord)
    (unexpectedTestsDetected : Bool) : IO (Except DriverError InputEvent) := do
  match ← runHookIfSet cfg.beforeExecuteEffect state cmd with
  | .error e => return .error e
  | .ok () =>
    let _ ← rt.commandsExecutedRef.modify (· + 1)
    let evRes ←
      match cmd with
      | .loadTrustedPolicy repo defaultBranch =>
        match requirePendingKey state runId with
        | .error e => pure (.error e)
        | .ok key => execLoadTrustedPolicy cfg rt key repo defaultBranch
      | .prepareWorktree rid repo branch submittedHead =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execPrepareWorktree cfg rt state key rid repo branch submittedHead
      | .prepareResweepWorktree rid _ branch parkedHead newHead =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execPrepareResweepWorktree cfg rt state key rid branch parkedHead newHead
      | .runTrustedCommand rid .rebase cmdStr =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execSweepRebase cfg rt state key rid cmdStr
      | .runTrustedCommand rid .lint cmdStr =>
        execLintTrustedCommand cfg rt state rid cmdStr
      | .runTrustedCommand _ .review _ | .runTrustedCommand _ .document _ | .runTrustedCommand _ .verify _ =>
        pure (.error (.invalidConfig "unexpected standalone runTrustedCommand outside verify batch"))
      | .invokeNeutralizedAgent spec =>
        match spec.turnKind with
        | .readOnlyReview => execReadOnlyReview cfg rt state spec
        | .readOnlyDocument => execReadOnlyDocument cfg rt state spec
        | .readOnlyVerify => execReadOnlyVerify cfg rt state spec verifyCmdRecords unexpectedTestsDetected
        | .readOnlyLint => execReadOnlyLintAgent cfg rt state spec []
        | .readOnlyRca => execReadOnlyRca cfg rt state spec
        | .fixerRepair step fixerActor =>
          match requirePendingKey state spec.runId with
          | .error e => pure (.error e)
          | .ok key => execFixerRepair cfg rt state key spec step fixerActor
      | .verifyUpstreamCommit rid _ _ landedCommit targetHead =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execVerifyUpstreamCommit cfg rt state key rid landedCommit targetHead
      | .preparePublishFacts rid _ branch headSha =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execPreparePublishFacts cfg rt state key rid branch headSha
      | .writePrePushAttestation rid prRef proposedHead =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execWritePrePushAttestation cfg state key rid prRef proposedHead
      | .pushWithSafety rid witness =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execPushWithSafety cfg rt state key rid witness
      | .publishPullRequest rid branch effectiveBase headSha closingRefs =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execPublishPullRequest cfg rt state key rid branch effectiveBase headSha closingRefs
      | .pollForgeCI rid prRef headSha =>
        execPollForgeCI cfg rt state rid prRef headSha
      | .cleanupWorktree rid wtId =>
        match requirePendingKey state rid with
        | .error e => pure (.error e)
        | .ok key => execCleanupWorktree cfg rt key wtId
    match evRes with
    | .error e => return .error e
    | .ok ev =>
      match ← runHookIfSet cfg.afterExecuteEffect state cmd with
      | .error e => return .error e
      | .ok () => return .ok ev

def executeCommandBatchLoop
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (runId : RunId)
    (verifyRecs : List CommandExecRecord)
    (unexpectedTests : Bool) : List EffectCommand → IO (Except DriverError InputEvent)
  | [] => pure (.error (.invalidConfig "empty effect command batch"))
  | [cmd] =>
    executeSingleCommand cfg rt state runId cmd verifyRecs unexpectedTests
  | .runTrustedCommand rid .verify cmdStr :: rest => do
    match ← runHookIfSet cfg.beforeExecuteEffect state (.runTrustedCommand rid .verify cmdStr) with
    | .error e => return .error e
    | .ok () =>
      let _ ← rt.commandsExecutedRef.modify (· + 1)
      let (br, pol) ← match requireRunAndPolicy state rid with
        | .ok v => pure v
        | .error e => return .error e
      let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
        | .ok v => pure v
        | .error e => return .error e
      let metaVal ← match ← ensurePolicyMeta cfg rt pol with
        | .ok m => pure m
        | .error e => return .error e
      let (isListCmd, timeoutOpt) :=
        match pol.testsAsEvidence with
        | .forbid (some lc) toSec? =>
          if lc == cmdStr then (true, toSec?.map (· * 1000)) else (false, none)
        | _ => (false, none)
      let stepLabel := if isListCmd then "verify_list" else "verify"
      let rec ← match ← runTrustedRepoCommand cfg metaVal.resourceHints wtDir .verify stepLabel cmdStr timeoutOpt with
        | .ok r => pure r
        | .error e => return .error e
      let expectedHead := currentHeadOfRun br
      let (afterHead, clAfter) ← match ← probeWorktreeHeadAndCleanliness cfg wtDir with
        | .ok v => pure v
        | .error e => return .error e
      if afterHead != expectedHead then
        return .error (.invalidConfig
          s!"trusted {stepLabel} command moved worktree HEAD from {expectedHead.value} to {afterHead.value}")
      if clAfter != .clean then
        return .error (.invalidConfig
          s!"trusted {stepLabel} command left worktree unclean: {reprStr clAfter}")
      match ← runHookIfSet cfg.afterExecuteEffect state (.runTrustedCommand rid .verify cmdStr) with
      | .error e => return .error e
      | .ok () =>
        let foundTests :=
          unexpectedTests || (isListCmd && (rec.timedOut || rec.exitCode != 0 || !(trimStr rec.stdoutSummary).isEmpty))
        executeCommandBatchLoop cfg rt state runId (verifyRecs ++ [rec]) foundTests rest
  | _ :: _ :: _ =>
    pure (.error (.invalidConfig "unexpected multi-command batch outside verify command sequence"))

private def probeRebaseForRecovery
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (rid : RunId) : IO (Except DriverError ObservedExternalFact) := do
  let (br, pol) ← match requireRunAndPolicy state rid with
    | .ok v => pure v
    | .error e => return .error e
  match activeWorktreeId? br with
  | none => return .ok .worktreeMissing
  | some wtId =>
    let rawWtDir := worktreeDirForId rt.paths wtId
    match ← verifyConfinedWorktreeDir cfg rt.paths rawWtDir false with
    | .error e => return .error e
    | .ok none => return .ok .worktreeMissing
    | .ok (some wtDir) =>
      let curHead ← match ← Git.revParseCommit cfg.gitConfig wtDir "HEAD" with
        | .ok h => pure h
        | .error e => return .error (.gitError e)
      let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig wtDir with
        | .ok c => pure c
        | .error e => return .error (.gitError e)
      let baseHead := currentHeadOfRun br
      let remoteUrl ← match ← resolveEffectiveRemote cfg with
        | .ok u => pure u
        | .error e => return .error e
      let baseBranch := pol.prBaseBranchOverride.getD pol.trustedDefaultBranch
      let targetBase ← match ← Git.fetchTrustedDefaultBranch cfg.gitConfig wtDir remoteUrl baseBranch cfg.transports with
        | .ok sha => pure sha
        | .error e => return .error (.gitError e)
      match ← syncBareMirrorBaseRefsLocked cfg rt pol.repo baseBranch targetBase pol.prBaseBranchOverride.isNone with
      | .error e => return .error e
      | .ok () => pure ()
      rt.effectiveBaseShaRef.set (some targetBase)
      let baseAnc ← match ← Git.isAncestor cfg.gitConfig wtDir targetBase curHead with
        | .ok b => pure b
        | .error _ => pure false
      let custodyOk ← match ← checkRebaseCustodyPreserved cfg.gitConfig wtDir baseHead curHead with
        | .ok b => pure b
        | .error _ => pure false
      let mods ← match ← diffNamesBetween cfg.gitConfig wtDir baseHead curHead with
        | .ok ms => pure ms
        | .error e => return .error e
      return .ok (.rebaseObserved curHead cl baseAnc custodyOk mods)

private def probeRepairForRecovery
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (spec : AgentInvocationSpec) : IO (Except DriverError ObservedExternalFact) := do
  let br ← match findBranchRunByRunId? state spec.runId with
    | some b => pure b
    | none => return .error (.missingRunState spec.runId)
  let fixerOpt := match spec.turnKind with | .fixerRepair _ fx => some fx | _ => none
  match activeWorktreeId? br with
  | none => return .ok .worktreeMissing
  | some wtId =>
    let rawWtDir := worktreeDirForId rt.paths wtId
    match ← verifyConfinedWorktreeDir cfg rt.paths rawWtDir false with
    | .error e => return .error e
    | .ok none => return .ok .worktreeMissing
    | .ok (some wtDir) =>
      let curHead ← match ← Git.revParseCommit cfg.gitConfig wtDir "HEAD" with
        | .ok h => pure h
        | .error e => return .error (.gitError e)
      let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig wtDir with
        | .ok c => pure c
        | .error e => return .error (.gitError e)
      let mods ← match ← diffNamesBetween cfg.gitConfig wtDir spec.headSha curHead with
        | .ok ms => pure ms
        | .error e => return .error e
      return .ok (.repairCommitObserved curHead cl fixerOpt mods)

private def probePublishFactsForRecovery
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (rid : RunId)
    (branch : BranchRef)
    (headSha : CommitSha) : IO (Except DriverError ObservedExternalFact) := do
  let (br, _) ← match requireRunAndPolicy state rid with
    | .ok v => pure v
    | .error e => return .error e
  let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
    | .ok v => pure v
    | .error e => return .error e
  let remoteUrl ← match ← resolveEffectiveRemote cfg with
    | .ok u => pure u
    | .error e => return .error e
  let archiveRef ← match Custody.mkArchiveRef branch "pre-push" headSha with
    | .ok r => pure r
    | .error e => return .error (.custodyError e)
  match ← Custody.ensureArchiveRef cfg.gitConfig wtDir archiveRef headSha with
  | .error e => return .error (.custodyError e)
  | .ok () =>
    let probeRes ← match ← Custody.probeAndDecodePrePushSafetyPlan cfg.gitConfig wtDir remoteUrl branch headSha br.submittedHead none archiveRef cfg.transports br.resweepSubmittedHeads with
      | .ok p => pure p
      | .error e => return .error (.custodyError e)
    let livePr ← match ← cfg.host.findPullRequestByBranch branch with
      | .ok p => pure p
      | .error e => return .error (.hostError e)
    return .ok (.publishFactsObserved probeRes.plan livePr)

def probePendingEffectForRecovery
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (state : KernelState)
    (pending : PendingEffect) : IO (Except DriverError ObservedExternalFact) := do
  let runId := pending.idempotencyKey.runId
  match pending.command with
  | .loadTrustedPolicy repo defaultBranch =>
    match ← ensureBareGateRepo cfg rt.paths with
    | .error e => return .error e
    | .ok () =>
      let remoteUrl ← match ← resolveEffectiveRemote cfg with
        | .ok u => pure u
        | .error e => return .error e
      match ← Git.loadTrustedRepoConfig cfg.gitConfig rt.paths.bareGateDir repo remoteUrl defaultBranch cfg.transports with
      | .error e => return .error (.gitError e)
      | .ok loaded =>
        match ← syncBareMirrorBaseRefsLocked cfg rt repo defaultBranch loaded.trustedCommitSha true with
        | .error e => return .error e
        | .ok () => return .ok (.policyObserved loaded.decoded.policy)
  | .prepareWorktree _ repo _ _ =>
    let wtName ← match worktreeNameForRun repo runId with
      | .ok w => pure w
      | .error e => return .error e
    let rawWtDir := worktreeDirForId rt.paths wtName
    match ← verifyConfinedWorktreeDir cfg rt.paths rawWtDir true with
    | .error e => return .error e
    | .ok none => return .ok .worktreeMissing
    | .ok (some wtDir) =>
      let headSha ← match ← Git.revParseCommit cfg.gitConfig wtDir "HEAD" with
        | .ok h => pure h
        | .error e => return .error (.gitError e)
      let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig wtDir with
        | .ok c => pure c
        | .error e => return .error (.gitError e)
      return .ok (.worktreeObserved wtName headSha cl)
  | .prepareResweepWorktree rid _ _ parkedHead _ =>
    let br ← match findBranchRunByRunId? state rid with
      | some b => pure b
      | none => return .error (.missingRunState rid)
    match activeWorktreeId? br with
    | none => return .ok .worktreeMissing
    | some wtId =>
      let rawWtDir := worktreeDirForId rt.paths wtId
      match ← verifyConfinedWorktreeDir cfg rt.paths rawWtDir false with
      | .error e => return .error e
      | .ok none => return .ok .worktreeMissing
      | .ok (some wtDir) =>
        let curHead ← match ← Git.revParseCommit cfg.gitConfig wtDir "HEAD" with
          | .ok h => pure h
          | .error e => return .error (.gitError e)
        let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig wtDir with
          | .ok c => pure c
          | .error e => return .error (.gitError e)
        let mods ←
          if cl != .clean then
            pure []
          else
            match ← diffNamesBetween cfg.gitConfig wtDir parkedHead curHead with
            | .ok ms => pure ms
            | .error e => return .error e
        return .ok (.resweepWorktreeObserved curHead cl mods)
  | .runTrustedCommand rid .rebase _ => probeRebaseForRecovery cfg rt state rid
  | .invokeNeutralizedAgent spec => probeRepairForRecovery cfg rt state spec
  | .verifyUpstreamCommit rid _ _ landedCommit targetHead =>
    let br ← match findBranchRunByRunId? state rid with
      | some b => pure b
      | none => return .error (.missingRunState rid)
    let probeDir ← match ← resolveConfinedUpstreamProbeDir cfg rt.paths br with
      | .ok d => pure d
      | .error e => return .error e
    match ← Git.verifyUpstreamCommit cfg.gitConfig probeDir landedCommit targetHead with
    | .error e => return .error (.gitError e)
    | .ok probe => return .ok (.upstreamCommitObserved probe.landedCommit probe.commitExists probe.isAncestorOrPinned)
  | .preparePublishFacts rid _ branch headSha => probePublishFactsForRecovery cfg rt state rid branch headSha
  | .writePrePushAttestation rid prRef proposedHead =>
    let (_, pol) ← match requireRunAndPolicy state rid with
      | .ok v => pure v
      | .error e => return .error e
    match ← Host.verifyPrePushAttestation cfg.host prRef proposedHead (some pol.digest) with
    | .ok parsed => return .ok (.prePushAttestationObserved prRef parsed.headSha)
    | .error _ => return .ok .prePushAttestationMissing
  | .pushWithSafety rid _ =>
    let (br, _) ← match requireRunAndPolicy state rid with
      | .ok v => pure v
      | .error e => return .error e
    let (_, wtDir) ← match ← requireConfinedActiveWorktree cfg rt.paths br with
      | .ok v => pure v
      | .error e => return .error e
    let remoteUrl ← match ← resolveEffectiveRemote cfg with
      | .ok u => pure u
      | .error e => return .error e
    let fullRef := "refs/heads/" ++ br.branch.branch
    match ← Git.lsRemoteExact cfg.gitConfig wtDir remoteUrl fullRef cfg.transports with
    | .error e => return .error (.gitError e)
    | .ok remoteHead? => return .ok (.remoteRefObserved remoteHead?)
  | .publishPullRequest rid branch _ headSha closingRefs =>
    let (_, pol) ← match requireRunAndPolicy state rid with
      | .ok v => pure v
      | .error e => return .error e
    match ← cfg.host.findPullRequestByBranch branch with
    | .error e => return .error (.hostError e)
    | .ok none => return .ok .pullRequestMissing
    | .ok (some existing) =>
      let exp : Host.ReconcileExpectation :=
        { prRef := existing.prRef
          expectedHeadSha := headSha
          expectedPolicyDigest := some pol.digest
          requiredClosingRefs := closingRefs
          repoSlug := cfg.repoSlug }
      match ← Host.observePullRequest cfg.host exp with
      | .error e => return .error (.hostError e)
      | .ok report => return .ok report.toObservedExternalFact
  | .cleanupWorktree rid wtId =>
    let rawWtDir := worktreeDirForId rt.paths wtId
    match ← verifyConfinedWorktreeDir cfg rt.paths rawWtDir false with
    | .error e => return .error e
    | .ok none => return .ok .worktreeMissing
    | .ok (some wtDir) =>
      match ← Git.revParseCommit cfg.gitConfig wtDir "HEAD" with
      | .ok headSha =>
        let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig wtDir with
          | .ok c => pure c
          | .error _ => pure .unreadableStatus
        return .ok (.worktreeObserved wtId headSha cl)
      | .error _ =>
        let br ← match findBranchRunByRunId? state rid with
          | some b => pure b
          | none => return .error (.missingRunState rid)
        return .ok (.worktreeObserved wtId (currentHeadOfRun br) .unreadableStatus)
  | .runTrustedCommand _ _ _ | .pollForgeCI _ _ _ =>
    return .error (.invalidConfig "non-write-ahead command cannot be reconciled as pending effect")

end VandVShell.Driver
