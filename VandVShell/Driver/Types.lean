module

public import VandVShell.Admit
public import VandVShell.Agent
public import VandVShell.Custody
public import VandVShell.Host
public import VandVShell.Locks

open VandVCore

public section

namespace VandVShell.Driver

inductive DriverError where
  | decodeError (err : DecodeError)
  | domainRejection (err : DomainRejection)
  | storeError (err : Store.StoreError)
  | lockError (err : Locks.LockError)
  | gitError (err : Git.GitError)
  | custodyError (err : Custody.CustodyError)
  | hostError (err : Host.HostError)
  | agentError (err : Agent.AgentError)
  | authError (err : Auth.AuthError)
  | admitError (err : Admit.AdmitError)
  | posixError (op : String) (err : Posix.PosixError)
  | missingRunState (runId : RunId)
  | missingPolicy (runId : RunId)
  | missingWorktree (runId : RunId)
  | missingPendingEffect (runId : RunId)
  | stepLimitExceeded (limit : Nat)
  | invalidConfig (detail : String)
  | faultInjected (detail : String)
  | ioError (op : String) (detail : String)

namespace DriverError

def describe : DriverError → String
  | .decodeError e => s!"decodeError({reprStr e})"
  | .domainRejection e => s!"domainRejection({reprStr e})"
  | .storeError e => s!"storeError({reprStr e})"
  | .lockError e => s!"lockError({reprStr e})"
  | .gitError e => s!"gitError({reprStr e})"
  | .custodyError e => s!"custodyError({reprStr e})"
  | .hostError e => s!"hostError({e.describe})"
  | .agentError e => s!"agentError({reprStr e})"
  | .authError e => s!"authError({reprStr e})"
  | .admitError e => s!"admitError({e.format})"
  | .posixError op e => s!"posixError({op}: {reprStr e})"
  | .missingRunState rid => s!"missingRunState({rid.value})"
  | .missingPolicy rid => s!"missingPolicy({rid.value})"
  | .missingWorktree rid => s!"missingWorktree({rid.value})"
  | .missingPendingEffect rid => s!"missingPendingEffect({rid.value})"
  | .stepLimitExceeded n => s!"stepLimitExceeded({n})"
  | .invalidConfig d => s!"invalidConfig({d})"
  | .faultInjected d => s!"faultInjected({d})"
  | .ioError op d => s!"ioError({op}: {d})"

instance : Repr DriverError where
  reprPrec e _ := s!"DriverError.{e.describe}"

instance : ToString DriverError where
  toString := describe

end DriverError

structure CommandExecRecord where
  step : CheckStep
  command : String
  exitCode : Int32
  timedOut : Bool
  admitted : Bool
  stdoutSummary : String
  stderrSummary : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure VerifyEvidenceSnapshot where
  headSha : CommitSha
  report : VerifyStepReport
  cmdRecords : List CommandExecRecord
  deriving DecidableEq

structure PolicyRuntimeMeta where
  digest : PolicyDigest
  trustedCommitSha : CommitSha
  resourceHints : ShellResourceHints
  verifyInstructions : Option String
  documentInstructions : Option String
  prTemplateContent : Option String
  deriving DecidableEq

structure RepoTreeIndex where
  regularBlobs : List String
  canonicalPaths : List String
  deriving @[expose] DecidableEq, @[expose] Repr

namespace RepoTreeIndex

def hasRegularBlob (idx : RepoTreeIndex) (raw : String) : Bool :=
  let t := trimStr raw
  isValidRepoBlobPath t && idx.regularBlobs.contains t

def pathExists (idx : RepoTreeIndex) (raw : String) : Bool :=
  match canonicalizeRepoScopePath raw with
  | .ok canon => idx.canonicalPaths.contains canon
  | .error _ => false

end RepoTreeIndex

structure DriverConfig where
  vandvHome : String
  dbRelName : String := Store.defaultDbFileName
  sourceRepoDir : String
  remote : String := "origin"
  repoSlug : String
  transports : List Git.TrustedTransport := [.https]
  gitConfig : Git.GitExecConfig := {}
  storeConfig : Store.StoreConfig := {}
  admitConfig : Admit.AdmitConfig
  authConfig : Auth.OwnerAuthConfig := {}
  authProbe : Option (IO Auth.OwnerAuthEvidence) := none
  harness : Agent.Harness
  host : VandVShell.Host
  checkerActor : ActorId
  fixerActor : ActorId
  docEditorActor : ActorId
  lintEditorActor : ActorId
  formatterActor : ActorId
  callerPublishIntent : Bool := true
  prTitleOverride : Option String := none
  prSummaryOverride : Option String := none
  ciPollIntervalMs : Nat := 15000
  repoCommandTimeoutMs : Nat := 1800000
  agentTimeoutMs : UInt64 := 1800000
  maxDriverSteps : Nat := 512
  tempRootOverride : Option String := none
  nowMs : IO Nat := IO.monoMsNow
  sleepMs : Nat → IO Unit := fun ms => IO.sleep (Admit.clampSleepMs ms)
  beforeExecuteEffect : Option (KernelState → EffectCommand → IO (Except DriverError Unit)) := none
  afterExecuteEffect : Option (KernelState → EffectCommand → IO (Except DriverError Unit)) := none

structure DriverPaths where
  vandvHome : String
  reposDir : String
  bareGateDir : String
  worktreesRootDir : String
  worktreeParentDir : String
  deriving @[expose] DecidableEq, @[expose] Repr

def stripTrailingSlashesDriver (p : String) : String :=
  let rev := p.toList.reverse.dropWhile (· == '/')
  if rev.isEmpty then if p.startsWith "/" then "/" else "" else String.ofList rev.reverse

def joinDriverPath (base rel : String) : String :=
  let b := stripTrailingSlashesDriver base
  if b == "/" then "/" ++ rel
  else if b.isEmpty then rel
  else b ++ "/" ++ rel

def resolveDriverPaths (vandvHome : String) (repo : RepoId) : Except DriverError DriverPaths := do
  if vandvHome.isEmpty || vandvHome.toList.contains (Char.ofNat 0) then
    throw (.invalidConfig "vandvHome must be non-empty without NUL bytes")
  let repoKey ← match Locks.repoLockKey repo with
    | .ok k => .ok k
    | .error e => .error (.lockError e)
  let cleanHome := stripTrailingSlashesDriver vandvHome
  let reposDir := joinDriverPath cleanHome "repos"
  let worktreesRootDir := joinDriverPath cleanHome "worktrees"
  .ok
    { vandvHome := cleanHome
      reposDir := reposDir
      bareGateDir := joinDriverPath reposDir (repoKey ++ ".git")
      worktreesRootDir := worktreesRootDir
      worktreeParentDir := joinDriverPath worktreesRootDir repoKey }

def worktreeNameForRun (repo : RepoId) (runId : RunId) : Except DriverError String := do
  let runKey ← match Locks.runLockKey repo runId with
    | .ok k => .ok k
    | .error e => .error (.lockError e)
  .ok ("wt-" ++ runKey)

def worktreeDirForId (paths : DriverPaths) (wtId : String) : String :=
  joinDriverPath paths.worktreeParentDir wtId

structure DriverRuntime where
  paths : DriverPaths
  policyMetaRef : IO.Ref (Option PolicyRuntimeMeta)
  effectiveBaseShaRef : IO.Ref (Option CommitSha)
  lastVerifyEvidenceRef : IO.Ref (Option VerifyEvidenceSnapshot)
  commandsExecutedRef : IO.Ref Nat
  ciPollCountRef : IO.Ref Nat

def mkDriverRuntime (paths : DriverPaths) : IO DriverRuntime := do
  let policyMetaRef ← IO.mkRef none
  let effectiveBaseShaRef ← IO.mkRef none
  let lastVerifyEvidenceRef ← IO.mkRef none
  let commandsExecutedRef ← IO.mkRef 0
  let ciPollCountRef ← IO.mkRef 0
  return { paths, policyMetaRef, effectiveBaseShaRef, lastVerifyEvidenceRef, commandsExecutedRef, ciPollCountRef }

structure DriverResult where
  runId : RunId
  finalSeqNo : Nat
  status : RunStatusView
  receipt : AuditReceiptView
  worktreeDir : Option String
  commandsExecuted : Nat
  deriving DecidableEq

inductive OwnerCommandPayload where
  | approveCleanNoSurface
  | approveScopedShippedException (defectId : DefectId) (rationale : NonVacuousRationale)
  | acceptSystemicRisk (source : DefectSource) (rationale : NonVacuousRationale)
  | reopenAcceptedRisk (source : DefectSource) (rationale : NonVacuousRationale)
  | certifyOwnerElimination (source : DefectSource) (forms : NonEmptyList EliminationForm)
      (landedCommit : CommitSha) (churnAck : Option NonVacuousRationale)
  | directRepair (step : CheckStep) (fixerActor : ActorId) (churnAck : Option NonVacuousRationale)
  | resumeAfterExternalFix (fixerActor : ActorId) (churnAck : Option NonVacuousRationale)
  | retryParkedStep
  | retryCleanup
  | overrideBlockingCI (rationale : NonVacuousRationale)
  | approveProtectedPathModification (rationale : NonVacuousRationale)
  | abortRun (reason : String)
  deriving DecidableEq

structure OwnerCommandRequest where
  actor : ActorId
  principal : Principal
  payload : OwnerCommandPayload
  deriving DecidableEq

end VandVShell.Driver
