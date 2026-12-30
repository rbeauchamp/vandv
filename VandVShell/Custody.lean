module

public import VandVShell.Git

public section

namespace VandVShell.Custody

inductive CustodyError where
  | gitError (err : Git.GitError)
  | decodeError (err : VandVCore.DecodeError)
  | archiveConflict (archiveRef : String) (existingOid : String) (wantOid : String)
  | invalidArchiveSegment (segment : String)
  | custodyStateRejected (detail : String)
  | branchMismatch (expected : String) (actual : String)
  | unprovenDivergence (localHead : VandVCore.CommitSha) (pipelineHead : VandVCore.CommitSha)
  | unpublishedHeadRefused (localHead : VandVCore.CommitSha) (observedRemote : Option VandVCore.CommitSha)
  | postPushVerificationFailed (expected : VandVCore.CommitSha) (observed : Option VandVCore.CommitSha)
  deriving DecidableEq

namespace CustodyError

instance : Repr CustodyError where
  reprPrec
    | .gitError e, _ => s!"CustodyError.gitError({repr e})"
    | .decodeError e, _ => s!"CustodyError.decodeError({repr e})"
    | .archiveConflict r ex w, _ => s!"CustodyError.archiveConflict({repr r}, existing={repr ex}, want={repr w})"
    | .invalidArchiveSegment s, _ => s!"CustodyError.invalidArchiveSegment({repr s})"
    | .custodyStateRejected d, _ => s!"CustodyError.custodyStateRejected({repr d})"
    | .branchMismatch e a, _ => s!"CustodyError.branchMismatch(expected={repr e}, actual={repr a})"
    | .unprovenDivergence l p, _ => s!"CustodyError.unprovenDivergence(local={repr l}, pipeline={repr p})"
    | .unpublishedHeadRefused l o, _ => s!"CustodyError.unpublishedHeadRefused(local={repr l}, remote={repr o})"
    | .postPushVerificationFailed e o, _ => s!"CustodyError.postPushVerificationFailed(expected={repr e}, observed={repr o})"

end CustodyError

structure ContainmentProbeResult where
  expectedRemoteHead : Option VandVCore.CommitSha
  rawFacts : VandVCore.RawPrePushSafetyFacts
  plan : VandVCore.PrePushSafetyPlan
  deriving DecidableEq

structure PreEntryContainmentProbeResult where
  branch : VandVCore.BranchRef
  submittedHead : VandVCore.CommitSha
  remoteHead : Option VandVCore.CommitSha
  targetDefaultBaseSha : Option VandVCore.CommitSha
  rawFacts : VandVCore.RawPreEntryContainmentFacts
  verdict : VandVCore.PreEntryContainmentVerdict
  deriving DecidableEq

inductive GuardedPushOutcome where
  | pushed (pushedHead : VandVCore.CommitSha) (archiveRef : String)
  | casConflict (observedRemoteHead : Option VandVCore.CommitSha)
      (custody : VandVCore.WorktreeCustodyState)
      (effectOutcome? : Option VandVCore.EffectOutcome)
  deriving DecidableEq

inductive SyncRecoveryMode where
  | recover
  | keepLocal
  | adoptPublished
  deriving @[expose] DecidableEq, @[expose] Repr

structure SyncRecoveryOutcome where
  mode : SyncRecoveryMode
  changed : Bool
  resultingCustody : VandVCore.WorktreeCustodyState
  localArchiveRef : Option String
  deriving DecidableEq

@[expose] def isSafeArchiveSegment (seg : String) : Bool :=
  VandVCore.isStrictToken seg VandVCore.maxIdentifierBytes &&
    seg != "." &&
    seg != ".." &&
    !seg.startsWith "." &&
    !seg.endsWith "." &&
    !seg.endsWith ".lock" &&
    (seg.splitOn "..").length == 1 &&
    (seg.splitOn "@{").length == 1 &&
    !seg.toList.contains '/' &&
    !seg.toList.contains '\\' &&
    !seg.toList.contains '~' &&
    !seg.toList.contains '^' &&
    !seg.toList.contains ':' &&
    !seg.toList.contains '?' &&
    !seg.toList.contains '*' &&
    !seg.toList.contains '['

@[expose] def mkArchiveRef
    (branch : VandVCore.BranchRef)
    (scopeSegment : String)
    (head : VandVCore.CommitSha) : Except CustodyError String :=
  let branchSegs := branch.branch.splitOn "/"
  if branchSegs.isEmpty || branchSegs.any (fun s => !isSafeArchiveSegment s) then
    .error (.invalidArchiveSegment branch.branch)
  else if !isSafeArchiveSegment scopeSegment then
    .error (.invalidArchiveSegment scopeSegment)
  else
    let ref := s!"{VandVCore.archiveRefPrefix}{branch.branch}/{scopeSegment}/{head.value}"
    if VandVCore.isValidArchiveRef ref && Git.isValidRefName ref then
      .ok ref
    else
      .error (.invalidArchiveSegment ref)

def probeBranchRelation
    (cfg : Git.GitExecConfig)
    (repoDir : String)
    (localHead targetHead : VandVCore.CommitSha) : IO VandVCore.BranchRelation := do
  if localHead == targetHead then
    return .equal
  match ← Git.isAncestor cfg repoDir localHead targetHead with
  | .error _ => return .unknown
  | .ok localIsAnc =>
    match ← Git.isAncestor cfg repoDir targetHead localHead with
    | .error _ => return .unknown
    | .ok targetIsAnc =>
      if localIsAnc && !targetIsAnc then return .behind
      else if !localIsAnc && targetIsAnc then return .ahead
      else if !localIsAnc && !targetIsAnc then return .diverged
      else return .equal

def ensureArchiveRef
    (cfg : Git.GitExecConfig)
    (repoDir : String)
    (archiveRef : String)
    (targetHead : VandVCore.CommitSha) : IO (Except CustodyError Unit) := do
  if !VandVCore.isValidArchiveRef archiveRef || !Git.isValidRefName archiveRef then
    return .error (.invalidArchiveSegment archiveRef)
  match ← Git.commitObjectExists cfg repoDir targetHead with
  | .error e => return .error (.gitError e)
  | .ok false => return .error (.custodyStateRejected s!"target commit {targetHead.value} missing in repository")
  | .ok true =>
    match ← Git.directRefTarget cfg repoDir archiveRef with
    | .error e => return .error (.gitError e)
    | .ok none =>
      match ← Git.updateRefCas cfg repoDir archiveRef targetHead none with
      | .ok () => return .ok ()
      | .error e => return .error (.gitError e)
    | .ok (some existing) =>
      if existing == targetHead then
        return .ok ()
      else
        return .error (.archiveConflict archiveRef existing.value targetHead.value)

def archiveBeforeRefUpdateAtomic
    (cfg : Git.GitExecConfig)
    (repoDir : String)
    (archiveRef : String)
    (branchRef : String)
    (expectedOldHead : VandVCore.CommitSha)
    (newHead? : Option VandVCore.CommitSha) : IO (Except CustodyError Unit) := do
  if !VandVCore.isValidArchiveRef archiveRef || !Git.isValidRefName archiveRef then
    return .error (.invalidArchiveSegment archiveRef)
  if !branchRef.startsWith "refs/heads/" || !Git.isValidRefName branchRef then
    return .error (.custodyStateRejected s!"refusing non-branch ref mutation: {branchRef}")
  let archiveOp ← match ← Git.directRefTarget cfg repoDir archiveRef with
    | .error e => return .error (.gitError e)
    | .ok none => pure (Git.RefTxnOp.create archiveRef expectedOldHead)
    | .ok (some existing) =>
      if existing == expectedOldHead then
        pure (Git.RefTxnOp.verify archiveRef (some expectedOldHead))
      else
        return .error (.archiveConflict archiveRef existing.value expectedOldHead.value)
  let branchOp :=
    match newHead? with
    | some newHead => Git.RefTxnOp.update branchRef newHead (some expectedOldHead)
    | none => Git.RefTxnOp.delete branchRef expectedOldHead
  match ← Git.applyRefTransactionAtomic cfg repoDir [archiveOp, branchOp] with
  | .ok () => return .ok ()
  | .error e => return .error (.gitError e)

def fetchRemoteCommitForProbe
    (cfg : Git.GitExecConfig)
    (repoDir : String)
    (remote : String)
    (branch : VandVCore.BranchRef)
    (transports : List Git.TrustedTransport) : IO (Except Git.GitError Unit) := do
  let pid ← Posix.getPid
  let ns ← IO.monoNanosNow
  let probeRef := s!"refs/vandv/probe/tmp-{pid}-{ns}/{branch.branch}"
  let refspec := s!"+refs/heads/{branch.branch}:{probeRef}"
  match ← Git.scanRemoteTargetAndResolveAuth cfg repoDir remote transports false with
  | .error e => return .error e
  | .ok authOverlay =>
    match ← Git.runGitOnRepoChecked cfg repoDir #["fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--no-recurse-submodules", "--refmap=", "--", remote, refspec] transports [] none authOverlay with
    | .error e => return .error e
    | .ok _ =>
      match ← Git.directRefTarget cfg repoDir probeRef with
      | .ok (some oid) =>
        let _ ← Git.deleteRefCas cfg repoDir probeRef oid
        return .ok ()
      | _ => return .ok ()

def probeAndDecodePrePushSafetyPlanWithRemote
    (cfg : Git.GitExecConfig)
    (worktreeDir : String)
    (remote : String)
    (branch : VandVCore.BranchRef)
    (proposedHead : VandVCore.CommitSha)
    (submittedHead : VandVCore.CommitSha)
    (lastPushedHead : Option VandVCore.CommitSha)
    (archiveRef : String)
    (transports : List Git.TrustedTransport)
    (extraSubmittedHeads : List VandVCore.CommitSha := []) :
    IO (Except (CustodyError × Option VandVCore.CommitSha) ContainmentProbeResult) := do
  let fullRef := "refs/heads/" ++ branch.branch
  let expectedRemoteHead ← match ← Git.lsRemoteExact cfg worktreeDir remote fullRef transports with
    | .ok r => pure r
    | .error e => return .error (.gitError e, none)
  let rawStatus ← match ← Git.probeRawGitStatus cfg worktreeDir with
    | .ok st => pure st
    | .error e => return .error (.gitError e, expectedRemoteHead)
  let (isAnc, isSameTree) ←
    match expectedRemoteHead with
    | none => pure (true, false)
    | some remoteHead =>
      let hasObj ← match ← Git.commitObjectExists cfg worktreeDir remoteHead with
        | .ok b => pure b
        | .error e => return .error (.gitError e, expectedRemoteHead)
      if !hasObj then
        let _ ← fetchRemoteCommitForProbe cfg worktreeDir remote branch transports
      let anc ← match ← Git.isAncestor cfg worktreeDir remoteHead proposedHead with
        | .ok b => pure b
        | .error _ => pure false
      let sameTree ←
        match ← Git.revParseTree cfg worktreeDir remoteHead, ← Git.revParseTree cfg worktreeDir proposedHead with
        | .ok rt, .ok pt => pure (rt == pt)
        | _, _ => pure false
      pure (anc, sameTree)
  let acceptedSubmittedHeads := submittedHead :: extraSubmittedHeads
  let isExactRunHead :=
    VandVCore.isAcceptedSubmittedOrLastPushedHead proposedHead expectedRemoteHead acceptedSubmittedHeads lastPushedHead
  let rawFacts : VandVCore.RawPrePushSafetyFacts :=
    { proposedHeadSha := proposedHead.value
      expectedRemoteHeadSha := expectedRemoteHead.map (·.value)
      isAncestorOfTarget := isAnc
      hasIdenticalTreePreserved := isSameTree
      isExactSubmittedOrLastPushedHead := isExactRunHead
      archiveRef := archiveRef
      gitStatus := rawStatus }
  match VandVCore.decodePrePushSafetyPlanForRun
      proposedHead expectedRemoteHead acceptedSubmittedHeads lastPushedHead
      isAnc isSameTree archiveRef rawStatus with
  | .error err => return .error (.decodeError err, expectedRemoteHead)
  | .ok plan =>
    return .ok
      { expectedRemoteHead := expectedRemoteHead
        rawFacts := rawFacts
        plan := plan }

def probeAndDecodePrePushSafetyPlan
    (cfg : Git.GitExecConfig)
    (worktreeDir : String)
    (remote : String)
    (branch : VandVCore.BranchRef)
    (proposedHead : VandVCore.CommitSha)
    (submittedHead : VandVCore.CommitSha)
    (lastPushedHead : Option VandVCore.CommitSha)
    (archiveRef : String)
    (transports : List Git.TrustedTransport)
    (extraSubmittedHeads : List VandVCore.CommitSha := []) : IO (Except CustodyError ContainmentProbeResult) := do
  match ← probeAndDecodePrePushSafetyPlanWithRemote cfg worktreeDir remote branch proposedHead submittedHead lastPushedHead archiveRef transports extraSubmittedHeads with
  | .ok res => return .ok res
  | .error (err, _) => return .error err

@[expose] def formatPreEntryDivergenceError
    (remoteName : String)
    (branch : VandVCore.BranchRef)
    (submittedHead : VandVCore.CommitSha)
    (remoteHead : VandVCore.CommitSha) : String :=
  s!"remote branch '{remoteName}/{branch.branch}' has diverged without containment " ++
  s!"(branch={branch.branch}, submitted_head={submittedHead.value}, remote_head={remoteHead.value}); " ++
  s!"refusing gate entry before sweep to prevent unpushable work. " ++
  s!"Recovery options: merge '{remoteName}/{branch.branch}' into '{branch.branch}', " ++
  s!"re-submit on a fresh branch name, or reconcile custody with 'vandv sync'"

private def resolveRemoteUrlForScratchProbe
    (cfg : Git.GitExecConfig)
    (repoDir : String)
    (remote : String) : IO (Except Git.GitError String) := do
  if !Git.isValidRemoteToken remote then
    return .error (.invalidArgument s!"invalid remote: {remote}")
  let layout ← match ← Git.resolveAndScanRepo cfg repoDir with
    | .ok l => pure l
    | .error e => return .error e
  let rawTarget ←
    if remote.startsWith "/" then
      pure remote
    else
      match ← Git.readConfiguredRemoteUrls cfg layout.repoDir s!"remote.{remote}.url" with
      | .error e => return .error e
      | .ok (url :: _) => pure url
      | .ok [] => pure remote
  match Git.classifyLocalRemotePath layout.repoDir rawTarget with
  | .error e => return .error e
  | .ok (some absLocal) => return .ok absLocal
  | .ok none => return .ok rawTarget

def probePreEntryRemoteContainment
    (cfg : Git.GitExecConfig)
    (repoDir : String)
    (remote : String)
    (branch : VandVCore.BranchRef)
    (submittedHead : VandVCore.CommitSha)
    (transports : List Git.TrustedTransport)
    (targetBaseBranch? : Option String := none) :
    IO (Except CustodyError PreEntryContainmentProbeResult) := do
  let fullRef := "refs/heads/" ++ branch.branch
  let remoteHead? ← match ← Git.lsRemoteExact cfg repoDir remote fullRef transports with
    | .ok r => pure r
    | .error e => return .error (.gitError e)
  match remoteHead? with
  | none =>
    let rawFacts : VandVCore.RawPreEntryContainmentFacts :=
      { submittedHeadSha := submittedHead.value
        remoteHeadSha := none
        remoteIsAncestorOfSubmitted := false
        remoteIsAncestorOfDefaultBase := false
        hasIdenticalTree := false }
    match VandVCore.decodePreEntryContainment rawFacts with
    | .error err => return .error (.decodeError err)
    | .ok verdict =>
      return .ok
        { branch := branch
          submittedHead := submittedHead
          remoteHead := none
          targetDefaultBaseSha := none
          rawFacts := rawFacts
          verdict := verdict }
  | some remoteHead =>
    let quickFacts : VandVCore.RawPreEntryContainmentFacts :=
      { submittedHeadSha := submittedHead.value
        remoteHeadSha := some remoteHead.value
        remoteIsAncestorOfSubmitted := false
        remoteIsAncestorOfDefaultBase := false
        hasIdenticalTree := false }
    match VandVCore.decodePreEntryContainment quickFacts with
    | .error err => return .error (.decodeError err)
    | .ok (.contained reason) =>
      return .ok
        { branch := branch
          submittedHead := submittedHead
          remoteHead := some remoteHead
          targetDefaultBaseSha := none
          rawFacts := quickFacts
          verdict := .contained reason }
    | .ok (.diverged _ _) =>
      let hasRemoteLocal ← match ← Git.commitObjectExists cfg repoDir remoteHead with
        | .ok b => pure b
        | .error e => return .error (.gitError e)
      let ancSubmittedLocal ←
        if hasRemoteLocal then
          match ← Git.isAncestor cfg repoDir remoteHead submittedHead with
          | .ok b => pure b
          | .error _ => pure false
        else
          pure false
      let ancQuickFacts : VandVCore.RawPreEntryContainmentFacts :=
        { submittedHeadSha := submittedHead.value
          remoteHeadSha := some remoteHead.value
          remoteIsAncestorOfSubmitted := ancSubmittedLocal
          remoteIsAncestorOfDefaultBase := false
          hasIdenticalTree := false }
      match VandVCore.decodePreEntryContainment ancQuickFacts with
      | .error err => return .error (.decodeError err)
      | .ok (.contained reason) =>
        return .ok
          { branch := branch
            submittedHead := submittedHead
            remoteHead := some remoteHead
            targetDefaultBaseSha := none
            rawFacts := ancQuickFacts
            verdict := .contained reason }
      | .ok (.diverged _ _) =>
        let rawBase := targetBaseBranch?.getD branch.defaultBranch
        let baseBranch := VandVCore.BranchRef.stripHeadsPrefix (VandVCore.trimStr rawBase)
        let baseFullRef := "refs/heads/" ++ baseBranch
        if !Git.isValidRefName baseFullRef then
          return .error (.gitError (.invalidArgument s!"invalid target default branch: {rawBase}"))
        let targetDefaultBaseSha? ← match ← Git.lsRemoteExact cfg repoDir remote baseFullRef transports with
          | .ok b => pure b
          | .error e => return .error (.gitError e)
        let hasBaseLocal ←
          match targetDefaultBaseSha? with
          | none => pure true
          | some baseSha =>
            match ← Git.commitObjectExists cfg repoDir baseSha with
            | .ok b => pure b
            | .error e => return .error (.gitError e)
        let sameTreeLocal ←
          if hasRemoteLocal then
            match ← Git.revParseTree cfg repoDir remoteHead, ← Git.revParseTree cfg repoDir submittedHead with
            | .ok rt, .ok st => pure (rt == st)
            | _, _ => pure false
          else
            pure false
        let ancDefaultLocal ←
          if hasRemoteLocal && hasBaseLocal then
            match targetDefaultBaseSha? with
            | none => pure false
            | some baseSha =>
              match ← Git.isAncestor cfg repoDir remoteHead baseSha with
              | .ok b => pure b
              | .error _ => pure false
          else
            pure false
        let localFacts : VandVCore.RawPreEntryContainmentFacts :=
          { submittedHeadSha := submittedHead.value
            remoteHeadSha := some remoteHead.value
            remoteIsAncestorOfSubmitted := ancSubmittedLocal
            remoteIsAncestorOfDefaultBase := ancDefaultLocal
            hasIdenticalTree := sameTreeLocal }
        match VandVCore.decodePreEntryContainment localFacts with
        | .error err => return .error (.decodeError err)
        | .ok (.contained reason) =>
          return .ok
            { branch := branch
              submittedHead := submittedHead
              remoteHead := some remoteHead
              targetDefaultBaseSha := targetDefaultBaseSha?
              rawFacts := localFacts
              verdict := .contained reason }
        | .ok (.diverged subHead remHead) =>
          if hasRemoteLocal && hasBaseLocal then
            return .ok
              { branch := branch
                submittedHead := submittedHead
                remoteHead := some remoteHead
                targetDefaultBaseSha := targetDefaultBaseSha?
                rawFacts := localFacts
                verdict := .diverged subHead remHead }
          let effectiveRemote ← match ← resolveRemoteUrlForScratchProbe cfg repoDir remote with
            | .ok u => pure u
            | .error e => return .error (.gitError e)
          let scratchDir ← match ← Git.createPrivateScratchDir with
            | .ok d => pure d
            | .error e => return .error (.gitError e)
          try
            let scratchBare := Git.joinPath scratchDir "probe.git"
            match ← Git.initBareGateRepo cfg scratchBare with
            | .error e => return .error (.gitError e)
            | .ok () =>
              let authOverlay ← match ← Git.scanRemoteTargetAndResolveAuth cfg scratchBare effectiveRemote transports false with
                | .ok ov => pure ov
                | .error e => return .error (.gitError e)
              let refspecs : Array String :=
                match targetDefaultBaseSha? with
                | some _ =>
                  if baseBranch != branch.branch then
                    #[ s!"+refs/heads/{branch.branch}:refs/vandv/probe/remote"
                     , s!"+refs/heads/{baseBranch}:refs/vandv/probe/base" ]
                  else
                    #[s!"+refs/heads/{branch.branch}:refs/vandv/probe/remote"]
                | none =>
                  #[s!"+refs/heads/{branch.branch}:refs/vandv/probe/remote"]
              let fetchArgs : Array String :=
                #["fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--no-recurse-submodules", "--refmap=", "--", effectiveRemote] ++ refspecs
              match ← Git.runGitOnRepoChecked cfg scratchBare fetchArgs transports [] none authOverlay with
              | .error e => return .error (.gitError e)
              | .ok _ =>
                let sameTreeFinal ←
                  if hasRemoteLocal then
                    pure sameTreeLocal
                  else
                    match ← Git.revParseTree cfg scratchBare remoteHead, ← Git.revParseTree cfg repoDir submittedHead with
                    | .ok rt, .ok st => pure (rt == st)
                    | _, _ => pure false
                let ancDefaultFinal ←
                  match targetDefaultBaseSha? with
                  | none => pure false
                  | some baseSha =>
                    match ← Git.isAncestor cfg scratchBare remoteHead baseSha with
                    | .ok b => pure b
                    | .error _ => pure false
                let finalFacts : VandVCore.RawPreEntryContainmentFacts :=
                  { submittedHeadSha := submittedHead.value
                    remoteHeadSha := some remoteHead.value
                    remoteIsAncestorOfSubmitted := ancSubmittedLocal
                    remoteIsAncestorOfDefaultBase := ancDefaultFinal
                    hasIdenticalTree := sameTreeFinal }
                match VandVCore.decodePreEntryContainment finalFacts with
                | .error err => return .error (.decodeError err)
                | .ok verdict =>
                  return .ok
                    { branch := branch
                      submittedHead := submittedHead
                      remoteHead := some remoteHead
                      targetDefaultBaseSha := targetDefaultBaseSha?
                      rawFacts := finalFacts
                      verdict := verdict }
          finally
            Git.removeDirQuiet scratchDir

@[expose] def isCasPushFailureStderr (stderr : String) : Bool :=
  let low := VandVCore.asciiLower stderr
  (low.splitOn "stale info").length > 1 ||
    (low.splitOn "fetch first").length > 1 ||
    (low.splitOn "non-fast-forward").length > 1 ||
    (low.splitOn "already exists").length > 1

def executeGuardedPush
    (cfg : Git.GitExecConfig)
    (worktreeDir : String)
    (worktreeId : String)
    (remote : String)
    (branch : VandVCore.BranchRef)
    (witness : VandVCore.PushSafetyWitness)
    (transports : List Git.TrustedTransport) : IO (Except CustodyError GuardedPushOutcome) := do
  let cleanWtId ← match VandVCore.validateWorktreeId worktreeId with
    | .ok w => pure w
    | .error err => return .error (.custodyStateRejected s!"invalid custody worktreeId: {reprStr err}")
  if !Git.isValidRemoteToken remote then
    return .error (.gitError (.invalidArgument s!"invalid remote: {remote}"))
  let fullRef := "refs/heads/" ++ branch.branch
  if !Git.isValidRefName fullRef then
    return .error (.gitError (.invalidArgument s!"invalid branch ref: {fullRef}"))
  let authOverlay ← match ← Git.scanRemoteTargetAndResolveAuth cfg worktreeDir remote transports true with
    | .error e => return .error (.gitError e)
    | .ok ov => pure ov
  match ← ensureArchiveRef cfg worktreeDir witness.archiveRef witness.proposedHead with
  | .error e => return .error e
  | .ok () => pure ()
  let leaseArg :=
    match witness.expectedRemoteHead with
    | some exp => s!"--force-with-lease={fullRef}:{exp.value}"
    | none => s!"--force-with-lease={fullRef}:"
  let refspec := s!"{witness.proposedHead.value}:{fullRef}"
  match ← Git.runGitOnRepo cfg worktreeDir #["push", "--no-verify", "--no-recurse-submodules", "--no-follow-tags", leaseArg, "--", remote, refspec] transports [] none authOverlay with
  | .error e => return .error (.gitError e)
  | .ok pushOut =>
    if pushOut.exitCode == 0 then
      match ← Git.lsRemoteExact cfg worktreeDir remote fullRef transports with
      | .error e => return .error (.gitError e)
      | .ok observed =>
        if observed == some witness.proposedHead then
          return .ok (.pushed witness.proposedHead witness.archiveRef)
        else
          return .error (.postPushVerificationFailed witness.proposedHead observed)
    else
      match ← Git.lsRemoteExact cfg worktreeDir remote fullRef transports with
      | .ok observedRemote =>
        if observedRemote == some witness.proposedHead then
          return .ok (.pushed witness.proposedHead witness.archiveRef)
        let isCas := observedRemote != witness.expectedRemoteHead || isCasPushFailureStderr pushOut.stderr
        if isCas then
          match ← ensureArchiveRef cfg worktreeDir witness.archiveRef witness.proposedHead with
          | .error e => return .error e
          | .ok () => pure ()
          let rel ←
            match observedRemote with
            | none => pure .unknown
            | some obs =>
              let hasObs ← match ← Git.commitObjectExists cfg worktreeDir obs with
                | .ok b => pure b
                | .error _ => pure false
              if !hasObs then
                let _ ← fetchRemoteCommitForProbe cfg worktreeDir remote branch transports
              let r ← probeBranchRelation cfg worktreeDir witness.proposedHead obs
              if r == .unknown && obs != witness.proposedHead then pure .diverged else pure r
          let custody := VandVCore.WorktreeCustodyState.strandedRecoverable cleanWtId witness.proposedHead witness.archiveRef rel
          let effectOutcome? := observedRemote.map VandVCore.EffectOutcome.pushCasConflict
          return .ok (.casConflict observedRemote custody effectOutcome?)
        else
          return .error (.gitError (.commandFailed pushOut.exitCode (VandVCore.trimStr pushOut.stderr)))
      | .error _ =>
        if isCasPushFailureStderr pushOut.stderr then
          match ← ensureArchiveRef cfg worktreeDir witness.archiveRef witness.proposedHead with
          | .error e => return .error e
          | .ok () => pure ()
          let custody := VandVCore.WorktreeCustodyState.strandedRecoverable cleanWtId witness.proposedHead witness.archiveRef .unknown
          return .ok (.casConflict none custody none)
        else
          return .error (.gitError (.commandFailed pushOut.exitCode (VandVCore.trimStr pushOut.stderr)))

def requireCleanCheckedOutBranch
    (cfg : Git.GitExecConfig)
    (worktreeDir : String)
    (branch : VandVCore.BranchRef) : IO (Except CustodyError VandVCore.CommitSha) := do
  let expectedRef := "refs/heads/" ++ branch.branch
  match ← Git.currentBranchRef cfg worktreeDir with
  | .error e => return .error (.gitError e)
  | .ok none => return .error (.branchMismatch expectedRef "<detached>")
  | .ok (some actualRef) =>
    if actualRef != expectedRef then
      return .error (.branchMismatch expectedRef actualRef)
    match ← Git.probeWorktreeCleanliness cfg worktreeDir with
    | .error e => return .error (.gitError e)
    | .ok .clean =>
      match ← Git.revParseCommit cfg worktreeDir "HEAD" with
      | .ok sha => return .ok sha
      | .error e => return .error (.gitError e)
    | .ok dirty =>
      return .error (.decodeError (.worktreeNotClean (reprStr dirty)))

def requireCheckedOutBranchHead
    (cfg : Git.GitExecConfig)
    (worktreeDir : String)
    (branch : VandVCore.BranchRef) : IO (Except CustodyError VandVCore.CommitSha) := do
  let expectedRef := "refs/heads/" ++ branch.branch
  match ← Git.currentBranchRef cfg worktreeDir with
  | .error e => return .error (.gitError e)
  | .ok none => return .error (.branchMismatch expectedRef "<detached>")
  | .ok (some actualRef) =>
    if actualRef != expectedRef then
      return .error (.branchMismatch expectedRef actualRef)
    match ← Git.revParseCommit cfg worktreeDir "HEAD" with
    | .ok sha => return .ok sha
    | .error e => return .error (.gitError e)

def fetchCommitBetweenLocalRepos
    (cfg : Git.GitExecConfig)
    (dstRepoDir : String)
    (srcRepoDir : String)
    (commitSha : VandVCore.CommitSha)
    (stageRefPrefix : String) : IO (Except CustodyError Unit) := do
  match ← Git.commitObjectExists cfg dstRepoDir commitSha with
  | .error e => return .error (.gitError e)
  | .ok true => return .ok ()
  | .ok false =>
    match ← Git.resolveAndScanRepo cfg srcRepoDir with
    | .error e => return .error (.gitError e)
    | .ok srcLayout =>
      match ← Git.scanLayoutHooks srcLayout with
      | .error e => return .error (.gitError e)
      | .ok () =>
        match Git.validateLocalRemotePathArg srcLayout.gitDir with
        | .error e => return .error (.gitError e)
        | .ok safeSrcGitDir =>
          let pid ← Posix.getPid
          let ns ← IO.monoNanosNow
          let stageRef := s!"{stageRefPrefix}-{pid}-{ns}"
          let refspec := s!"+{commitSha.value}:{stageRef}"
          match ← Git.runGitOnRepoChecked cfg dstRepoDir #["fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--no-recurse-submodules", "--refmap=", "--", safeSrcGitDir, refspec] [.file] with
          | .error e => return .error (.gitError e)
          | .ok _ =>
            match ← Git.revParseCommit cfg dstRepoDir stageRef with
            | .error e =>
              let _ ← Git.runGitOnRepo cfg dstRepoDir #["update-ref", "--no-deref", "-d", stageRef]
              return .error (.gitError e)
            | .ok fetched =>
              let _ ← Git.deleteRefCas cfg dstRepoDir stageRef fetched
              if fetched != commitSha then
                return .error (.custodyStateRejected s!"fetched commit {fetched.value} != expected {commitSha.value}")
              return .ok ()

def syncGateBranchToHead
    (cfg : Git.GitExecConfig)
    (gateDir : String)
    (worktreeDir : String)
    (branch : VandVCore.BranchRef)
    (targetHead : VandVCore.CommitSha)
    (archiveScope : String) : IO (Except CustodyError (Bool × Option String)) := do
  let fullRef := "refs/heads/" ++ branch.branch
  let stageRef := s!"refs/vandv/probe/gate-sync-{branch.branch}"
  match ← fetchCommitBetweenLocalRepos cfg gateDir worktreeDir targetHead stageRef with
  | .error e => return .error e
  | .ok () =>
    match ← Git.directRefTarget cfg gateDir fullRef with
    | .error e => return .error (.gitError e)
    | .ok none =>
      match ← Git.updateRefCas cfg gateDir fullRef targetHead none with
      | .error e => return .error (.gitError e)
      | .ok () => return .ok (true, none)
    | .ok (some gateHead) =>
      if gateHead == targetHead then
        return .ok (false, none)
      else
        match mkArchiveRef branch archiveScope gateHead with
        | .error e => return .error e
        | .ok gateArchiveRef =>
          match ← archiveBeforeRefUpdateAtomic cfg gateDir gateArchiveRef fullRef gateHead (some targetHead) with
          | .error e => return .error e
          | .ok () => return .ok (true, some gateArchiveRef)

def verifyArchiveInRepoIfPresent
    (cfg : Git.GitExecConfig)
    (repoDir : String)
    (pipelineHead : VandVCore.CommitSha)
    (archiveRef : String) : IO (Except CustodyError Bool) := do
  let hasPipeline ← match ← Git.commitObjectExists cfg repoDir pipelineHead with
    | .ok b => pure b
    | .error e => return .error (.gitError e)
  if hasPipeline then
    match ← ensureArchiveRef cfg repoDir archiveRef pipelineHead with
    | .error e => return .error e
    | .ok () => return .ok true
  else
    match ← Git.directRefTarget cfg repoDir archiveRef with
    | .error e => return .error (.gitError e)
    | .ok none => return .ok false
    | .ok (some existing) =>
      if existing == pipelineHead then
        return .ok false
      else
        return .error (.archiveConflict archiveRef existing.value pipelineHead.value)

def verifyAndEnsureStrandedArchive
    (cfg : Git.GitExecConfig)
    (worktreeDir : String)
    (gateDir? : Option String)
    (pipelineHead : VandVCore.CommitSha)
    (archiveRef : String) : IO (Except CustodyError Unit) := do
  if !VandVCore.isValidArchiveRef archiveRef || !Git.isValidRefName archiveRef then
    return .error (.invalidArchiveSegment archiveRef)
  let verifiedLocal ← match ← verifyArchiveInRepoIfPresent cfg worktreeDir pipelineHead archiveRef with
    | .ok b => pure b
    | .error e => return .error e
  let verifiedGate ←
    match gateDir? with
    | none => pure false
    | some gateDir =>
      match ← verifyArchiveInRepoIfPresent cfg gateDir pipelineHead archiveRef with
      | .ok b => pure b
      | .error e => return .error e
  if !verifiedLocal && !verifiedGate then
    return .error (.custodyStateRejected s!"stranded pipelineHead {pipelineHead.value} is absent; cannot verify archive {archiveRef}")
  return .ok ()

def executeSyncRecovery
    (cfg : Git.GitExecConfig)
    (worktreeDir : String)
    (gateDir? : Option String)
    (remote? : Option String)
    (branch : VandVCore.BranchRef)
    (currentCustody : VandVCore.WorktreeCustodyState)
    (mode : SyncRecoveryMode)
    (transports : List Git.TrustedTransport) : IO (Except CustodyError SyncRecoveryOutcome) := do
  match mode with
  | .recover =>
    match currentCustody with
    | .userOwned localHead =>
      return .ok
        { mode := .recover
          changed := false
          resultingCustody := .userOwned localHead
          localArchiveRef := none }
    | .strandedRecoverable wtId pipelineHead archiveRef _ =>
      match VandVCore.validateWorktreeId wtId with
      | .error err => return .error (.custodyStateRejected s!"invalid custody worktreeId: {reprStr err}")
      | .ok _ => pure ()
      if !VandVCore.isValidArchiveRef archiveRef || !Git.isValidRefName archiveRef then
        return .error (.invalidArchiveSegment archiveRef)
      let localHead ← match ← requireCleanCheckedOutBranch cfg worktreeDir branch with
        | .ok sha => pure sha
        | .error e => return .error e
      match gateDir? with
      | some gateDir =>
        match ← Git.directRefTarget cfg gateDir archiveRef with
        | .error e => return .error (.gitError e)
        | .ok none => return .error (.custodyStateRejected s!"gate archive ref {archiveRef} is missing")
        | .ok (some archivedGateHead) =>
          if archivedGateHead != pipelineHead then
            return .error (.archiveConflict archiveRef archivedGateHead.value pipelineHead.value)
          let stageRef := s!"refs/vandv/probe/recover-{branch.branch}"
          match ← fetchCommitBetweenLocalRepos cfg worktreeDir gateDir pipelineHead stageRef with
          | .error e => return .error e
          | .ok () =>
            match ← ensureArchiveRef cfg worktreeDir archiveRef pipelineHead with
            | .error e => return .error e
            | .ok () => pure ()
      | none =>
        match ← Git.directRefTarget cfg worktreeDir archiveRef with
        | .error e => return .error (.gitError e)
        | .ok none => return .error (.custodyStateRejected s!"archive ref {archiveRef} is missing")
        | .ok (some archivedHead) =>
          if archivedHead != pipelineHead then
            return .error (.archiveConflict archiveRef archivedHead.value pipelineHead.value)
      let rel ← probeBranchRelation cfg worktreeDir localHead pipelineHead
      match rel with
      | .equal =>
        return .ok
          { mode := .recover
            changed := false
            resultingCustody := .custodyReturned pipelineHead (some archiveRef)
            localArchiveRef := none }
      | .behind =>
        match ← Git.runGitOnRepoChecked cfg worktreeDir #["merge", "--ff-only", pipelineHead.value] with
        | .error e => return .error (.gitError e)
        | .ok _ =>
          let newHead ← match ← Git.revParseCommit cfg worktreeDir "HEAD" with
            | .ok sha => pure sha
            | .error e => return .error (.gitError e)
          if newHead != pipelineHead then
            return .error (.custodyStateRejected s!"fast-forward recovery landed at {newHead.value}, expected {pipelineHead.value}")
          return .ok
            { mode := .recover
              changed := true
              resultingCustody := .custodyReturned pipelineHead (some archiveRef)
              localArchiveRef := none }
      | .diverged =>
        let sameTree ←
          match ← Git.revParseTree cfg worktreeDir localHead, ← Git.revParseTree cfg worktreeDir pipelineHead with
          | .ok lt, .ok pt => pure (lt == pt)
          | _, _ => pure false
        if !sameTree then
          return .error (.unprovenDivergence localHead pipelineHead)
        let localArchiveRef ← match mkArchiveRef branch "pre-recover" localHead with
          | .ok r => pure r
          | .error e => return .error e
        match ← ensureArchiveRef cfg worktreeDir localArchiveRef localHead with
        | .error e => return .error e
        | .ok () =>
          match ← Git.runGitOnRepoChecked cfg worktreeDir #["reset", "--hard", pipelineHead.value] with
          | .error e => return .error (.gitError e)
          | .ok _ =>
            let newHead ← match ← Git.revParseCommit cfg worktreeDir "HEAD" with
              | .ok sha => pure sha
              | .error e => return .error (.gitError e)
            if newHead != pipelineHead then
              return .error (.custodyStateRejected s!"tree-equivalent recovery landed at {newHead.value}, expected {pipelineHead.value}")
            return .ok
              { mode := .recover
                changed := true
                resultingCustody := .custodyReturned pipelineHead (some archiveRef)
                localArchiveRef := some localArchiveRef }
      | .ahead | .unknown =>
        return .error (.unprovenDivergence localHead pipelineHead)
    | other =>
      return .error (.custodyStateRejected s!"--recover requires strandedRecoverable or userOwned custody, got {reprStr other}")
  | .keepLocal =>
    match currentCustody with
    | .userOwned localHead =>
      return .ok
        { mode := .keepLocal
          changed := false
          resultingCustody := .userOwned localHead
          localArchiveRef := none }
    | .strandedRecoverable wtId pipelineHead archiveRef _ =>
      match VandVCore.validateWorktreeId wtId with
      | .error err => return .error (.custodyStateRejected s!"invalid custody worktreeId: {reprStr err}")
      | .ok _ => pure ()
      if !VandVCore.isValidArchiveRef archiveRef || !Git.isValidRefName archiveRef then
        return .error (.invalidArchiveSegment archiveRef)
      let localHead ← match ← requireCheckedOutBranchHead cfg worktreeDir branch with
        | .ok sha => pure sha
        | .error e => return .error e
      match ← verifyAndEnsureStrandedArchive cfg worktreeDir gateDir? pipelineHead archiveRef with
      | .error e => return .error e
      | .ok () => pure ()
      let gateArch? ←
        match gateDir? with
        | none => pure none
        | some gateDir =>
          match ← syncGateBranchToHead cfg gateDir worktreeDir branch localHead "keep-local" with
          | .error e => return .error e
          | .ok (_, arch?) => pure arch?
      return .ok
        { mode := .keepLocal
          changed := true
          resultingCustody := .custodyReturned localHead (some archiveRef)
          localArchiveRef := gateArch? }
    | other =>
      return .error (.custodyStateRejected s!"--keep-local requires strandedRecoverable or userOwned custody, got {reprStr other}")
  | .adoptPublished =>
    match currentCustody with
    | .pipelineOwned _ _ _ _ | .pushInProgress _ _ _ _ =>
      return .error (.custodyStateRejected s!"--adopt-published refused while custody is active: {reprStr currentCustody}")
    | .custodyReturned _ _ | .strandedRecoverable _ _ _ _ | .userOwned _ =>
      let (existingArch?, strandedVerify?) ←
        match currentCustody with
        | .custodyReturned _ a => pure (a, none)
        | .strandedRecoverable wtId pipelineHead a _ =>
          match VandVCore.validateWorktreeId wtId with
          | .error err => return .error (.custodyStateRejected s!"invalid custody worktreeId: {reprStr err}")
          | .ok _ =>
            if !VandVCore.isValidArchiveRef a || !Git.isValidRefName a then
              return .error (.invalidArchiveSegment a)
            pure (some a, some (pipelineHead, a))
        | _ => pure (none, none)
      let remote ← match remote? with
        | some r => pure r
        | none => return .error (.custodyStateRejected "--adopt-published requires configured remote")
      let localHead ← match ← requireCleanCheckedOutBranch cfg worktreeDir branch with
        | .ok sha => pure sha
        | .error e => return .error e
      let fullRef := "refs/heads/" ++ branch.branch
      let observedRemote ← match ← Git.lsRemoteExact cfg worktreeDir remote fullRef transports with
        | .ok o => pure o
        | .error e => return .error (.gitError e)
      if observedRemote != some localHead then
        return .error (.unpublishedHeadRefused localHead observedRemote)
      match strandedVerify? with
      | none => pure ()
      | some (pipelineHead, archiveRef) =>
        match ← verifyAndEnsureStrandedArchive cfg worktreeDir gateDir? pipelineHead archiveRef with
        | .error e => return .error e
        | .ok () => pure ()
      let (changed, gateArch?) ←
        match gateDir? with
        | none => pure (false, none)
        | some gateDir =>
          match ← syncGateBranchToHead cfg gateDir worktreeDir branch localHead "adopt-published" with
          | .error e => return .error e
          | .ok res => pure res
      let finalArch? :=
        match existingArch? with
        | some a => some a
        | none => gateArch?
      return .ok
        { mode := .adoptPublished
          changed := changed
          resultingCustody := .custodyReturned localHead finalArch?
          localArchiveRef := gateArch? }

end VandVShell.Custody
