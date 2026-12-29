module

public import VandVShell.Driver.Types

open VandVCore

public section

namespace VandVShell.Driver

def truncateTextSummary (s : String) (limit : Nat := 4000) : String :=
  let trimmed := trimStr s
  let chars := trimmed.toList
  if chars.length <= limit then trimmed
  else String.ofList (chars.take limit) ++ "..."

def decodeLossyUtf8 (bs : ByteArray) : String :=
  match String.fromUTF8? bs with
  | some s => s
  | none =>
    String.ofList (bs.toList.map fun b =>
      if (b.toNat >= 32 && b.toNat <= 126) || b == 10 || b == 13 || b == 9 then
        Char.ofNat b.toNat
      else
        '?')

def extractParentDirs (relPath : String) : List String :=
  let segs := (relPath.splitOn "/").filter fun s => !s.isEmpty
  let rec go (prefixRev : List String) (acc : List String) : List String → List String
    | [] => acc
    | [_] => acc
    | seg :: rest =>
      let nextPrefixRev := seg :: prefixRev
      let dirPath := String.intercalate "/" nextPrefixRev.reverse
      go nextPrefixRev (dirPath :: acc) rest
  go [] [] segs

def loadRepoTreeIndex
    (gitCfg : Git.GitExecConfig)
    (worktreeDir : String)
    (headSha : CommitSha) : IO (Except DriverError RepoTreeIndex) := do
  match ← Git.runGitOnRepo gitCfg worktreeDir #["ls-tree", "-r", "-z", headSha.value] with
  | .error e => return .error (.gitError e)
  | .ok out =>
    if out.exitCode != 0 then
      return .error (.gitError (.commandFailed out.exitCode (trimStr out.stderr)))
    match Git.splitNulBytes out.stdoutBytes with
    | .error e => return .error (.gitError e)
    | .ok recs =>
      let mut blobsRev : List String := []
      let mut canonRev : List String := []
      for recBytes in recs do
        match String.fromUTF8? recBytes with
        | none => return .error (.gitError (.invalidUtf8 "ls-tree -r -z"))
        | some recStr =>
          match Git.splitFirstTab "ls-tree -r -z" recStr with
          | .error e => return .error (.gitError e)
          | .ok (metaPart, relPath) =>
            match metaPart.splitOn " " with
            | [mode, objType, _] =>
              if objType == "blob" && (mode == "100644" || mode == "100755") then
                blobsRev := relPath :: blobsRev
                match canonicalizeRepoScopePath relPath with
                | .ok c => canonRev := c :: canonRev
                | .error _ => pure ()
                for d in extractParentDirs relPath do
                  match canonicalizeRepoScopePath d with
                  | .ok c => canonRev := c :: canonRev
                  | .error _ => pure ()
            | _ => pure ()
      return .ok { regularBlobs := blobsRev.reverse.eraseDups, canonicalPaths := canonRev.reverse.eraseDups }

def diffNamesBetween
    (gitCfg : Git.GitExecConfig)
    (worktreeDir : String)
    (oldSha newSha : CommitSha) : IO (Except DriverError (List String)) := do
  if oldSha == newSha then
    return .ok []
  match ← Git.runGitOnRepo gitCfg worktreeDir
      #["diff", "--name-only", "-z", "--no-ext-diff", "--no-textconv", "--ignore-submodules=none",
        oldSha.value, newSha.value] with
  | .error e => return .error (.gitError e)
  | .ok out =>
    if out.exitCode != 0 then
      return .error (.gitError (.commandFailed out.exitCode (trimStr out.stderr)))
    match Git.splitNulBytes out.stdoutBytes with
    | .error e => return .error (.gitError e)
    | .ok recs =>
      let mut pathsRev : List String := []
      for recBytes in recs do
        match String.fromUTF8? recBytes with
        | none => return .error (.gitError (.invalidUtf8 "git diff --name-only -z"))
        | some p =>
          if !p.isEmpty then
            pathsRev := p :: pathsRev
      return .ok pathsRev.reverse.eraseDups

def deriveChangedPathsFromGit
    (gitCfg : Git.GitExecConfig)
    (worktreeDir : String)
    (baseSha headSha : CommitSha) : IO (Except DriverError (List String)) := do
  match ← Git.runGitOnRepoChecked gitCfg worktreeDir #["merge-base", baseSha.value, headSha.value] with
  | .error e => return .error (.gitError e)
  | .ok mbRaw =>
    match CommitSha.parse mbRaw with
    | .error e => return .error (.decodeError e)
    | .ok mbSha => diffNamesBetween gitCfg worktreeDir mbSha headSha

def loadPRDiffSummary
    (gitCfg : Git.GitExecConfig)
    (worktreeDir : String)
    (baseSha headSha : CommitSha) : IO (Except DriverError (CommitSha × List String × String)) := do
  match ← Git.runGitOnRepoChecked gitCfg worktreeDir #["merge-base", baseSha.value, headSha.value] with
  | .error e => return .error (.gitError e)
  | .ok mbRaw =>
    match CommitSha.parse mbRaw with
    | .error e => return .error (.decodeError e)
    | .ok mbSha =>
      match ← diffNamesBetween gitCfg worktreeDir mbSha headSha with
      | .error e => return .error e
      | .ok changed =>
        let statText ←
          if mbSha == headSha then
            pure "(no diff)"
          else
            match ← Git.runGitOnRepo gitCfg worktreeDir
                #["diff", "--stat", "--no-ext-diff", "--no-textconv", "--ignore-submodules=none",
                  mbSha.value, headSha.value] with
            | .ok out =>
              if out.exitCode == 0 then
                let summary := truncateTextSummary (decodeLossyUtf8 out.stdoutBytes) 4000
                pure (if summary.isEmpty then "(no diff)" else summary)
              else
                pure "(diff stat unavailable)"
            | .error _ => pure "(diff stat unavailable)"
        return .ok (mbSha, changed, statText)

def resolveEffectiveRemote (cfg : DriverConfig) : IO (Except DriverError String) := do
  let trimmed := trimStr cfg.remote
  if trimmed.isEmpty then
    return .error (.invalidConfig "remote must not be empty")
  if trimmed.startsWith "/" || (trimmed.splitOn "://").length > 1 then
    match ← Git.scanRemoteTargetIfLocal cfg.gitConfig cfg.sourceRepoDir trimmed with
    | .error e => return .error (.gitError e)
    | .ok () => return .ok trimmed
  else
    match ← Git.readConfiguredRemoteUrls cfg.gitConfig cfg.sourceRepoDir s!"remote.{trimmed}.url" with
    | .error e => return .error (.gitError e)
    | .ok (url :: _) =>
      match ← Git.scanRemoteTargetIfLocal cfg.gitConfig cfg.sourceRepoDir trimmed with
      | .error e => return .error (.gitError e)
      | .ok () => return .ok url
    | .ok [] =>
      return .error (.invalidConfig s!"remote '{trimmed}' has no configured URL in {cfg.sourceRepoDir}")

def ensureBareGateRepo (cfg : DriverConfig) (paths : DriverPaths) : IO (Except DriverError Unit) := do
  match ← Posix.mkdir0700 paths.vandvHome true with
  | .error e => return .error (.posixError s!"mkdir0700 {paths.vandvHome}" e)
  | .ok () =>
    match ← Posix.checkLocalFs paths.vandvHome with
    | .error e => return .error (.posixError s!"checkLocalFs {paths.vandvHome}" e)
    | .ok () =>
      match ← Posix.mkdir0700 paths.reposDir true with
      | .error e => return .error (.posixError s!"mkdir0700 {paths.reposDir}" e)
      | .ok () =>
        match ← Posix.mkdir0700 paths.worktreesRootDir true with
        | .error e => return .error (.posixError s!"mkdir0700 {paths.worktreesRootDir}" e)
        | .ok () =>
          match ← Posix.mkdir0700 paths.worktreeParentDir true with
          | .error e => return .error (.posixError s!"mkdir0700 {paths.worktreeParentDir}" e)
          | .ok () =>
            match ← Posix.lstatPath paths.bareGateDir with
            | .ok st =>
              if st.kind == .dir then
                match ← Git.resolveAndScanRepo cfg.gitConfig paths.bareGateDir with
                | .ok _ => return .ok ()
                | .error e => return .error (.gitError e)
              else
                return .error (.posixError s!"lstat {paths.bareGateDir}" .modeMismatch)
            | .error .notFound =>
              match ← Git.initBareGateRepo cfg.gitConfig paths.bareGateDir with
              | .ok () => return .ok ()
              | .error e => return .error (.gitError e)
            | .error e => return .error (.posixError s!"lstat {paths.bareGateDir}" e)

def loadPolicyMetaFromCommit
    (cfg : DriverConfig)
    (repoDir : String)
    (policy : TrustedPolicySnapshot) : IO (Except DriverError PolicyRuntimeMeta) := do
  let cfgBlob ← match ← Git.readTrustedRegularBlob cfg.gitConfig repoDir policy.trustedCommitSha repoConfigFileName with
    | .ok b => pure b
    | .error e => return .error (.gitError e)
  let (tplRegular, tplContent) ←
    match policy.prTemplatePath with
    | none => pure (false, none)
    | some tplPath =>
      match ← Git.readTrustedRegularBlob cfg.gitConfig repoDir policy.trustedCommitSha tplPath with
      | .ok b => pure (true, some b.content)
      | .error _ => pure (false, none)
  let ctx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo := policy.repo
      trustedDefaultBranch := policy.trustedDefaultBranch
      trustedCommitSha := policy.trustedCommitSha
      configDigest := policy.digest
      prTemplateRegularBlob := tplRegular }
  match decodeRepoConfigYaml ctx (.content cfgBlob.content) with
  | .error e => return .error (.decodeError e)
  | .ok decoded =>
    return .ok
      { digest := policy.digest
        trustedCommitSha := policy.trustedCommitSha
        resourceHints := decoded.resourceHints
        verifyInstructions := decoded.verifyInstructions
        documentInstructions := decoded.documentInstructions
        prTemplateContent := tplContent }

def ensurePolicyMeta
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (policy : TrustedPolicySnapshot) : IO (Except DriverError PolicyRuntimeMeta) := do
  match ← rt.policyMetaRef.get with
  | some cached =>
    if cached.digest == policy.digest && cached.trustedCommitSha == policy.trustedCommitSha then
      return .ok cached
  | none => pure ()
  let primaryRes ← loadPolicyMetaFromCommit cfg rt.paths.bareGateDir policy
  let metaVal ← match primaryRes with
    | .ok m => pure m
    | .error _ =>
      match ← loadPolicyMetaFromCommit cfg cfg.sourceRepoDir policy with
      | .ok m => pure m
      | .error e => return .error e
  rt.policyMetaRef.set (some metaVal)
  return .ok metaVal

private def allocCommandTempDir (baseRoot : String) :
    IO (Except DriverError (String × Posix.StatInfo)) := do
  let pid ← Posix.getPid
  let cleanRoot := stripTrailingSlashesDriver baseRoot
  let rec attempt : Nat → IO (Except DriverError (String × Posix.StatInfo))
    | 0 => pure (.error (.ioError "allocCommandTempDir" s!"failed to allocate 0700 capture dir under {cleanRoot}"))
    | fuel + 1 => do
      let ns ← IO.monoNanosNow
      let rnd ← IO.rand 0 0xFFFFFFFF
      let cand := s!"{cleanRoot}/vandv-cmd-{pid}-{ns}-{rnd}"
      match ← Posix.mkdir0700 cand false with
      | .ok () =>
        match ← Posix.lstatPath cand with
        | .ok st =>
          if st.kind == .dir && st.mode == 0o700 then return .ok (cand, st)
          else return .error (.posixError s!"mode check {cand}" .modeMismatch)
        | .error e => return .error (.posixError s!"lstat {cand}" e)
      | .error (.osError _) => attempt fuel
      | .error e => return .error (.posixError s!"mkdir0700 {cand}" e)
  attempt 16

private def cleanupCommandTempDir (dir : String) (expectedStat : Posix.StatInfo) : IO Unit := do
  match ← Posix.lstatPath dir with
  | .ok st =>
    if st.kind == .dir && st.dev == expectedStat.dev && st.ino == expectedStat.ino then
      try
        IO.FS.removeDirAll (System.FilePath.mk dir)
      catch _ =>
        pure ()
  | .error _ => pure ()

def runTrustedRepoCommand
    (cfg : DriverConfig)
    (hints : ShellResourceHints)
    (worktreeDir : String)
    (step : CheckStep)
    (stepName : String)
    (cmdStr : String)
    (timeoutMs? : Option Nat := none) : IO (Except DriverError CommandExecRecord) := do
  let scrubbedEnv ← match ← Auth.scrubCurrentRepoCommandEnv #["PWD=" ++ worktreeDir] with
    | .ok env => pure env
    | .error e => return .error (.authError e)
  let tmpBase ← match cfg.tempRootOverride with
    | some dir =>
      let t := trimStr dir
      if t.isEmpty then pure "/tmp" else pure t
    | none =>
      match ← IO.getEnv "TMPDIR" with
      | some t =>
        let tr := trimStr t
        if tr.isEmpty then pure "/tmp" else pure tr
      | none => pure "/tmp"
  match ← allocCommandTempDir tmpBase with
  | .error e => return .error e
  | .ok (ioDir, ioStat) =>
    let outPath := ioDir ++ "/stdout.log"
    let errPath := ioDir ++ "/stderr.log"
    try
      match ← Posix.openFile0600 outPath true true with
      | .error e => return .error (.posixError s!"open {outPath}" e)
      | .ok outFd =>
        match ← Posix.openFile0600 errPath true true with
        | .error e =>
          let _ ← Posix.closeFd outFd
          return .error (.posixError s!"open {errPath}" e)
        | .ok errFd =>
          let cmdSpec : Admit.CommandSpec :=
            { exe := "/bin/sh"
              args := #["-c", cmdStr]
              inheritEnv := false
              env := scrubbedEnv
              cwd := worktreeDir
              stdoutFd := some outFd
              stderrFd := some errFd }
          let runRes ←
            match Admit.matchHeavyStep hints stepName with
            | some ⟨hsStepName, hsMemMiB, hsLimit?, hsTimeoutMs?⟩ =>
              let effTimeout :=
                timeoutMs?.orElse (fun _ => hsTimeoutMs?.orElse (fun _ => some cfg.repoCommandTimeoutMs))
              let hsSpec : HeavyStepSpec :=
                { stepName := hsStepName
                  estimatedMemMiB := hsMemMiB
                  limit := hsLimit?
                  timeoutMs := hsTimeoutMs? }
              match Admit.heavyStepRequest hsSpec effTimeout s!"vandv:{stepName}" worktreeDir with
              | .error e => pure (.error e)
              | .ok req => Admit.runWithAdmission cfg.admitConfig req cmdSpec
            | none =>
              let effTimeout := timeoutMs?.orElse (fun _ => some cfg.repoCommandTimeoutMs)
              Admit.runHeavyStepWithAdmission cfg.admitConfig { heavySteps := [] } stepName cmdSpec
                effTimeout s!"vandv:{stepName}" worktreeDir
          let _ ← Posix.closeFd outFd
          let _ ← Posix.closeFd errFd
          match runRes with
          | .error e => return .error (.admitError e)
          | .ok admitRes =>
            let outBytes ←
              try IO.FS.readBinFile (System.FilePath.mk outPath)
              catch _ => pure ByteArray.empty
            let errBytes ←
              try IO.FS.readBinFile (System.FilePath.mk errPath)
              catch _ => pure ByteArray.empty
            return .ok
              { step := step
                command := cmdStr
                exitCode := admitRes.proc.exitCode
                timedOut := admitRes.proc.timedOut
                admitted := admitRes.admitted
                stdoutSummary := truncateTextSummary (decodeLossyUtf8 outBytes)
                stderrSummary := truncateTextSummary (decodeLossyUtf8 errBytes) }
    finally
      cleanupCommandTempDir ioDir ioStat

def gitIdentityEnv (actor : ActorId) : List (String × String) :=
  [ ("GIT_AUTHOR_NAME", actor.value)
  , ("GIT_AUTHOR_EMAIL", s!"{actor.value}@vandv.local")
  , ("GIT_COMMITTER_NAME", actor.value)
  , ("GIT_COMMITTER_EMAIL", s!"{actor.value}@vandv.local") ]

def commitWorktreeChanges
    (cfg : DriverConfig)
    (worktreeDir : String)
    (beforeHead : CommitSha)
    (actor : ActorId)
    (commitMsg : String) : IO (Except DriverError (CommitSha × WorktreeCleanliness × List String)) := do
  let clBefore ← match ← Git.probeWorktreeCleanliness cfg.gitConfig worktreeDir with
    | .ok c => pure c
    | .error e => return .error (.gitError e)
  if clBefore == .inProgressGitOp then
    return .ok (beforeHead, .inProgressGitOp, [])
  if clBefore == .clean then
    let curHead ← match ← Git.revParseCommit cfg.gitConfig worktreeDir "HEAD" with
      | .ok h => pure h
      | .error e => return .error (.gitError e)
    let mods ← match ← diffNamesBetween cfg.gitConfig worktreeDir beforeHead curHead with
      | .ok ms => pure ms
      | .error e => return .error e
    return .ok (curHead, .clean, mods)
  let opCfg ← match ← Git.loadOperatorGlobalGitConfig cfg.gitConfig with
    | .ok c => pure c
    | .error e => return .error (.gitError e)
  let idEnv := Git.operatorCommitIdentityEnv opCfg actor.value s!"{actor.value}@vandv.local"
  let signOverlay := Git.operatorSigningOverlay opCfg
  let commitArgs : Array String :=
    if opCfg.commitGpgSign then
      #["commit", "--no-verify", "-m", commitMsg]
    else
      #["commit", "--no-gpg-sign", "--no-verify", "-m", commitMsg]
  match ← Git.runGitOnRepoChecked cfg.gitConfig worktreeDir #["add", "-A"] with
  | .error e => return .error (.gitError e)
  | .ok _ =>
    match ← Git.runGitOnRepoChecked cfg.gitConfig worktreeDir commitArgs [] idEnv none signOverlay with
    | .error e => return .error (.gitError e)
    | .ok _ =>
      let newHead ← match ← Git.revParseCommit cfg.gitConfig worktreeDir "HEAD" with
        | .ok h => pure h
        | .error e => return .error (.gitError e)
      let clAfter ← match ← Git.probeWorktreeCleanliness cfg.gitConfig worktreeDir with
        | .ok c => pure c
        | .error e => return .error (.gitError e)
      let mods ← match ← diffNamesBetween cfg.gitConfig worktreeDir beforeHead newHead with
        | .ok ms => pure ms
        | .error e => return .error e
      return .ok (newHead, clAfter, mods)

def checkRebaseCustodyPreserved
    (gitCfg : Git.GitExecConfig)
    (worktreeDir : String)
    (beforeHead newHead : CommitSha) : IO (Except DriverError Bool) := do
  if beforeHead == newHead then
    return .ok true
  match ← Git.isAncestor gitCfg worktreeDir beforeHead newHead with
  | .error e => return .error (.gitError e)
  | .ok true => return .ok true
  | .ok false =>
    match ← Git.runGitOnRepo gitCfg worktreeDir #["cherry", newHead.value, beforeHead.value] with
    | .error e => return .error (.gitError e)
    | .ok out =>
      if out.exitCode != 0 then
        return .ok false
      match String.fromUTF8? out.stdoutBytes with
      | none => return .ok false
      | some txt =>
        let lines := (txt.splitOn "\n").filter fun l => !(trimStr l).isEmpty
        return .ok (!lines.any fun l => l.startsWith "+ ")

def verifyConfinedWorktreeDir
    (cfg : DriverConfig)
    (paths : DriverPaths)
    (wtDir : String)
    (verifyGitConfig : Bool := false) : IO (Except DriverError (Option String)) := do
  match ← Posix.lstatPath wtDir with
  | .error .notFound => return .ok none
  | .error e => return .error (.posixError s!"lstat {wtDir}" e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posixError s!"refusing symlink worktree path {wtDir}" .symlinkRefused)
    if st.kind != .dir then
      return .error (.posixError s!"refusing non-directory worktree path {wtDir}" .modeMismatch)
    let confinedParent ← match ← Posix.resolveConfined paths.worktreeParentDir paths.worktreeParentDir with
      | .ok p => pure p
      | .error e => return .error (.posixError s!"resolve worktree parent {paths.worktreeParentDir}" e)
    let confinedWt ← match ← Posix.resolveConfined confinedParent wtDir with
      | .ok p => pure p
      | .error e => return .error (.posixError s!"resolve worktree {wtDir}" e)
    if confinedWt == confinedParent then
      return .error (.posixError s!"worktree {wtDir} resolved to worktree parent root" .outsideRoot)
    if verifyGitConfig then
      let confinedBare ← match ← Posix.resolveConfined paths.reposDir paths.bareGateDir with
        | .ok p => pure p
        | .error e => return .error (.posixError s!"resolve bare gate repo {paths.bareGateDir}" e)
      let layout ← match ← Git.resolveAndScanRepo cfg.gitConfig confinedWt with
        | .ok l => pure l
        | .error e => return .error (.gitError e)
      if layout.isBare then
        return .error (.gitError (.invalidGitDir confinedWt "existing worktree cannot be bare"))
      if stripTrailingSlashesDriver layout.commonDir != stripTrailingSlashesDriver confinedBare then
        return .error (.gitError (.invalidGitDir confinedWt "existing worktree commonDir does not match bare gate repo"))
      match ← Git.scanLayoutHooks layout with
      | .error e => return .error (.gitError e)
      | .ok () => pure ()
      match ← Git.runGitOnRepoChecked cfg.gitConfig confinedWt #["config", "--worktree", "core.bare", "false"] with
      | .error e => return .error (.gitError e)
      | .ok _ => pure ()
      match ← Git.runGitOnRepoChecked cfg.gitConfig confinedWt #["config", "--worktree", "core.hooksPath", "/dev/null"] with
      | .error e => return .error (.gitError e)
      | .ok _ => pure ()
    return .ok (some confinedWt)

def syncBareMirrorBaseRefsLocked
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (repo : RepoId)
    (baseBranch : String)
    (baseSha : CommitSha)
    (updateRemoteHead : Bool := true) : IO (Except DriverError Unit) := do
  let resRef ← IO.mkRef (Except.error (.ioError "syncBareMirrorBaseRefsLocked" "uninitialized") : Except DriverError Unit)
  match ← Locks.withRepoCommitLeaseStandalone cfg.vandvHome repo (fun _ => do
    match ← Git.syncBareMirrorBaseRefs cfg.gitConfig rt.paths.bareGateDir cfg.remote baseBranch baseSha updateRemoteHead with
    | .ok () => resRef.set (.ok ())
    | .error e => resRef.set (.error (.gitError e))
    return .ok ()) with
  | .error e => return .error (.lockError e)
  | .ok () => resRef.get

def resolveEffectiveDiffBaseSha
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (worktreeDir : String)
    (policy : TrustedPolicySnapshot) : IO (Except DriverError CommitSha) := do
  match ← rt.effectiveBaseShaRef.get with
  | some cachedSha =>
    match ← Git.commitObjectExists cfg.gitConfig worktreeDir cachedSha with
    | .ok true => return .ok cachedSha
    | _ => pure ()
  | none => pure ()
  let remoteUrl ← match ← resolveEffectiveRemote cfg with
    | .ok u => pure u
    | .error e => return .error e
  let baseBranch := policy.prBaseBranchOverride.getD policy.trustedDefaultBranch
  match ← Git.fetchTrustedDefaultBranch cfg.gitConfig worktreeDir remoteUrl baseBranch cfg.transports with
  | .error e => return .error (.gitError e)
  | .ok sha =>
    match ← syncBareMirrorBaseRefsLocked cfg rt policy.repo baseBranch sha policy.prBaseBranchOverride.isNone with
    | .error e => return .error e
    | .ok () =>
      rt.effectiveBaseShaRef.set (some sha)
      return .ok sha

def executeRebaseOrMerge
    (cfg : DriverConfig)
    (rt : DriverRuntime)
    (worktreeDir : String)
    (policy : TrustedPolicySnapshot)
    (beforeHead : CommitSha)
    (cmdStr : String) : IO (Except DriverError (CommitSha × WorktreeCleanliness × Bool × Bool × List String)) := do
  let remoteUrl ← match ← resolveEffectiveRemote cfg with
    | .ok u => pure u
    | .error e => return .error e
  let baseBranch := policy.prBaseBranchOverride.getD policy.trustedDefaultBranch
  let targetBaseSha ← match ← Git.fetchTrustedDefaultBranch cfg.gitConfig worktreeDir remoteUrl baseBranch cfg.transports with
    | .ok sha => pure sha
    | .error e => return .error (.gitError e)
  match ← syncBareMirrorBaseRefsLocked cfg rt policy.repo baseBranch targetBaseSha policy.prBaseBranchOverride.isNone with
  | .error e => return .error e
  | .ok () => pure ()
  rt.effectiveBaseShaRef.set (some targetBaseSha)
  let alreadyAnc ← match ← Git.isAncestor cfg.gitConfig worktreeDir targetBaseSha beforeHead with
    | .ok b => pure b
    | .error e => return .error (.gitError e)
  if alreadyAnc then
    let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig worktreeDir with
      | .ok c => pure c
      | .error e => return .error (.gitError e)
    return .ok (beforeHead, cl, true, true, [])
  let opCfg ← match ← Git.loadOperatorGlobalGitConfig cfg.gitConfig with
    | .ok c => pure c
    | .error e => return .error (.gitError e)
  let idEnv := Git.operatorCommitIdentityEnv opCfg cfg.checkerActor.value s!"{cfg.checkerActor.value}@vandv.local"
  let signOverlay := Git.operatorSigningOverlay opCfg
  let gitArgs : Array String :=
    if cmdStr == "git merge" then
      if opCfg.commitGpgSign then
        #["merge", "--no-edit", targetBaseSha.value]
      else
        #["merge", "--no-edit", "--no-gpg-sign", targetBaseSha.value]
    else
      #["rebase", targetBaseSha.value]
  let runOut ← match ← Git.runGitOnRepo cfg.gitConfig worktreeDir gitArgs [] idEnv none signOverlay with
    | .ok o => pure o
    | .error e => return .error (.gitError e)
  let curHead ← match ← Git.revParseCommit cfg.gitConfig worktreeDir "HEAD" with
    | .ok h => pure h
    | .error e => return .error (.gitError e)
  let cl ← match ← Git.probeWorktreeCleanliness cfg.gitConfig worktreeDir with
    | .ok c => pure c
    | .error e => return .error (.gitError e)
  if runOut.exitCode != 0 || cl != .clean then
    return .ok (curHead, cl, false, false, [])
  let baseAnc ← match ← Git.isAncestor cfg.gitConfig worktreeDir targetBaseSha curHead with
    | .ok b => pure b
    | .error e => return .error (.gitError e)
  let custodyOk ← match ← checkRebaseCustodyPreserved cfg.gitConfig worktreeDir beforeHead curHead with
    | .ok b => pure b
    | .error e => return .error e
  let mods ← match ← diffNamesBetween cfg.gitConfig worktreeDir beforeHead curHead with
    | .ok ms => pure ms
    | .error e => return .error e
  return .ok (curHead, cl, baseAnc, custodyOk, mods)

end VandVShell.Driver
