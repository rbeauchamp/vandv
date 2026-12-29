module

public import VandVCLI.Context
public import VandVCLI.Format

open VandVCore
open VandVShell

public section

namespace VandVCLI.Hook

def shellSingleQuote (s : String) : String :=
  "'" ++ String.intercalate "'\\''" (s.splitOn "'") ++ "'"

def renderPreReceiveHookScript
    (vandvBin : String)
    (vandvHome : String)
    (repoId : RepoId)
    (defaultBranch : String)
    (gatePushDir : String) : String :=
  "#!/bin/sh\n" ++
  "set -eu\n" ++
  "if [ -z \"${VANDV_HOME:-}\" ]; then\n" ++
  "  VANDV_HOME=" ++ shellSingleQuote vandvHome ++ "\n" ++
  "fi\n" ++
  "export VANDV_HOME\n" ++
  "exec " ++ shellSingleQuote vandvBin ++
    " admit-push --repo-id " ++ shellSingleQuote repoId.value ++
    " --default-branch " ++ shellSingleQuote defaultBranch ++
    " --gate-dir " ++ shellSingleQuote gatePushDir ++ "\n"

def initPushGateBareRepo (gatePushDir : String) : IO (Except String String) := do
  match ← Posix.mkdir0700 gatePushDir true with
  | .error e => return .error s!"mkdir0700 {gatePushDir} failed: {reprStr e}"
  | .ok () =>
    let absGate ← match ← Git.resolveKernelDirPath none gatePushDir "gatePushDir" with
      | .ok p => pure p
      | .error e => return .error s!"resolve gatePushDir failed: {reprStr e}"
    match ← Git.runGitRawPgid {} absGate #["init", "--bare", "--", absGate] with
    | .error e => return .error s!"git init --bare failed: {reprStr e}"
    | .ok out =>
      if out.exitCode != 0 then
        return .error s!"git init --bare exited {out.exitCode}: {trimStr out.stderr}"
      match ← Git.runGitOnRepoChecked {} absGate #["config", "core.repositoryformatversion", "1"] with
      | .error e => return .error s!"configure gate repo format version failed: {reprStr e}"
      | .ok _ =>
        match ← Git.runGitOnRepoChecked {} absGate #["config", "extensions.worktreeConfig", "true"] with
        | .error e => return .error s!"configure gate repo worktreeConfig failed: {reprStr e}"
        | .ok _ => return .ok absGate

def installPreReceiveHook
    (absGateDir : String)
    (vandvHome : String)
    (repoId : RepoId)
    (defaultBranch : String) : IO (Except String String) := do
  let hooksDir := Context.joinCliPath absGateDir "hooks"
  match ← Posix.mkdir0700 hooksDir true with
  | .error e => return .error s!"mkdir0700 {hooksDir} failed: {reprStr e}"
  | .ok () =>
    let appPath ← IO.appPath
    let vandvBin ←
      try
        let rp ← IO.FS.realPath appPath
        pure rp.toString
      catch _ =>
        pure appPath.toString
    let hookPath := Context.joinCliPath hooksDir "pre-receive"
    let script := renderPreReceiveHookScript vandvBin vandvHome repoId defaultBranch absGateDir
    match ← Posix.lstatPath hookPath with
    | .ok st =>
      if st.kind == .symlink then
        return .error s!"refusing symlink at hook path {hookPath}"
      try
        IO.FS.removeFile (System.FilePath.mk hookPath)
      catch e =>
        return .error s!"failed replacing existing hook {hookPath}: {e}"
    | .error .notFound => pure ()
    | .error e => return .error s!"lstat hook {hookPath} failed: {reprStr e}"
    match ← Posix.openFile0600 hookPath true true with
    | .error e => return .error s!"create hook {hookPath} failed: {reprStr e}"
    | .ok fd =>
      try
        try
          IO.FS.writeFile (System.FilePath.mk hookPath) script
        catch e =>
          return .error s!"write hook {hookPath} failed: {e}"
        match ← Posix.verifyFdInode fd hookPath with
        | .error e => return .error s!"hook inode verification failed: {reprStr e}"
        | .ok () =>
          match ← Posix.fsyncFd fd with
          | .error e => return .error s!"fsync hook failed: {reprStr e}"
          | .ok () => pure ()
      finally
        let _ ← Posix.closeFd fd
    try
      IO.setAccessRights (System.FilePath.mk hookPath)
        { user := { read := true, write := true, execution := true }, group := {}, other := {} }
    catch e =>
      return .error s!"chmod 0700 hook {hookPath} failed: {e}"
    match ← Posix.fsyncDir hooksDir with
    | .error e => return .error s!"fsync hooks dir failed: {reprStr e}"
    | .ok () => return .ok hookPath

def configureGateRemoteSafe
    (repoDir : String)
    (gateRemote : String)
    (absGateDir : String) : IO (Except String Unit) := do
  if !Git.isValidRemoteToken gateRemote then
    return .error s!"invalid gate remote name '{gateRemote}'"
  let existing ← match ← Git.readConfiguredRemoteUrls {} repoDir s!"remote.{gateRemote}.url" with
    | .ok us => pure us
    | .error e => return .error s!"failed reading remote.{gateRemote}.url: {reprStr e}"
  match existing with
  | [] =>
    match ← Git.runGitOnRepoChecked {} repoDir #["remote", "add", "--", gateRemote, absGateDir] with
    | .ok _ => return .ok ()
    | .error e => return .error s!"failed adding gate remote '{gateRemote}': {reprStr e}"
  | [cur] =>
    if Context.stripTrailingSlashesCli cur == Context.stripTrailingSlashesCli absGateDir then
      return .ok ()
    else
      return .error s!"refusing to overwrite existing remote '{gateRemote}' pointing to '{cur}'"
  | _ =>
    return .error s!"refusing to modify multi-url remote '{gateRemote}'"

def verifyTrustedConfigBootstrap
    (vandvHome : String)
    (bareWorktreeDir : String)
    (ctx : Context.RepoContext)
    (defaultBranch : String) : IO (Except String (CommitSha × PolicyDigest)) := do
  match ctx.remoteUrl with
  | some url =>
    match ← Git.loadTrustedRepoConfig {} bareWorktreeDir ctx.repoId url defaultBranch ctx.transports with
    | .ok loaded =>
      let resRef ← IO.mkRef (Except.error "bare mirror base ref sync uninitialized" : Except String Unit)
      match ← Locks.withRepoCommitLeaseStandalone vandvHome ctx.repoId (fun _ => do
        match ← Git.syncBareMirrorBaseRefs {} bareWorktreeDir ctx.remoteName defaultBranch loaded.trustedCommitSha true with
        | .ok () => resRef.set (.ok ())
        | .error e => resRef.set (.error s!"bare mirror base ref sync failed for '{ctx.remoteName}' ({defaultBranch}): {reprStr e}")
        return .ok ()) with
      | .error e => return .error s!"repo commit lock failed during bare mirror sync: {reprStr e}"
      | .ok () =>
        match ← resRef.get with
        | .error msg => return .error msg
        | .ok () => return .ok (loaded.trustedCommitSha, loaded.decoded.policy.digest)
    | .error e => return .error s!"trusted config bootstrap failed from remote '{ctx.remoteName}' ({defaultBranch}): {reprStr e}"
  | none =>
    let sha ← match ← Git.revParseCommit {} ctx.layout.repoDir ("refs/heads/" ++ defaultBranch) with
      | .ok s => pure s
      | .error e => return .error s!"cannot resolve local default branch '{defaultBranch}': {reprStr e}"
    let blob ← match ← Git.readTrustedRegularBlob {} ctx.layout.repoDir sha repoConfigFileName with
      | .ok b => pure b
      | .error e => return .error s!"trusted {repoConfigFileName} missing or non-regular on {defaultBranch}: {reprStr e}"
    let digest ← match PolicyDigest.parse ("git-blob:" ++ blob.blobOid) with
      | .ok d => pure d
      | .error e => return .error (reprStr e)
    let tplReg ←
      match Git.extractPrTemplatePathFromYaml blob.content with
      | none => pure false
      | some tp =>
        match ← Git.readTrustedRegularBlob {} ctx.layout.repoDir sha tp with
        | .ok _ => pure true
        | .error _ => pure false
    let trustCtx : RepoConfigTrustContext :=
      { fromTrustedDefaultBranch := true
        repo := ctx.repoId
        trustedDefaultBranch := defaultBranch
        trustedCommitSha := sha
        configDigest := digest
        prTemplateRegularBlob := tplReg }
    match decodeRepoConfigYaml trustCtx (.content blob.content) with
    | .ok dec => return .ok (sha, dec.policy.digest)
    | .error e => return .error s!"trusted {repoConfigFileName} decode failed: {reprStr e}"

def runInit (opts : InitOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let repoRoot ← match ← Context.findRepoRoot opts.repoPath with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok none => return ← Format.emitError opts.json nofileLimit? exitFailed "not inside a git repository (pass --repo <path>)"
    | .ok (some r) => pure r
  let ctx ← match ← Context.resolveRepoContextFast repoRoot opts.upstreamRemote with
    | .ok c => pure c
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let defaultBranch ← match ← Context.detectDefaultBranch ctx opts.defaultBranch with
    | .ok b => pure b
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let driverPaths ← match Driver.resolveDriverPaths vandvHome ctx.repoId with
    | .ok p => pure p
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed e.describe
  let gatePushDir ← match Context.resolveGatePushDir vandvHome ctx.repoId with
    | .ok d => pure d
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  match ← Posix.mkdir0700 driverPaths.vandvHome true with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"mkdir0700 VANDV_HOME failed: {reprStr e}"
  | .ok () =>
    match ← Posix.checkLocalFs driverPaths.vandvHome with
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"VANDV_HOME must reside on a local filesystem: {reprStr e}"
    | .ok () => pure ()
  let gatesParent := Context.joinCliPath driverPaths.vandvHome "gates"
  for dir in [driverPaths.reposDir, driverPaths.worktreesRootDir, driverPaths.worktreeParentDir, gatesParent] do
    match ← Posix.mkdir0700 dir true with
    | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"mkdir0700 {dir} failed: {reprStr e}"
    | .ok () => pure ()
  match ← Git.initBareGateRepo {} driverPaths.bareGateDir with
  | .error e => return ← Format.emitError opts.json nofileLimit? exitFailed s!"init bare worktree repo failed: {reprStr e}"
  | .ok () => pure ()
  let absGateDir ← match ← initPushGateBareRepo gatePushDir with
    | .ok d => pure d
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let hookPath ← match ← installPreReceiveHook absGateDir driverPaths.vandvHome ctx.repoId defaultBranch with
    | .ok p => pure p
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  match ← configureGateRemoteSafe ctx.layout.repoDir opts.gateRemote absGateDir with
  | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  | .ok () => pure ()
  let (trustedSha, policyDigest) ← match ← verifyTrustedConfigBootstrap driverPaths.vandvHome driverPaths.bareGateDir ctx defaultBranch with
    | .ok v => pure v
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let payload : JsonValue :=
    .obj
      [ ("ok", .bool true)
      , ("repo", .str ctx.repoId.value)
      , ("default_branch", .str defaultBranch)
      , ("gate_remote", .str opts.gateRemote)
      , ("gate_repo", .str absGateDir)
      , ("worktree_repo", .str driverPaths.bareGateDir)
      , ("hook_path", .str hookPath)
      , ("trusted_commit_sha", .str trustedSha.value)
      , ("policy_digest", .str policyDigest.value) ]
  Format.emitView opts.json payload
  return exitOk

structure PushRefUpdate where
  oldRev : String
  newRev : String
  refName : String
  deriving @[expose] DecidableEq, @[expose] Repr

def parsePreReceiveLine (rawLine : String) : Except String (Option PushRefUpdate) :=
  let t := trimStr rawLine
  if t.isEmpty then
    .ok none
  else
    match splitWhitespaceFields t with
    | [oldRev, newRev, refName] => .ok (some { oldRev, newRev, refName })
    | _ => .error s!"malformed pre-receive stdin line: '{sanitizeTerminalText t}'"

def parsePreReceiveStdin (raw : String) : Except String (List PushRefUpdate) := do
  let mut updates : List PushRefUpdate := []
  for line in raw.splitOn "\n" do
    match parsePreReceiveLine line with
    | .error e => throw e
    | .ok none => pure ()
    | .ok (some u) => updates := updates ++ [u]
  if updates.isEmpty then
    throw "admit-push received empty ref update list on stdin"
  return updates

def readAllStdin (maxBytes : Nat := 1048576) : IO (Except String String) := do
  let stdin ← IO.getStdin
  let rec go (acc : String) : Nat → IO (Except String String)
    | 0 => return .error "stdin exceeded maximum pre-receive line cap"
    | fuel + 1 => do
      let line ← stdin.getLine
      if line.isEmpty then
        return .ok acc
      else
        let next := acc ++ line
        if next.utf8ByteSize > maxBytes then
          return .error "stdin exceeded maximum byte cap"
        else
          go next fuel
  go "" 4096

def checkNestedPushContext : IO (Except String Unit) := do
  match ← Context.checkNestedGateContext with
  | some why => return .error s!"nested gate push refused ({why})"
  | none => return .ok ()

def runQuarantineGitCheck (gateDir : String) (args : Array String) : IO (Except String (Int32 × String)) := do
  let gitExe ← match ← Agent.resolveExecutable "git" with
    | .ok p => pure p
    | .error e => return .error s!"git not found: {reprStr e}"
  let pathVal := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  let mut env : Array String :=
    #[ "PATH=" ++ pathVal,
       "LC_ALL=C",
       "GIT_TERMINAL_PROMPT=0",
       "GIT_CONFIG_NOSYSTEM=1",
       "GIT_CONFIG_GLOBAL=/dev/null",
       "GIT_NO_REPLACE_OBJECTS=1",
       "GIT_NO_LAZY_FETCH=1",
       "GIT_GRAFT_FILE=/dev/null" ]
  match ← IO.getEnv "GIT_OBJECT_DIRECTORY" with
  | some objDir =>
    let cleanObj := trimStr objDir
    if !cleanObj.isEmpty then
      let resolvedCand := if cleanObj.startsWith "/" then cleanObj else Context.joinCliPath gateDir cleanObj
      match ← Posix.resolveConfined gateDir resolvedCand with
      | .ok confinedObj => env := env.push ("GIT_OBJECT_DIRECTORY=" ++ confinedObj)
      | .error e => return .error s!"unconfined GIT_OBJECT_DIRECTORY refused: {reprStr e}"
  | none => pure ()
  match ← IO.getEnv "GIT_ALTERNATE_OBJECT_DIRECTORIES" with
  | some altDirs =>
    let parts := (altDirs.splitOn ":").filter (fun s => !(trimStr s).isEmpty)
    let mut confinedParts : List String := []
    for p in parts do
      let tp := trimStr p
      let resolvedCand := if tp.startsWith "/" then tp else Context.joinCliPath gateDir tp
      match ← Posix.resolveConfined gateDir resolvedCand with
      | .ok cp => confinedParts := confinedParts ++ [cp]
      | .error e => return .error s!"unconfined GIT_ALTERNATE_OBJECT_DIRECTORIES refused: {reprStr e}"
    if !confinedParts.isEmpty then
      env := env.push ("GIT_ALTERNATE_OBJECT_DIRECTORIES=" ++ String.intercalate ":" confinedParts)
  | none => pure ()
  let fullArgs := Git.neutralizationConfigArgs [] none ++ (#["--git-dir=" ++ gateDir] ++ args)
  let tmpBase ←
    match ← IO.getEnv "TMPDIR" with
    | none => pure "/tmp"
    | some raw =>
      if raw.isEmpty then
        pure "/tmp"
      else if Git.hasNulChar raw || hasForbiddenControl raw false || !raw.startsWith "/" then
        return .error s!"invalid TMPDIR '{sanitizeTerminalText raw}': must be an absolute control-free path"
      else
        let t := Context.stripTrailingSlashesCli raw
        if t == "/" || (t.splitOn "/").contains ".." then
          return .error s!"invalid TMPDIR '{sanitizeTerminalText raw}': must be an absolute control-free path"
        else
          pure t
  let pid ← Posix.getPid
  let ns ← IO.monoNanosNow
  let scratch := s!"{tmpBase}/vv-ap-{pid}-{ns}"
  match ← Posix.mkdir0700 scratch false with
  | .error e => return .error s!"admit-push scratch dir failed: {reprStr e}"
  | .ok () =>
    let outPath := scratch ++ "/out"
    let errPath := scratch ++ "/err"
    try
      match ← Posix.openFile0600 outPath true true, ← Posix.openFile0600 errPath true true with
      | .ok outFd, .ok errFd =>
        let res ← Posix.runPgid gitExe fullArgs false env gateDir (some outFd) (some errFd) 15000 1000
        let _ ← Posix.closeFd outFd
        let _ ← Posix.closeFd errFd
        match res with
        | .error e => return .error s!"git check failed: {reprStr e}"
        | .ok pr =>
          if pr.timedOut then return .error "git object/ancestry verification timed out"
          let outTxt ← try IO.FS.readFile (System.FilePath.mk outPath) catch _ => pure ""
          return .ok (pr.exitCode, trimStr outTxt)
      | .ok outFd, .error e =>
        let _ ← Posix.closeFd outFd
        return .error s!"open err capture failed: {reprStr e}"
      | .error e, .ok errFd =>
        let _ ← Posix.closeFd errFd
        return .error s!"open out capture failed: {reprStr e}"
      | .error e, .error _ =>
        return .error s!"open capture files failed: {reprStr e}"
    finally
      try IO.FS.removeDirAll (System.FilePath.mk scratch) catch _ => pure ()

def verifyPushUpdateCommitAndAncestry
    (gateDir : String)
    (oldRev : String)
    (newSha : CommitSha) : IO (Except String Unit) := do
  let layout ← match ← Git.resolveAndScanRepo {} gateDir with
    | .ok l => pure l
    | .error e => return .error s!"invalid gate repo '{gateDir}': {reprStr e}"
  let confinedGate ← match ← Posix.resolveConfined "/" layout.gitDir with
    | .ok p => pure p
    | .error e => return .error s!"invalid --gate-dir '{gateDir}': {reprStr e}"
  match ← runQuarantineGitCheck confinedGate #["cat-file", "-t", newSha.value] with
  | .error e => return .error e
  | .ok (rc, objType) =>
    if rc != 0 || objType != "commit" then
      return .error s!"refusing push: object {newSha.value} is not a valid commit"
  if oldRev != nullCommitShaStr then
    let oldSha ← match CommitSha.parse oldRev with
      | .ok s => pure s
      | .error e => return .error s!"invalid oldrev '{oldRev}': {reprStr e}"
    match ← runQuarantineGitCheck confinedGate #["merge-base", "--is-ancestor", oldSha.value, newSha.value] with
    | .error e => return .error e
    | .ok (0, _) => return .ok ()
    | .ok (1, _) =>
      return .error s!"invalid ancestry (non-fast-forward): {oldSha.value} is not an ancestor of {newSha.value}"
    | .ok (rc, _) =>
      return .error s!"ancestry verification failed (git exit {rc})"
  else
    return .ok ()

def validateSinglePushUpdate
    (vandvHome : String)
    (repoId : RepoId)
    (defaultBranch : String)
    (gateDir : String)
    (u : PushRefUpdate) : IO (Except String (BranchRef × CommitSha)) := do
  if !u.refName.startsWith "refs/heads/" then
    return .error s!"refusing non-branch ref '{u.refName}' (only refs/heads/* feature branches may be staged)"
  if u.newRev == nullCommitShaStr then
    return .error s!"refusing branch deletion push on '{u.refName}' through gate hook"
  let newSha ← match CommitSha.parse u.newRev with
    | .ok s => pure s
    | .error e => return .error s!"invalid commit sha '{u.newRev}': {reprStr e}"
  if u.oldRev != nullCommitShaStr then
    match CommitSha.parse u.oldRev with
    | .ok _ => pure ()
    | .error e => return .error s!"invalid oldrev sha '{u.oldRev}': {reprStr e}"
  let branchRef ← match BranchRef.parse u.refName defaultBranch with
    | .ok b => pure b
    | .error (.defaultBranchForbidden b) =>
      return .error s!"refusing direct push to default branch '{b}'"
    | .error e =>
      return .error s!"invalid branch ref '{u.refName}': {reprStr e}"
  match ← verifyPushUpdateCommitAndAncestry gateDir u.oldRev newSha with
  | .error e => return .error e
  | .ok () => pure ()
  match ← Locks.probeBranchStatusWithLiveness vandvHome repoId branchRef.branch with
  | .error e => return .error s!"failed probing SQLite WAL branch state: {reprStr e}"
  | .ok probe =>
    match probe.observed with
    | .idle | .terminal => return .ok (branchRef, newSha)
    | .working | .parked | .dead =>
      let ridStr := (probe.status.bind (·.runId)).map (·.value) |>.getD "unknown"
      return .error s!"refusing push on '{branchRef.branch}': non-terminal run '{ridStr}' is '{probe.observed.wireName}' (inspect via 'vandv status')"

def runAdmitPush (opts : AdmitPushOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  match ← checkNestedPushContext with
  | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  | .ok () => pure ()
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let rawStdin ← match ← readAllStdin with
    | .ok s => pure s
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let updates ← match parsePreReceiveStdin rawStdin with
    | .ok us => pure us
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let defaultBranch := opts.defaultBranch.getD "main"
  let (repoId, gateDir) ←
    match opts.repoId with
    | some raw =>
      let rid ← match RepoId.parse raw with
        | .ok r => pure r
        | .error e => return ← Format.emitError opts.json nofileLimit? exitUsage s!"invalid --repo-id: {reprStr e}"
      let gd ←
        match opts.gateDir with
        | some g =>
          let tg := trimStr g
          if tg.isEmpty then
            return ← Format.emitError opts.json nofileLimit? exitUsage "--gate-dir must not be empty"
          else
            pure tg
        | none =>
          match ← Context.findRepoRoot none with
          | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
          | .ok (some root) => pure root
          | .ok none =>
            match Context.resolveGatePushDir vandvHome rid with
            | .ok d => pure d
            | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
      pure (rid, gd)
    | none =>
      let root ← match ← Context.findRepoRoot opts.gateDir with
        | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
        | .ok none => return ← Format.emitError opts.json nofileLimit? exitFailed "admit-push requires --repo-id or a git repo"
        | .ok (some r) => pure r
      let ctx ← match ← Context.resolveRepoContextFast root "origin" with
        | .ok c => pure c
        | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
      pure (ctx.repoId, root)
  let mut staged : List (BranchRef × CommitSha) := []
  for u in updates do
    match ← validateSinglePushUpdate vandvHome repoId defaultBranch gateDir u with
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
    | .ok pair => staged := staged ++ [pair]
  if opts.json then
    let items := staged.map fun (br, sha) =>
      .obj [("branch", .str br.branch), ("commit", .str sha.value), ("next_command", .str "vandv run")]
    Format.emitView true (.obj
      [ ("ok", .bool true)
      , ("repo", .str repoId.value)
      , ("staged", .arr items)
      , ("prompt", .str "Run 'vandv run'") ])
  else
    for (br, sha) in staged do
      let shortSha := String.ofList (sha.value.toList.take 12)
      IO.println s!"vandv: staged refs/heads/{br.branch} ({shortSha}). Run 'vandv run'"
  return exitOk

end VandVCLI.Hook
