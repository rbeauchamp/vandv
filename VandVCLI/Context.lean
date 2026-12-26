module

public import Std.Time.DateTime.Timestamp
public import VandVShell

open VandVCore
open VandVShell

public section

namespace VandVCLI.Context

def currentWallClockMs : IO Nat := do
  let ts ← Std.Time.Timestamp.now
  let ms := ts.toMillisecondsSinceUnixEpoch.val
  if ms > 0 then
    return ms.toNat
  else
    IO.monoMsNow

def stripTrailingSlashesCli (p : String) : String :=
  if p.isEmpty then ""
  else
    let rev := p.toList.reverse.dropWhile (· == '/')
    if rev.isEmpty then "/" else String.ofList rev.reverse

def joinCliPath (base rel : String) : String :=
  let b := stripTrailingSlashesCli base
  if b == "/" then "/" ++ rel
  else if b.isEmpty then rel
  else b ++ "/" ++ rel

def resolveVandvHomeCli : IO (Except String String) := do
  match ← Admit.resolveVandVHome with
  | .ok h => return .ok h
  | .error e => return .error e.format

def resolveGatePushDir (vandvHome : String) (repo : RepoId) : Except String String := do
  let repoKey ← match Locks.repoLockKey repo with
    | .ok k => .ok k
    | .error e => .error s!"lock key error: {reprStr e}"
  let cleanHome := stripTrailingSlashesCli vandvHome
  .ok (joinCliPath (joinCliPath cleanHome "gates") (repoKey ++ ".git"))

def sanitizeIdSegment (raw fallback : String) (maxLen : Nat := 40) : String :=
  let cleaned := String.ofList ((trimStr raw).toList.map fun c =>
    if isAsciiLetter c || isAsciiDigit c || c == '-' || c == '_' || c == '.' then c else '-')
  let trimmed := String.ofList ((cleaned.toList.dropWhile (fun c => c == '-' || c == '.')).reverse.dropWhile (fun c => c == '-' || c == '.') |>.reverse)
  let capped := String.ofList (trimmed.toList.take maxLen)
  if capped.isEmpty || capped == "." || capped == ".." then fallback else capped

def resolveDefaultOwnerActor : IO ActorId := do
  let user? ← IO.getEnv "USER"
  let logname? ← IO.getEnv "LOGNAME"
  let raw :=
    match user? with
    | some u => if (trimStr u).isEmpty then (logname?.getD "owner") else u
    | none =>
      match logname? with
      | some u => if (trimStr u).isEmpty then "owner" else u
      | none => "owner"
  let candidate := sanitizeIdSegment raw "owner" 64
  match ActorId.parse candidate with
  | .ok a => return a
  | .error _ =>
    match ActorId.parse "owner" with
    | .ok a => return a
    | .error _ => throw (IO.userError "failed to parse fallback owner actor")

def resolveOwnership (repo : RepoId) (explicitOwners : List String) (humanOnly : Bool := false) :
    IO (Except String RepoOwnership) := do
  if explicitOwners.isEmpty then
    let defOwner ← resolveDefaultOwnerActor
    return .ok { repo := repo, owners := NonEmptyList.singleton defOwner, humanOnlyGovernance := humanOnly }
  else
    match decodeActorList "owners" explicitOwners with
    | .ok nel => return .ok { repo := repo, owners := nel, humanOnlyGovernance := humanOnly }
    | .error e => return .error s!"invalid owner actor: {reprStr e}"

def parseActorOrDefault (explicit? : Option String) : IO (Except String ActorId) := do
  match explicit? with
  | none => return .ok (← resolveDefaultOwnerActor)
  | some raw =>
    match ActorId.parse raw with
    | .ok a => return .ok a
    | .error e => return .error s!"invalid actor '{raw}': {reprStr e}"

def resolveActorAndOwnership
    (repo : RepoId)
    (actorOpt? : Option String)
    (ownersOpt : List String)
    (humanOnly : Bool) : IO (Except String (ActorId × RepoOwnership)) := do
  let effectiveActor? := actorOpt?.orElse (fun _ => ownersOpt.head?)
  let actor ← match ← parseActorOrDefault effectiveActor? with
    | .ok a => pure a
    | .error e => return .error e
  let effectiveOwners :=
    if !ownersOpt.isEmpty then ownersOpt
    else match actorOpt? with
      | some a => [a]
      | none => []
  let ownership ← match ← resolveOwnership repo effectiveOwners humanOnly with
    | .ok o => pure o
    | .error e => return .error e
  return .ok (actor, ownership)

def nestedGateAncestryCommands : List String :=
  ["vandv", "no-mistakes"]

def checkNestedGateContext : IO (Option String) := do
  let markers ← Auth.collectNestedEnvMarkers
  match markers with
  | (k, _) :: _ => return some s!"{k} is set"
  | [] =>
    let selfPid ← Posix.getPid
    let chain ← Posix.procAncestry selfPid 64
    let strictAncestors := chain.filter fun p => p.pid != selfPid
    match Auth.findBlockedAncestor? nestedGateAncestryCommands System.Platform.isOSX strictAncestors with
    | some (info, tok) =>
      return some s!"nested gate ancestor process pid {info.pid} ({tok})"
    | none => return none

def findEnclosingGitRepoAux (cur : String) : Nat → IO (Option String)
  | 0 => pure none
  | fuel + 1 => do
    let dotGit := joinCliPath cur ".git"
    match ← Posix.lstatPath dotGit with
    | .ok _ => return some cur
    | .error .notFound =>
      let headFile := joinCliPath cur "HEAD"
      let cfgFile := joinCliPath cur "config"
      match ← Posix.lstatPath headFile, ← Posix.lstatPath cfgFile with
      | .ok stH, .ok stC =>
        if stH.kind == .file && stC.kind == .file then return some cur
        else
          let parent := Posix.parentDirOf cur
          if parent.isEmpty || parent == cur then return none
          else findEnclosingGitRepoAux parent fuel
      | _, _ =>
        let parent := Posix.parentDirOf cur
        if parent.isEmpty || parent == cur then return none
        else findEnclosingGitRepoAux parent fuel
    | .error _ => return none

def findRepoRoot (explicitRepo? : Option String) : IO (Except String (Option String)) := do
  match explicitRepo? with
  | some p =>
    let t := trimStr p
    if t.isEmpty then return .error "--repo path must not be empty"
    return .ok (some t)
  | none =>
    let cwd ← IO.currentDir
    let found ← findEnclosingGitRepoAux (stripTrailingSlashesCli cwd.toString) 64
    return .ok found

def readHeadBranchFast (layout : Git.GitLayout) : IO (Option String) := do
  let headPath := joinCliPath layout.gitDir "HEAD"
  match ← Git.readUtf8FileNoFollowBounded headPath 4096 with
  | .error _ => return none
  | .ok raw =>
    let line := trimStr raw
    if line.startsWith "ref: refs/heads/" then
      let b := (line.dropPrefix "ref: refs/heads/").toString
      if b.isEmpty then return none else return some b
    else
      return none

def stripOptionalConfigQuotes (s : String) : String :=
  let t := trimStr s
  match t.toList with
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: midRev => String.ofList midRev.reverse
    | _ => t
  | _ => t

def extractRemoteUrlFromConfigRaw (rawCfg : String) (remoteName : String) : Option String :=
  let targetHeader := s!"[remote \"{remoteName}\"]"
  let lines := rawCfg.splitOn "\n"
  let rec go (inSection : Bool) : List String → Option String
    | [] => none
    | rawLine :: rest =>
      let line := trimStr rawLine
      if line.startsWith "[" then
        go (line == targetHeader) rest
      else if inSection && (line.startsWith "url " || line.startsWith "url=" || line.startsWith "url\t") then
        match line.splitOn "=" with
        | _ :: firstVal :: more =>
          let val := stripOptionalConfigQuotes (String.intercalate "=" (firstVal :: more))
          if val.isEmpty then go inSection rest else some val
        | _ => go inSection rest
      else
        go inSection rest
  go false lines

def stripGitSuffix (s : String) : String :=
  if s.endsWith ".git" && s.length > 4 then
    String.ofList (s.toList.take (s.length - 4))
  else
    s

def parseRemoteUrlInfo (url : String) : Option (String × String × Git.TrustedTransport) :=
  let u := trimStr url
  let uLow := asciiLower u
  if uLow.startsWith "https://" then
    let after := String.ofList (u.toList.drop 8)
    match after.splitOn "/" with
    | hostPart :: owner :: repoPart :: _ =>
      let host := match hostPart.splitOn "@" with | [_, h] => h | _ => hostPart
      let slug := owner ++ "/" ++ stripGitSuffix repoPart
      if Host.isValidOwnerRepo slug then some (host, slug, .https) else none
    | _ => none
  else if uLow.startsWith "ssh://" then
    let after := String.ofList (u.toList.drop 6)
    match after.splitOn "/" with
    | hostPart :: owner :: repoPart :: _ =>
      let hostNoUser := match hostPart.splitOn "@" with | [_, h] => h | _ => hostPart
      let host := match hostNoUser.splitOn ":" with | h :: _ => h | [] => hostNoUser
      let slug := owner ++ "/" ++ stripGitSuffix repoPart
      if Host.isValidOwnerRepo slug then some (host, slug, .ssh) else none
    | _ => none
  else if Git.isValidScpSshRemote u then
    match u.splitOn ":" with
    | [hostPart, pathPart] =>
      let host := match hostPart.splitOn "@" with | [_, h] => h | _ => hostPart
      let trimmedPath := if pathPart.startsWith "/" then (pathPart.dropPrefix "/").toString else pathPart
      match trimmedPath.splitOn "/" with
      | owner :: repoPart :: _ =>
        let slug := owner ++ "/" ++ stripGitSuffix repoPart
        if Host.isValidOwnerRepo slug then some (host, slug, .ssh) else none
      | _ => none
    | _ => none
  else
    none

def deriveLocalRepoSlug (layout : Git.GitLayout) : String :=
  let base := sanitizeIdSegment (Auth.basenameOf layout.repoDir) "repo" 32
  let h8 := String.ofList ((Locks.sha256Hex layout.commonDir).toList.take 8)
  s!"local/{base}-{h8}"

structure RepoContext where
  layout : Git.GitLayout
  repoId : RepoId
  repoSlug : String
  forgeHost : String
  remoteName : String
  remoteUrl : Option String
  transports : List Git.TrustedTransport
  currentBranch : Option String
  deriving DecidableEq

def resolveRepoContextFast
    (repoDir : String)
    (remoteName : String := "origin") : IO (Except String RepoContext) := do
  let layout ← match ← Git.resolveAndScanRepo {} repoDir with
    | .ok l => pure l
    | .error e => return .error s!"git repository check failed: {reprStr e}"
  let branch? ← readHeadBranchFast layout
  let cfgPath := joinCliPath layout.commonDir "config"
  let remoteUrl? ←
    match ← Git.readUtf8FileNoFollowBounded cfgPath 262144 with
    | .ok rawCfg => pure (extractRemoteUrlFromConfigRaw rawCfg remoteName)
    | .error _ => pure none
  let ghRepoEnv? ← IO.getEnv "GH_REPO"
  let (forgeHost, slug, transports) :=
    match remoteUrl? with
    | some url =>
      match parseRemoteUrlInfo url with
      | some (h, s, tr) => (h, s, [tr])
      | none =>
        let envSlug :=
          match ghRepoEnv? with
          | some r =>
            let tr := trimStr r
            if Host.isValidOwnerRepo tr then tr else deriveLocalRepoSlug layout
          | none => deriveLocalRepoSlug layout
        ("github.com", envSlug, [.file])
    | none =>
      let envSlug :=
        match ghRepoEnv? with
        | some r =>
          let tr := trimStr r
          if Host.isValidOwnerRepo tr then tr else deriveLocalRepoSlug layout
        | none => deriveLocalRepoSlug layout
      ("github.com", envSlug, [.file])
  match RepoId.parse slug with
  | .error e => return .error s!"invalid derived repo id '{slug}': {reprStr e}"
  | .ok repoId =>
    return .ok
      { layout := layout
        repoId := repoId
        repoSlug := slug
        forgeHost := forgeHost
        remoteName := remoteName
        remoteUrl := remoteUrl?
        transports := transports
        currentBranch := branch? }

def detectDefaultBranch (ctx : RepoContext) (override? : Option String) : IO (Except String String) := do
  match override? with
  | some raw =>
    let b := BranchRef.stripHeadsPrefix (trimStr raw)
    if isStrictToken b maxIdentifierBytes then return .ok b
    else return .error s!"invalid --default-branch '{raw}'"
  | none =>
    let symPath := joinCliPath ctx.layout.commonDir s!"refs/remotes/{ctx.remoteName}/HEAD"
    match ← Git.readUtf8FileNoFollowBounded symPath 1024 with
    | .ok raw =>
      let ln := trimStr raw
      let pre := s!"ref: refs/remotes/{ctx.remoteName}/"
      if ln.startsWith pre then
        let b := (ln.dropPrefix pre).toString
        if isStrictToken b maxIdentifierBytes then return .ok b
    | .error _ => pure ()
    for cand in ["main", "master"] do
      match ← Git.directRefTarget {} ctx.layout.repoDir ("refs/heads/" ++ cand) with
      | .ok (some _) => return .ok cand
      | _ => pure ()
    for cand in ["main", "master"] do
      match ← Git.directRefTarget {} ctx.layout.repoDir (s!"refs/remotes/{ctx.remoteName}/{cand}") with
      | .ok (some _) => return .ok cand
      | _ => pure ()
    return .ok "main"

def loadGlobalConfigReadOnly (vandvHome : String) : IO (Except String GlobalConfig) := do
  let cfgPath := joinCliPath vandvHome "config.yaml"
  match ← Agent.loadGlobalConfig cfgPath with
  | .ok c => return .ok c
  | .error e => return .error s!"global config error: {reprStr e}"

def admitConfigFromGlobal (vandvHome : String) (gcfg : GlobalConfig) : Admit.AdmitConfig :=
  let reservePolicy : Admit.ReservePolicy :=
    match gcfg.heavyWork.memoryReserveMiB with
    | some mib => .fixedBytes (mib * 1048576)
    | none => .halfPhysical
  let timeoutMs : Nat :=
    match gcfg.heavyWork.defaultTimeoutSec with
    | some sec => sec * 1000
    | none => Admit.defaultAdmitTimeoutMs
  { vandvHome := vandvHome
    reservePolicy := reservePolicy
    defaultTimeoutMs := timeoutMs }

def buildDriverConfig
    (vandvHome : String)
    (ctx : RepoContext)
    (gcfg : GlobalConfig)
    (callerPublishIntent : Bool := true)
    (prTitleOverride : Option String := none)
    (prSummaryOverride : Option String := none) : IO (Except String Driver.DriverConfig) := do
  let checker ← match ActorId.parse "vandv-checker" with
    | .ok a => pure a | .error e => return .error (reprStr e)
  let fixer ← match ActorId.parse "vandv-fixer" with
    | .ok a => pure a | .error e => return .error (reprStr e)
  let docEd ← match ActorId.parse "vandv-doc-editor" with
    | .ok a => pure a | .error e => return .error (reprStr e)
  let lintEd ← match ActorId.parse "vandv-lint-editor" with
    | .ok a => pure a | .error e => return .error (reprStr e)
  let fmtEd ← match ActorId.parse "vandv-formatter" with
    | .ok a => pure a | .error e => return .error (reprStr e)
  let ghCfg : GitHub.GitHubConfig :=
    { host := ctx.forgeHost
      repoSlug := ctx.repoSlug
      draft := gcfg.githubDraftPullRequests
      workDir := ctx.layout.repoDir }
  let host := GitHub.mkHost ghCfg (fun ms => IO.sleep (Admit.clampSleepMs ms))
  let harness := Agent.agyHarnessFromGlobalConfig gcfg
  return .ok
    { vandvHome := vandvHome
      sourceRepoDir := ctx.layout.repoDir
      remote := ctx.remoteName
      repoSlug := ctx.repoSlug
      transports := ctx.transports
      admitConfig := admitConfigFromGlobal vandvHome gcfg
      authConfig := { channel := .interactiveTty }
      authProbe := none
      harness := harness
      host := host
      checkerActor := checker
      fixerActor := fixer
      docEditorActor := docEd
      lintEditorActor := lintEd
      formatterActor := fmtEd
      callerPublishIntent := gcfg.publishIntent && callerPublishIntent
      prTitleOverride := prTitleOverride
      prSummaryOverride := prSummaryOverride
      nowMs := currentWallClockMs }

def generateRunId (branchName : String) : IO String := do
  let nowMs ← currentWallClockMs
  let pid ← Posix.getPid
  let rnd ← IO.rand 0 0xFFFF
  let slug := sanitizeIdSegment branchName "branch" 24
  return s!"run-{slug}-{nowMs}-{pid}-{rnd}"

def generateChangeSetId (branchName : String) (headSha : CommitSha) : IO String := do
  let nowMs ← currentWallClockMs
  let slug := sanitizeIdSegment branchName "branch" 24
  let h8 := String.ofList (headSha.value.toList.take 8)
  return s!"cs-{slug}-{h8}-{nowMs}"

def readRegularFileBoundedCli (path : String) (maxBytes : UInt64 := 1048576) :
    IO (Except String String) := do
  match ← Git.readUtf8FileNoFollowBounded path maxBytes with
  | .ok s => return .ok s
  | .error e => return .error s!"failed reading '{path}': {reprStr e}"

end VandVCLI.Context
