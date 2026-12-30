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

@[expose] def adoptPersistedOwnership (repo : RepoId) (persisted : RepoOwnership) (humanOnly : Bool) :
    RepoOwnership :=
  { repo := repo
    owners := persisted.owners
    humanOnlyGovernance := humanOnly || persisted.humanOnlyGovernance }

def inferPersistedOwnershipFromReadOnlyStore (ro : Store.ReadOnlyStore) (repo : RepoId) :
    IO (Except Store.StoreError (Option RepoOwnership)) := do
  match ← Store.loadLatestSnapshotFromDb ro.db repo with
  | .error e => return .error e
  | .ok (some snap) =>
    if snap.schemaVersion != currentSchemaVersion then
      return .error (.schemaMismatch s!"unsupported snapshot schema version {snap.schemaVersion}, expected {currentSchemaVersion}")
    else if snap.repo != repo || snap.state.ledger.repo != repo || snap.state.ledger.ownership.repo != repo then
      return .error (.schemaMismatch s!"persisted snapshot repo mismatch for '{repo.value}'")
    else
      return .ok (some snap.state.ledger.ownership)
  | .ok none =>
    match ← Store.loadJournalEntriesFromDb ro.db repo 0 with
    | .error e => return .error e
    | .ok entries =>
      match entries.findSome? fun e =>
        match e.event with
        | .enterChangeSet req => some (e.repo, req)
        | _ => none with
      | none => return .ok none
      | some (entryRepo, req) =>
        if entryRepo != repo || req.repo != repo || req.ownership.repo != repo then
          return .error (.schemaMismatch s!"persisted journal entry repo mismatch for '{repo.value}'")
        else
          return .ok (some req.ownership)

def loadPersistedOwnershipReadOnly (vandvHome : String) (repo : RepoId) :
    IO (Except String (Option RepoOwnership)) := do
  match ← Locks.inspectReadOnlyHome vandvHome with
  | .error e => return .error s!"inspect VANDV_HOME failed: {reprStr e}"
  | .ok none => return .ok none
  | .ok (some resolvedHome) =>
    let readRes ← Store.withReadOnlyStore resolvedHome Store.defaultDbFileName fun ro =>
      Store.withReadTx ro.db (inferPersistedOwnershipFromReadOnlyStore ro repo)
    match readRes with
    | .error .notFound => return .ok none
    | .error e => return .error s!"failed reading persisted ownership: {reprStr e}"
    | .ok own? => return .ok own?

def resolveOwnership
    (vandvHome : String)
    (repo : RepoId)
    (explicitOwners : List String)
    (humanOnly : Bool := false) : IO (Except String RepoOwnership) := do
  if explicitOwners.isEmpty then
    match ← loadPersistedOwnershipReadOnly vandvHome repo with
    | .error e => return .error e
    | .ok (some persisted) => return .ok (adoptPersistedOwnership repo persisted humanOnly)
    | .ok none =>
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
    (vandvHome : String)
    (repo : RepoId)
    (actorOpt? : Option String)
    (ownersOpt : List String)
    (humanOnly : Bool) : IO (Except String (ActorId × RepoOwnership)) := do
  let effectiveActor? := actorOpt?.orElse (fun _ => ownersOpt.head?)
  let actor ← match ← parseActorOrDefault effectiveActor? with
    | .ok a => pure a
    | .error e => return .error e
  if !ownersOpt.isEmpty then
    match ← resolveOwnership vandvHome repo ownersOpt humanOnly with
    | .ok ownership => return .ok (actor, ownership)
    | .error e => return .error e
  else
    match ← loadPersistedOwnershipReadOnly vandvHome repo with
    | .error e => return .error e
    | .ok (some persisted) =>
      return .ok (actor, adoptPersistedOwnership repo persisted humanOnly)
    | .ok none =>
      return .ok
        ( actor
        , { repo := repo
            owners := NonEmptyList.singleton actor
            humanOnlyGovernance := humanOnly } )

@[expose] def nestedGateAncestryCommands : List String :=
  ["vandv", "no-mistakes"]

@[expose] def evaluateNestedGateContext
    (selfPid : UInt32)
    (markers : List (String × String))
    (chain : List Posix.ProcInfo)
    (isSinglePath : Bool) : Option String :=
  match markers with
  | (k, _) :: _ => some s!"{k} is set"
  | [] =>
    match chain with
    | [] => some "process ancestry chain is empty"
    | first :: rest =>
      if first.pid != selfPid then
        some s!"ancestry head pid {first.pid} does not match self pid {selfPid}"
      else
        let strictAncestors := rest.filter fun p => p.pid != selfPid
        match Auth.findBlockedAncestor? nestedGateAncestryCommands isSinglePath strictAncestors with
        | some (info, tok) =>
          some s!"nested gate ancestor process pid {info.pid} ({tok})"
        | none =>
          if !Auth.ancestryChainReachesRoot chain then
            some s!"process ancestry chain is discontinuous or did not reach init root (depth {chain.length}, limit 64)"
          else
            none

def checkNestedGateContext : IO (Option String) := do
  let markers ← Auth.collectNestedEnvMarkers
  match markers with
  | (k, _) :: _ => return some s!"{k} is set"
  | [] =>
    let selfPid ← Posix.getPid
    let chain ← Posix.procAncestry selfPid 64
    return evaluateNestedGateContext selfPid [] chain true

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

@[expose] def extractRemoteUrlFromConfigRaw
    (rawCfg : String)
    (remoteName : String)
    (configPath : String := "<config>") : Option String :=
  if Git.hasNulChar rawCfg then
    none
  else
    let chars0 :=
      match rawCfg.toList with
      | c :: rest => if c.val == 0xFEFF then rest else c :: rest
      | [] => []
    let rec readKey (xs : List Char) (acc : List Char) : List Char × List Char :=
      match xs with
      | c :: rest =>
        if Git.isKeyNameChar c then readKey rest (c :: acc)
        else (acc.reverse, xs)
      | [] => (acc.reverse, [])
    let rec loop (fuel : Nat) (xs : List Char) (line : Nat)
        (curSec : Option (String × Option String)) (lastUrl? : Option String) : Option String :=
      match fuel with
      | 0 => lastUrl?
      | fuel' + 1 =>
        match xs with
        | [] => lastUrl?
        | '\r' :: '\n' :: rest => loop fuel' rest (line + 1) curSec lastUrl?
        | '\n' :: rest => loop fuel' rest (line + 1) curSec lastUrl?
        | '\r' :: rest => loop fuel' rest line curSec lastUrl?
        | ' ' :: rest | '\t' :: rest => loop fuel' rest line curSec lastUrl?
        | '#' :: rest | ';' :: rest => loop fuel' (Git.skipCommentToEol rest) line curSec lastUrl?
        | '[' :: rest =>
          match Git.parseConfigSectionHeaderWithSub configPath line rest with
          | .error _ => none
          | .ok (secLower, sub?, afterHeader) =>
            loop fuel' afterHeader line (some (secLower, sub?)) lastUrl?
        | c :: _ =>
          if !isAsciiLetter c then
            none
          else
            match curSec with
            | none => none
            | some (secLower, sub?) =>
              let (keyChars, afterKey) := readKey xs []
              let keyLower := asciiLower (String.ofList keyChars)
              let afterSpace := afterKey.dropWhile Git.isHorizSpace
              match afterSpace with
              | [] => lastUrl?
              | '\r' :: '\n' :: rest => loop fuel' rest (line + 1) curSec lastUrl?
              | '\n' :: rest => loop fuel' rest (line + 1) curSec lastUrl?
              | '#' :: rest | ';' :: rest =>
                loop fuel' (Git.skipCommentToEol rest) line curSec lastUrl?
              | '=' :: valStart =>
                match Git.parseConfigValue configPath line valStart with
                | .error _ => none
                | .ok (valTrimmed, nextLine, restAfterVal) =>
                  let nextUrl? :=
                    if secLower == "remote" && sub? == some remoteName &&
                       keyLower == "url" && !valTrimmed.isEmpty then
                      some valTrimmed
                    else
                      lastUrl?
                  loop fuel' restAfterVal nextLine curSec nextUrl?
              | _ => none
    loop (chars0.length + 2) chars0 1 none none

@[expose] def stripGitSuffix (s : String) : String :=
  if s.endsWith ".git" && s.length > 4 then
    String.ofList (s.toList.take (s.length - 4))
  else
    s

@[expose] def stripAuthorityUserAndPort (authority : String) : Option String :=
  let hostPort :=
    match authority.splitOn "@" with
    | [hp] => hp
    | [user, hp] => if user.isEmpty then "" else hp
    | _ => ""
  if hostPort.isEmpty then
    none
  else
    match hostPort.splitOn ":" with
    | [host] => if host.isEmpty then none else some host
    | [host, port] =>
      if !host.isEmpty && !port.isEmpty && port.toList.all isAsciiDigit then
        some host
      else
        none
    | _ => none

@[expose] def parseRemoteUrlInfo (url : String) : Option (String × String × Git.TrustedTransport) :=
  let u := trimStr url
  let uLow := asciiLower u
  if uLow.startsWith "https://" then
    let after := String.ofList (u.toList.drop 8)
    match after.splitOn "/" with
    | [hostPart, owner, repoPart] =>
      match stripAuthorityUserAndPort hostPart with
      | none => none
      | some host =>
        let slug := owner ++ "/" ++ stripGitSuffix repoPart
        if Host.isValidOwnerRepo slug then some (host, slug, .https) else none
    | _ => none
  else if uLow.startsWith "ssh://" then
    let after := String.ofList (u.toList.drop 6)
    match after.splitOn "/" with
    | [hostPart, owner, repoPart] =>
      match stripAuthorityUserAndPort hostPart with
      | none => none
      | some host =>
        let slug := owner ++ "/" ++ stripGitSuffix repoPart
        if Host.isValidOwnerRepo slug then some (host, slug, .ssh) else none
    | _ => none
  else if Git.isValidScpSshRemote u then
    match u.splitOn ":" with
    | [hostPart, pathPart] =>
      match stripAuthorityUserAndPort hostPart with
      | none => none
      | some host =>
        let trimmedPath := if pathPart.startsWith "/" then (pathPart.dropPrefix "/").toString else pathPart
        match trimmedPath.splitOn "/" with
        | [owner, repoPart] =>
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
  let baseUrl? ←
    match ← Git.readUtf8FileNoFollowBounded cfgPath 262144 with
    | .ok rawCfg => pure (extractRemoteUrlFromConfigRaw rawCfg remoteName cfgPath)
    | .error _ => pure none
  let wtCfgPath := joinCliPath layout.gitDir "config.worktree"
  let wtUrl? ←
    match ← Git.readUtf8FileNoFollowBounded wtCfgPath 262144 with
    | .ok rawWtCfg => pure (extractRemoteUrlFromConfigRaw rawWtCfg remoteName wtCfgPath)
    | .error _ => pure none
  let remoteUrl? := wtUrl?.orElse (fun _ => baseUrl?)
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

def admitConfigFromHeavyWork (vandvHome : String) (hw : HeavyWorkConfig) : Admit.AdmitConfig :=
  let ⟨memoryReserveMiB, defaultTimeoutSec⟩ := hw
  let reservePolicy : Admit.ReservePolicy :=
    match memoryReserveMiB with
    | some mib => .fixedBytes (mib * 1048576)
    | none => .halfPhysical
  let timeoutMs : Nat :=
    match defaultTimeoutSec with
    | some sec => sec * 1000
    | none => Admit.defaultAdmitTimeoutMs
  { vandvHome := vandvHome
    reservePolicy := reservePolicy
    defaultTimeoutMs := timeoutMs }

def admitConfigFromGlobal (vandvHome : String) (gcfg : GlobalConfig) : Admit.AdmitConfig :=
  admitConfigFromHeavyWork vandvHome gcfg.heavyWork

def buildDriverConfig
    (vandvHome : String)
    (ctx : RepoContext)
    (gcfg : GlobalConfig)
    (prTitleOverride : Option String := none) : IO (Except String Driver.DriverConfig) := do
  let ⟨harnessKind, antigravityCfg, publishIntent, heavyWork, githubDraftPullRequests⟩ := gcfg
  let admitCfg := admitConfigFromHeavyWork vandvHome heavyWork
  if admitCfg.defaultTimeoutMs == 0 || admitCfg.defaultTimeoutMs > Admit.maxDurationMs then
    return .error s!"heavy_work.default_timeout ({admitCfg.defaultTimeoutMs}ms) must be positive and <= {Admit.maxDurationMs}ms"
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
      draft := githubDraftPullRequests
      workDir := ctx.layout.repoDir }
  let host := GitHub.mkHost ghCfg (fun ms => IO.sleep (Admit.clampSleepMs ms))
  let harness :=
    match harnessKind with
    | .auto | .antigravity => Agent.mkAgyHarness (Agent.agyConfigFromHarness antigravityCfg)
  return .ok
    { vandvHome := vandvHome
      sourceRepoDir := ctx.layout.repoDir
      remote := ctx.remoteName
      repoSlug := ctx.repoSlug
      transports := ctx.transports
      admitConfig := admitCfg
      authConfig := { channel := .interactiveTty }
      authProbe := none
      harness := harness
      host := host
      checkerActor := checker
      fixerActor := fixer
      docEditorActor := docEd
      lintEditorActor := lintEd
      formatterActor := fmtEd
      callerPublishIntent := publishIntent
      prTitleOverride := prTitleOverride
      prSummaryOverride := none
      ciPollIntervalMs := 15000
      repoCommandTimeoutMs := admitCfg.defaultTimeoutMs
      agentTimeoutMs := admitCfg.defaultTimeoutMs.toUInt64
      maxDriverSteps := 512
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

theorem evaluateNestedGateContext_empty_failClosed :
    (evaluateNestedGateContext 42 [] [] true).isSome = true := rfl

theorem evaluateNestedGateContext_headMismatch_failClosed :
    (evaluateNestedGateContext 42 []
      [{ pid := 99, ppid := 1, command := "sh" }, { pid := 1, ppid := 0, command := "init" }]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_truncated_failClosed :
    (evaluateNestedGateContext 42 []
      [{ pid := 42, ppid := 10, command := "vandv" }]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_blockedAncestor_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "vandv" }
      , { pid := 10, ppid := 1, command := "no-mistakes" }
      , { pid := 1, ppid := 0, command := "init" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_cleanRoot_ok :
    evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "vandv" }
      , { pid := 10, ppid := 1, command := "sh" }
      , { pid := 1, ppid := 0, command := "init" } ]
      true = none := rfl

theorem evaluateNestedGateContext_shellWrappedVandvArgv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/sh", argv := #["/bin/sh", "/tmp/dir with space/vandv", "run"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_shellWrappedNoMistakesArgv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/sh", argv := #["/bin/sh", "/tmp/dir with space/no-mistakes", "axi", "run"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_emptyArgv0ShellWrappedVandv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/bash", argv := #["", "-o", "pipefail", "/tmp/dir with space/vandv", "run"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_zshShortFlagsVandv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/zsh", argv := #["/bin/zsh", "-O", "/tmp/dir with space/vandv", "run"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_zshGluedOptionVandv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/zsh", argv := #["/bin/zsh", "-ocorrectall", "/tmp/dir with space/vandv", "run"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_kshGluedOptionNoMistakes_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/ksh", argv := #["/bin/ksh", "-oerrexit", "/tmp/dir with space/no-mistakes"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_shPlusVandv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/sh", argv := #["/bin/sh", "+", "-e", "/tmp/dir with space/vandv"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_kshOptionalONoMistakes_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/ksh", argv := #["/bin/ksh", "-o", "-o", "errexit", "/tmp/no-mistakes"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_nodePostEvalPreloadVandv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/usr/local/bin/node", argv := #["node", "-e", "1", "--import=file:///tmp/vandv"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_perlLowerMMinusVandv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/usr/bin/perl", argv := #["perl", "-e", "", "-m-vandv=arg1"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_envSplitStringVarVandv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/usr/bin/env", argv := #["/usr/bin/env", "-S", "${X} /tmp/vandv"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_envUnknownLongGluedSVandv_failClosed :
    (evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/usr/bin/env", argv := #["/usr/bin/env", "--ignore-signal=PIPE", "-Svandv"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true).isSome = true := rfl

theorem evaluateNestedGateContext_benchScriptArgAllowed :
    evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := "/bin/sh", argv := #["/bin/sh", "-eu", "scripts/bench-nfr.sh", "--inner", "repo", "/path/to/vandv"] }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true = none := rfl

theorem extractRemoteUrl_caseWhitespaceCommentLastWins :
    extractRemoteUrlFromConfigRaw
      "[Remote  \"o\"]\nURL=https://a/b/c # x\nurl=https://a/b/d\n"
      "o" = some "https://a/b/d" := rfl

end VandVCLI.Context
