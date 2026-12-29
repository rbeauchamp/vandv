module

public import VandVCore
public import VandVShell.Posix

public section

namespace VandVShell.Git

inductive GitError where
  | dangerousConfigKey (path : String) (key : String) (line : Nat)
  | configUnreadable (path : String) (detail : String)
  | symlinkOrTraversalRefused (path : String) (detail : String)
  | invalidGitDir (path : String) (detail : String)
  | gitNotFound (detail : String)
  | invalidArgument (detail : String)
  | untrustedBlobMode (path : String) (mode : String)
  | blobNotFound (path : String)
  | outputTooLarge (actual : Nat) (limit : Nat)
  | invalidUtf8 (context : String)
  | commandFailed (exitCode : Int32) (stderr : String)
  | timedOut (timeoutMs : UInt64)
  | posixError (err : Posix.PosixError)
  | decodeError (err : VandVCore.DecodeError)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive TrustedTransport where
  | https
  | ssh
  | file
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def TrustedTransport.protocolName : TrustedTransport → String
  | .https => "https"
  | .ssh => "ssh"
  | .file => "file"

structure GitExecConfig where
  gitExeOverride : Option String := none
  sshExeOverride : Option String := none
  ghExeOverride : Option String := none
  operatorHomeOverride : Option String := none
  timeoutMs : UInt64 := 30000
  graceMs : UInt64 := 1000
  maxOutputBytes : UInt64 := 4194304
  maxBlobBytes : UInt64 := 1048576
  maxConfigBytes : UInt64 := 262144
  deriving @[expose] DecidableEq, @[expose] Repr

structure OperatorGitConfig where
  userName : Option String := none
  userEmail : Option String := none
  userSigningKey : Option String := none
  commitGpgSign : Bool := false
  gpgFormat : Option String := none
  gpgProgram : Option String := none
  gpgSshProgram : Option String := none
  gpgSshDefaultKeyCommand : Option String := none
  deriving @[expose] DecidableEq, @[expose] Repr

inductive GitAuthOverlay where
  | none
  | githubHttpsAuth
  | operatorSigning (opCfg : OperatorGitConfig)
  deriving @[expose] DecidableEq, @[expose] Repr

structure GitOutput where
  exitCode : Int32
  stdoutBytes : ByteArray
  stderr : String

structure GitLayout where
  repoDir : String
  gitDir : String
  commonDir : String
  isBare : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure TrustedBlob where
  path : String
  mode : String
  blobOid : String
  content : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure LoadedTrustedPolicy where
  trustedCommitSha : VandVCore.CommitSha
  configBlobOid : String
  decoded : VandVCore.DecodedRepoConfig
  prTemplateContent : Option String
  deriving DecidableEq

structure UpstreamCommitProbe where
  landedCommit : VandVCore.CommitSha
  commitExists : Bool
  isAncestorOrPinned : Bool
  deriving DecidableEq

inductive RefTxnOp where
  | create (fullRef : String) (newOid : VandVCore.CommitSha)
  | update (fullRef : String) (newOid : VandVCore.CommitSha) (expectedOldOid : Option VandVCore.CommitSha)
  | delete (fullRef : String) (expectedOldOid : VandVCore.CommitSha)
  | verify (fullRef : String) (expectedOldOid : Option VandVCore.CommitSha)
  deriving DecidableEq

@[expose] def hasNulChar (s : String) : Bool :=
  s.toList.contains (Char.ofNat 0)

@[expose] def isHorizSpace (c : Char) : Bool :=
  c == ' ' || c == '\t'

@[expose] def isSafeSshPathChar (c : Char) : Bool :=
  VandVCore.isAsciiLetter c || VandVCore.isAsciiDigit c ||
    c == '/' || c == '.' || c == '_' || c == '-' || c == '+' || c == '@'

@[expose] def quoteSafeExecPath (label exe : String) : Except GitError String :=
  if !exe.startsWith "/" || hasNulChar exe || VandVCore.hasForbiddenControl exe false then
    .error (.invalidArgument s!"invalid {label} executable path: {exe}")
  else if exe.toList.all isSafeSshPathChar then
    .ok exe
  else
    let escaped := String.intercalate "'\\''" (exe.splitOn "'")
    .ok ("'" ++ escaped ++ "'")

@[expose] def formatSshCommandValue (sshExe : String) : Except GitError String := do
  let quoted ← quoteSafeExecPath "ssh" sshExe
  .ok (quoted ++ " -o BatchMode=yes")

@[expose] def formatGhCredentialHelperValue (ghExe : String) : Except GitError String := do
  let quoted ← quoteSafeExecPath "gh" ghExe
  .ok ("!" ++ quoted ++ " auth git-credential")

@[expose] def isValidGitHubPathSegment (seg : String) : Bool :=
  !seg.isEmpty && seg != "." && seg != ".." &&
    seg.toList.all fun c =>
      VandVCore.isAsciiLetter c || VandVCore.isAsciiDigit c ||
        c == '-' || c == '_' || c == '.'

@[expose] def isTrustedGitHubHttpsUrl (rawUrl : String) : Bool :=
  if rawUrl.isEmpty || hasNulChar rawUrl || VandVCore.hasForbiddenControl rawUrl false ||
     rawUrl.toList.any isHorizSpace then
    false
  else
    let low := VandVCore.asciiLower rawUrl
    if !low.startsWith "https://" then
      false
    else
      let afterScheme := String.ofList (rawUrl.toList.drop 8)
      match afterScheme.splitOn "/" with
      | [hostPart, owner, repoPart] =>
        let hostLow := VandVCore.asciiLower hostPart
        let hostOk := hostLow == "github.com" || hostLow == "github.com:443"
        hostOk &&
          !owner.startsWith "-" && !owner.endsWith "-" &&
          isValidGitHubPathSegment owner &&
          isValidGitHubPathSegment repoPart
      | _ => false

@[expose] def isAllowedGpgFormat (fmt : String) : Bool :=
  let low := VandVCore.asciiLower fmt
  low == "openpgp" || low == "ssh" || low == "x509"

@[expose] def isSafeConfigScalar (s : String) : Bool :=
  !hasNulChar s && !VandVCore.hasForbiddenControl s false

@[expose] def operatorSigningConfigArgs (opCfg : OperatorGitConfig) : Array String :=
  if !opCfg.commitGpgSign then
    #[]
  else
    let fmt :=
      match opCfg.gpgFormat with
      | some f => if isAllowedGpgFormat f then VandVCore.asciiLower f else "openpgp"
      | none => "openpgp"
    let base : Array String :=
      #[ "-c", "commit.gpgsign=true",
         "-c", "gpg.format=" ++ fmt ]
    let withKey :=
      match opCfg.userSigningKey with
      | some k =>
        if !k.isEmpty && isSafeConfigScalar k then
          base |>.push "-c" |>.push ("user.signingkey=" ++ k)
        else base
      | none => base
    let withGpgProg :=
      match opCfg.gpgProgram with
      | some p =>
        if !p.isEmpty && isSafeConfigScalar p then
          withKey |>.push "-c" |>.push ("gpg.program=" ++ p)
        else withKey
      | none => withKey
    let withSshProg :=
      match opCfg.gpgSshProgram with
      | some p =>
        if !p.isEmpty && isSafeConfigScalar p then
          withGpgProg |>.push "-c" |>.push ("gpg.ssh.program=" ++ p)
        else withGpgProg
      | none => withGpgProg
    match opCfg.gpgSshDefaultKeyCommand with
    | some cmd =>
      if !cmd.isEmpty && isSafeConfigScalar cmd then
        withSshProg |>.push "-c" |>.push ("gpg.ssh.defaultKeyCommand=" ++ cmd)
      else withSshProg
    | none => withSshProg

@[expose] def operatorCommitIdentityEnv
    (opCfg : OperatorGitConfig)
    (fallbackName fallbackEmail : String) : List (String × String) :=
  let (name, email) :=
    match opCfg.userName, opCfg.userEmail with
    | some n, some e =>
      if !n.isEmpty && !e.isEmpty && isSafeConfigScalar n && isSafeConfigScalar e then
        (n, e)
      else
        (fallbackName, fallbackEmail)
    | _, _ => (fallbackName, fallbackEmail)
  [ ("GIT_AUTHOR_NAME", name)
  , ("GIT_AUTHOR_EMAIL", email)
  , ("GIT_COMMITTER_NAME", name)
  , ("GIT_COMMITTER_EMAIL", email) ]

@[expose] def operatorSigningOverlay (opCfg : OperatorGitConfig) : GitAuthOverlay :=
  if opCfg.commitGpgSign then .operatorSigning opCfg else .none

@[expose] def neutralizationConfigArgs
    (transports : List TrustedTransport := [])
    (sshExe? : Option String := none)
    (ghCredExe? : Option String := none) : Array String :=
  let sshCmdVal :=
    if transports.contains .ssh then
      match sshExe? with
      | some exe =>
        match formatSshCommandValue exe with
        | .ok cmd => cmd
        | .error _ => "/usr/bin/false"
      | none => "/usr/bin/false"
    else
      "/usr/bin/false"
  let base : Array String :=
    #[ "-c", "core.hooksPath=/dev/null",
       "-c", "core.fsmonitor=false",
       "-c", "core.sshCommand=" ++ sshCmdVal,
       "-c", "core.askPass=",
       "-c", "core.pager=cat",
       "-c", "core.gitProxy=",
       "-c", "core.alternateRefsCommand=",
       "-c", "core.useReplaceRefs=false",
       "-c", "core.commitGraph=false",
       "-c", "commit.gpgsign=false",
       "-c", "gc.auto=0",
       "-c", "maintenance.auto=false",
       "-c", "gc.recentObjectsHook=",
       "-c", "fetch.bundleURI=",
       "-c", "transfer.bundleURI=false",
       "-c", "promisor.acceptFromServer=none",
       "-c", "advice.graftFileDeprecated=false",
       "-c", "http.proxy=",
       "-c", "https.proxy=",
       "-c", "http.curloptResolve=",
       "-c", "http.sslVerify=true",
       "-c", "http.cookieFile=",
       "-c", "http.saveCookies=false",
       "-c", "credential.helper=",
       "-c", "diff.external=",
       "-c", "diff.ignoreSubmodules=none",
       "-c", "status.showUntrackedFiles=all",
       "-c", "submodule.recurse=false",
       "-c", "fetch.recurseSubmodules=no",
       "-c", "push.recurseSubmodules=no",
       "-c", "push.followTags=false",
       "-c", "core.untrackedCache=false",
       "-c", "core.ignorestat=false",
       "-c", "core.checkStat=default",
       "-c", "core.trustctime=true",
       "-c", "core.quotePath=false",
       "-c", "core.protectHFS=true",
       "-c", "core.protectNTFS=true",
       "-c", "protocol.allow=never" ]
  let withTransports :=
    transports.eraseDups.foldl
      (fun acc t => acc.push "-c" |>.push s!"protocol.{t.protocolName}.allow=always")
      base
  if transports.contains .https then
    match ghCredExe? with
    | some ghExe =>
      match formatGhCredentialHelperValue ghExe with
      | .ok helperVal =>
        withTransports |>.push "-c" |>.push ("credential.https://github.com.helper=" ++ helperVal)
      | .error _ => withTransports
    | none => withTransports
  else
    withTransports

@[expose] def allowedAmbientEnvKeys : List String :=
  ["PATH", "TMPDIR", "TZ", "USER", "LOGNAME"]

@[expose] def sshTransportAmbientEnvKeys : List String :=
  ["SSH_AUTH_SOCK", "HOME"]

@[expose] def httpsAuthAmbientEnvKeys : List String :=
  ["HOME", "XDG_CONFIG_HOME", "GH_CONFIG_DIR"]

@[expose] def allowedExtraEnvKeys : List String :=
  [ "GIT_AUTHOR_NAME",
    "GIT_AUTHOR_EMAIL",
    "GIT_AUTHOR_DATE",
    "GIT_COMMITTER_NAME",
    "GIT_COMMITTER_EMAIL",
    "GIT_COMMITTER_DATE" ]

@[expose] def forbiddenGitEnvKeys : List String :=
  [ "GIT_EXEC_PATH",
    "GIT_SSH_COMMAND",
    "GIT_SSH",
    "GIT_ASKPASS",
    "GIT_CONFIG_PARAMETERS",
    "GIT_CONFIG_COUNT",
    "GIT_CONFIG",
    "GIT_EXTERNAL_DIFF",
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_COMMON_DIR",
    "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_NO_REPLACE_OBJECTS",
    "GIT_REPLACE_REF_BASE",
    "GIT_NO_LAZY_FETCH",
    "GIT_GRAFT_FILE",
    "GIT_PAGER",
    "GIT_PROXY_COMMAND",
    "GIT_TEMPLATE_DIR",
    "GIT_CEILING_DIRECTORIES",
    "LD_PRELOAD",
    "LD_LIBRARY_PATH",
    "DYLD_INSERT_LIBRARIES",
    "DYLD_LIBRARY_PATH",
    "DYLD_FALLBACK_LIBRARY_PATH",
    "SSH_ASKPASS",
    "SSH_AUTH_SOCK",
    "GH_TOKEN",
    "GITHUB_TOKEN",
    "EDITOR",
    "VISUAL",
    "PAGER",
    "HTTP_PROXY",
    "HTTPS_PROXY",
    "ALL_PROXY",
    "http_proxy",
    "https_proxy",
    "all_proxy" ]

@[expose] def isForbiddenGitEnvKey (key : String) : Bool :=
  forbiddenGitEnvKeys.contains key ||
    key.startsWith "GIT_CONFIG_KEY_" ||
    key.startsWith "GIT_CONFIG_VALUE_"

@[expose] def buildScrubbedGitEnv
    (ambient : List (String × String))
    (cwd : String := "")
    (extraSafe : List (String × String) := [])
    (allowSshAuthEnv : Bool := false)
    (allowHttpsAuthEnv : Bool := false) : Except GitError (Array String) := do
  let mut env : Array String := #[]
  let mut hasPath := false
  for (k, v) in ambient do
    let allowBase := allowedAmbientEnvKeys.contains k && !isForbiddenGitEnvKey k
    let allowSsh :=
      allowSshAuthEnv &&
      sshTransportAmbientEnvKeys.contains k &&
      !v.isEmpty &&
      !VandVCore.hasForbiddenControl v false
    let allowHttps :=
      allowHttpsAuthEnv &&
      httpsAuthAmbientEnvKeys.contains k &&
      !isForbiddenGitEnvKey k &&
      !v.isEmpty &&
      !VandVCore.hasForbiddenControl v false
    if (allowBase || allowSsh || allowHttps) && !hasNulChar k && !hasNulChar v && !k.toList.contains '=' then
      if k == "PATH" then
        hasPath := true
      env := env.push s!"{k}={v}"
  if !hasPath then
    env := env.push "PATH=/usr/bin:/bin"
  env := env
    |>.push "GIT_TERMINAL_PROMPT=0"
    |>.push "GIT_CONFIG_NOSYSTEM=1"
    |>.push "GIT_CONFIG_GLOBAL=/dev/null"
    |>.push "GIT_NO_REPLACE_OBJECTS=1"
    |>.push "GIT_NO_LAZY_FETCH=1"
    |>.push "GIT_GRAFT_FILE=/dev/null"
    |>.push "GIT_OPTIONAL_LOCKS=0"
    |>.push "GIT_EDITOR=true"
    |>.push "GIT_SEQUENCE_EDITOR=true"
    |>.push "LC_ALL=C"
  if cwd.startsWith "/" && !hasNulChar cwd then
    env := env.push s!"PWD={cwd}"
  for (k, v) in extraSafe do
    if !allowedExtraEnvKeys.contains k || isForbiddenGitEnvKey k || hasNulChar k || hasNulChar v || k.toList.contains '=' then
      throw (.invalidArgument s!"forbidden or unsupported git env override: {k}")
    env := env.push s!"{k}={v}"
  return env

@[expose] def allowedNoSubsectionCoreKeys : List String :=
  [ "filemode",
    "bare",
    "logallrefupdates",
    "ignorecase",
    "precomposeunicode",
    "autocrlf",
    "safecrlf",
    "eol",
    "symlinks",
    "quotepath",
    "longpaths",
    "untrackedcache",
    "splitindex",
    "preloadindex",
    "fscache",
    "commentchar",
    "abbrev",
    "bigfilethreshold",
    "compression",
    "loosecompression",
    "packedgitlimit",
    "packedgitwindowsize",
    "deltabasecachelimit" ]

@[expose] def isAllowedConfigKey
    (sectionLower : String)
    (hasSubsection : Bool)
    (keyLower : String)
    (valueTrimmed : String)
    (allowedWorktreeTarget? : Option String := none) : Bool :=
  if !hasSubsection then
    match sectionLower with
    | "core" =>
      if keyLower == "repositoryformatversion" then
        valueTrimmed == "0" || valueTrimmed == "1"
      else if keyLower == "hookspath" then
        valueTrimmed == "/dev/null"
      else if keyLower == "protecthfs" || keyLower == "protectntfs" then
        valueTrimmed == "true"
      else if keyLower == "worktree" then
        match allowedWorktreeTarget? with
        | some expected => !expected.isEmpty && valueTrimmed == expected
        | none => false
      else
        allowedNoSubsectionCoreKeys.contains keyLower
    | "extensions" =>
      if keyLower == "objectformat" then
        valueTrimmed == "sha1" || valueTrimmed == "sha256"
      else if keyLower == "worktreeconfig" then
        valueTrimmed == "true" || valueTrimmed == "false"
      else
        false
    | "user" =>
      keyLower == "name" || keyLower == "email" || keyLower == "signingkey"
    | "commit" =>
      keyLower == "gpgsign" || keyLower == "verbose"
    | "tag" =>
      keyLower == "gpgsign" || keyLower == "forcesignannotated"
    | "gpg" =>
      keyLower == "format" && (valueTrimmed == "openpgp" || valueTrimmed == "ssh")
    | "init" =>
      keyLower == "defaultbranch"
    | "pull" =>
      keyLower == "rebase" || keyLower == "ff"
    | "push" =>
      keyLower == "default" || keyLower == "autosetupremote" || keyLower == "followtags"
    | "fetch" =>
      keyLower == "prune" || keyLower == "prunetags"
    | "merge" =>
      keyLower == "ff" || keyLower == "conflictstyle"
    | "rebase" =>
      keyLower == "autostash" || keyLower == "autosquash" || keyLower == "updaterefs"
    | "rerere" =>
      keyLower == "enabled"
    | _ => false
  else
    match sectionLower with
    | "remote" =>
      [ "url", "pushurl", "fetch", "push", "tagopt", "prune", "prunetags",
        "mirror", "skipfetchall", "skipdefaultupdate" ].contains keyLower
    | "branch" =>
      [ "remote", "merge", "rebase", "description", "pushremote", "vscode-merge-base" ].contains keyLower
    | "submodule" =>
      keyLower == "active" || keyLower == "url"
    | _ => false

@[expose] def isDangerousConfigKey
    (sectionLower : String)
    (hasSubsection : Bool)
    (keyLower : String)
    (valueTrimmed : String)
    (allowedWorktreeTarget? : Option String := none) : Bool :=
  !isAllowedConfigKey sectionLower hasSubsection keyLower valueTrimmed allowedWorktreeTarget?

@[expose] def isSectionNameChar (c : Char) : Bool :=
  VandVCore.isAsciiLetter c || VandVCore.isAsciiDigit c || c == '-'

@[expose] def isKeyNameChar (c : Char) : Bool :=
  VandVCore.isAsciiLetter c || VandVCore.isAsciiDigit c || c == '-'

@[expose] def skipCommentToEol : List Char → List Char
  | [] => []
  | '\n' :: rest => '\n' :: rest
  | _ :: rest => skipCommentToEol rest

@[expose] def parseConfigSectionHeaderWithSub (configPath : String) (line : Nat) (cs : List Char) :
    Except GitError (String × Option String × List Char) :=
  let rec readSec (xs : List Char) (acc : List Char) : List Char × List Char :=
    match xs with
    | c :: rest =>
      if isSectionNameChar c then readSec rest (c :: acc)
      else (acc.reverse, xs)
    | [] => (acc.reverse, [])
  let rec readQuotedSub (xs : List Char) (acc : List Char) : Except GitError (String × List Char) :=
    match xs with
    | [] => .error (.configUnreadable configPath s!"unclosed subsection quote at line {line}")
    | '\n' :: _ => .error (.configUnreadable configPath s!"newline inside subsection quote at line {line}")
    | '\\' :: '\n' :: _ => .error (.configUnreadable configPath s!"newline escape inside subsection at line {line}")
    | '\\' :: '\r' :: '\n' :: _ => .error (.configUnreadable configPath s!"newline escape inside subsection at line {line}")
    | '\\' :: c :: rest => readQuotedSub rest (c :: acc)
    | '\\' :: [] => .error (.configUnreadable configPath s!"dangling escape in subsection at line {line}")
    | '"' :: rest => .ok (String.ofList acc.reverse, rest)
    | c :: rest => readQuotedSub rest (c :: acc)
  let rec readDotSub (xs : List Char) (acc : List Char) : Except GitError (String × List Char) :=
    match xs with
    | [] => .error (.configUnreadable configPath s!"unclosed legacy section header at line {line}")
    | '\n' :: _ => .error (.configUnreadable configPath s!"newline in section header at line {line}")
    | ']' :: rest => .ok (VandVCore.asciiLower (String.ofList acc.reverse), rest)
    | c :: rest =>
      if VandVCore.isAsciiLetter c || VandVCore.isAsciiDigit c || c == '-' || c == '.' then
        readDotSub rest (c :: acc)
      else
        .error (.configUnreadable configPath s!"invalid character in legacy section header at line {line}")
  let (secChars, afterSec) := readSec cs []
  if secChars.isEmpty then
    .error (.configUnreadable configPath s!"empty section name at line {line}")
  else
    let secLower := VandVCore.asciiLower (String.ofList secChars)
    match afterSec with
    | ']' :: rest => .ok (secLower, none, rest)
    | '.' :: rest =>
      match readDotSub rest [] with
      | .error e => .error e
      | .ok (sub, afterBracket) => .ok (secLower, some sub, afterBracket)
    | c :: rest =>
      if isHorizSpace c then
        let skipped := rest.dropWhile isHorizSpace
        match skipped with
        | '"' :: subStart =>
          match readQuotedSub subStart [] with
          | .error e => .error e
          | .ok (sub, afterQuote) =>
            match afterQuote.dropWhile isHorizSpace with
            | ']' :: afterBracket => .ok (secLower, some sub, afterBracket)
            | _ => .error (.configUnreadable configPath s!"expected ']' after subsection at line {line}")
        | _ => .error (.configUnreadable configPath s!"expected quoted subsection at line {line}")
      else
        .error (.configUnreadable configPath s!"unexpected character in section header at line {line}")
    | [] => .error (.configUnreadable configPath s!"unclosed section header at line {line}")

@[expose] def parseConfigSectionHeader (configPath : String) (line : Nat) (cs : List Char) :
    Except GitError (String × Bool × List Char) :=
  match parseConfigSectionHeaderWithSub configPath line cs with
  | .error e => .error e
  | .ok (secLower, sub?, rest) => .ok (secLower, sub?.isSome, rest)

@[expose] def parseConfigValue (configPath : String) (startLine : Nat) (cs : List Char) :
    Except GitError (String × Nat × List Char) :=
  let rec go (fuel : Nat) (xs : List Char) (line : Nat) (inQuotes : Bool) (started : Bool)
      (pendingSpaceRev : List Char) (acc : List Char) :
      Except GitError (String × Nat × List Char) :=
    match fuel with
    | 0 => .error (.configUnreadable configPath s!"config value scan fuel exhausted at line {startLine}")
    | fuel' + 1 =>
      match xs with
      | [] =>
        if inQuotes then
          .error (.configUnreadable configPath s!"unclosed double quote in value at line {startLine}")
        else
          .ok (String.ofList acc.reverse, line, [])
      | '\r' :: '\n' :: rest =>
        if inQuotes then
          .error (.configUnreadable configPath s!"unescaped newline inside quoted value at line {line}")
        else
          .ok (String.ofList acc.reverse, line + 1, rest)
      | '\n' :: rest =>
        if inQuotes then
          .error (.configUnreadable configPath s!"unescaped newline inside quoted value at line {line}")
        else
          .ok (String.ofList acc.reverse, line + 1, rest)
      | '\\' :: '\r' :: '\n' :: rest =>
        go fuel' rest (line + 1) inQuotes started pendingSpaceRev acc
      | '\\' :: '\n' :: rest =>
        go fuel' rest (line + 1) inQuotes started pendingSpaceRev acc
      | '\\' :: c :: rest =>
        let decoded :=
          match c with
          | 'n' => '\n'
          | 't' => '\t'
          | 'b' => Char.ofNat 8
          | '"' => '"'
          | '\\' => '\\'
          | other => other
        go fuel' rest line inQuotes true [] (decoded :: (pendingSpaceRev ++ acc))
      | '\\' :: [] =>
        .error (.configUnreadable configPath s!"dangling backslash at EOF at line {line}")
      | '"' :: rest =>
        go fuel' rest line (!inQuotes) true [] (pendingSpaceRev ++ acc)
      | '#' :: rest =>
        if inQuotes then
          go fuel' rest line true true [] ('#' :: (pendingSpaceRev ++ acc))
        else
          .ok (String.ofList acc.reverse, line, skipCommentToEol rest)
      | ';' :: rest =>
        if inQuotes then
          go fuel' rest line true true [] (';' :: (pendingSpaceRev ++ acc))
        else
          .ok (String.ofList acc.reverse, line, skipCommentToEol rest)
      | c :: rest =>
        if !inQuotes && isHorizSpace c then
          if started then
            go fuel' rest line false true (c :: pendingSpaceRev) acc
          else
            go fuel' rest line false false [] acc
        else
          go fuel' rest line inQuotes true [] (c :: (pendingSpaceRev ++ acc))
  go (cs.length + 2) cs startLine false false [] []

@[expose] def scanGitConfigContentWithWorktrees
    (configPath : String)
    (raw : String)
    (collectWorktree : Bool := false) : Except GitError (List (String × Nat)) :=
  if hasNulChar raw then
    .error (.configUnreadable configPath "NUL byte forbidden in git config")
  else
    let chars0 :=
      match raw.toList with
      | c :: rest => if c.val == 0xFEFF then rest else c :: rest
      | [] => []
    let rec readKey (xs : List Char) (acc : List Char) : List Char × List Char :=
      match xs with
      | c :: rest =>
        if isKeyNameChar c then readKey rest (c :: acc)
        else (acc.reverse, xs)
      | [] => (acc.reverse, [])
    let checkEntry (secLower : String) (hasSub : Bool) (keyLower : String) (valTrimmed : String)
        (rendered : String) (line : Nat) (wtsRev : List (String × Nat)) :
        Except GitError (List (String × Nat)) :=
      if collectWorktree && secLower == "core" && !hasSub && keyLower == "worktree" then
        .ok ((valTrimmed, line) :: wtsRev)
      else if isDangerousConfigKey secLower hasSub keyLower valTrimmed none then
        .error (.dangerousConfigKey configPath rendered line)
      else
        .ok wtsRev
    let rec loop (fuel : Nat) (xs : List Char) (line : Nat) (curSec : Option (String × Bool))
        (wtsRev : List (String × Nat)) :
        Except GitError (List (String × Nat)) :=
      match fuel with
      | 0 => .error (.configUnreadable configPath s!"config scan fuel exhausted at line {line}")
      | fuel' + 1 =>
        match xs with
        | [] => .ok wtsRev.reverse
        | '\r' :: '\n' :: rest => loop fuel' rest (line + 1) curSec wtsRev
        | '\n' :: rest => loop fuel' rest (line + 1) curSec wtsRev
        | '\r' :: rest => loop fuel' rest line curSec wtsRev
        | ' ' :: rest | '\t' :: rest => loop fuel' rest line curSec wtsRev
        | '#' :: rest | ';' :: rest => loop fuel' (skipCommentToEol rest) line curSec wtsRev
        | '[' :: rest =>
          match parseConfigSectionHeader configPath line rest with
          | .error e => .error e
          | .ok (secLower, hasSub, afterHeader) =>
            loop fuel' afterHeader line (some (secLower, hasSub)) wtsRev
        | c :: _ =>
          if !VandVCore.isAsciiLetter c then
            .error (.configUnreadable configPath s!"malformed git config syntax at line {line}")
          else
            match curSec with
            | none =>
              .error (.configUnreadable configPath s!"git config entry outside section at line {line}")
            | some (secLower, hasSub) =>
              let (keyChars, afterKey) := readKey xs []
              let keyLower := VandVCore.asciiLower (String.ofList keyChars)
              let rendered :=
                if hasSub then s!"{secLower}.*.{keyLower}" else s!"{secLower}.{keyLower}"
              let afterSpace := afterKey.dropWhile isHorizSpace
              match afterSpace with
              | [] =>
                match checkEntry secLower hasSub keyLower "true" rendered line wtsRev with
                | .error e => .error e
                | .ok wts' => .ok wts'.reverse
              | '\r' :: '\n' :: rest =>
                match checkEntry secLower hasSub keyLower "true" rendered line wtsRev with
                | .error e => .error e
                | .ok wts' => loop fuel' rest (line + 1) curSec wts'
              | '\n' :: rest =>
                match checkEntry secLower hasSub keyLower "true" rendered line wtsRev with
                | .error e => .error e
                | .ok wts' => loop fuel' rest (line + 1) curSec wts'
              | '#' :: rest | ';' :: rest =>
                match checkEntry secLower hasSub keyLower "true" rendered line wtsRev with
                | .error e => .error e
                | .ok wts' => loop fuel' (skipCommentToEol rest) line curSec wts'
              | '=' :: valStart =>
                match parseConfigValue configPath line valStart with
                | .error e => .error e
                | .ok (valTrimmed, nextLine, restAfterVal) =>
                  match checkEntry secLower hasSub keyLower valTrimmed rendered line wtsRev with
                  | .error e => .error e
                  | .ok wts' => loop fuel' restAfterVal nextLine curSec wts'
              | _ =>
                .error (.configUnreadable configPath s!"malformed git config assignment at line {line}")
    loop (chars0.length + 2) chars0 1 none []

@[expose] def scanGitConfigContent (configPath : String) (raw : String) : Except GitError Unit :=
  match scanGitConfigContentWithWorktrees configPath raw false with
  | .ok _ => .ok ()
  | .error e => .error e

@[expose] def stripTrailingSlashes (p : String) : String :=
  let cs := p.toList.reverse.dropWhile (· == '/')
  if cs.isEmpty then if p.startsWith "/" then "/" else ""
  else String.ofList cs.reverse

@[expose] def joinPath (base rel : String) : String :=
  if rel.startsWith "/" then rel
  else
    let b := stripTrailingSlashes base
    if b == "/" then "/" ++ rel
    else if b.isEmpty then rel
    else b ++ "/" ++ rel

def resolveKernelDirPath
    (baseDir? : Option String)
    (rawPath : String)
    (context : String) : IO (Except GitError String) := do
  if rawPath.isEmpty || hasNulChar rawPath || VandVCore.hasForbiddenControl rawPath false then
    return .error (.invalidArgument s!"invalid {context} path: {rawPath}")
  let joined ←
    if rawPath.startsWith "/" then
      pure rawPath
    else
      match baseDir? with
      | some baseDir =>
        if baseDir.isEmpty || hasNulChar baseDir || VandVCore.hasForbiddenControl baseDir false then
          return .error (.invalidArgument s!"invalid base dir for {context}: {baseDir}")
        pure (joinPath baseDir rawPath)
      | none =>
        let cwdRes : Except GitError String ←
          try
            let cwd ← IO.currentDir
            pure (.ok cwd.toString)
          catch e =>
            pure (.error (.invalidGitDir rawPath s!"could not determine current directory: {e}"))
        match cwdRes with
        | .error e => return .error e
        | .ok cwdStr => pure (joinPath cwdStr rawPath)
  let stripped := stripTrailingSlashes joined
  if stripped.isEmpty || !stripped.startsWith "/" then
    return .error (.invalidArgument s!"non-absolute {context} path: {rawPath}")
  let rawSegs := (stripped.splitOn "/").filter (fun s => !s.isEmpty)
  let mut cur := ""
  let mut symStack : List Bool := []
  for seg in rawSegs do
    if seg == "." then
      match symStack with
      | true :: _ =>
        return .error (.symlinkOrTraversalRefused rawPath s!"symlink component before '.' refused in {context}")
      | _ =>
        cur := if cur.isEmpty then "/." else cur ++ "/."
    else if seg == ".." then
      match symStack with
      | true :: _ =>
        return .error (.symlinkOrTraversalRefused rawPath s!"symlink traversal before '..' refused in {context}")
      | false :: rest =>
        symStack := rest
        cur := if cur.isEmpty then "/.." else cur ++ "/.."
      | [] =>
        cur := if cur.isEmpty then "/.." else cur ++ "/.."
    else
      cur := cur ++ "/" ++ seg
      match ← Posix.lstatPath cur with
      | .error .symlinkRefused =>
        return .error (.symlinkOrTraversalRefused cur s!"symlink component refused in {context}")
      | .error e =>
        return .error (.posixError e)
      | .ok st =>
        symStack := (st.kind == .symlink) :: symStack
  match symStack with
  | true :: _ =>
    return .error (.symlinkOrTraversalRefused rawPath s!"symlinked {context} refused")
  | _ => pure ()
  let targetCheck := if cur.isEmpty then "/" else cur
  match ← Posix.lstatPath targetCheck with
  | .error .symlinkRefused =>
    return .error (.symlinkOrTraversalRefused targetCheck s!"symlinked {context} refused")
  | .error e =>
    return .error (.posixError e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.symlinkOrTraversalRefused targetCheck s!"symlinked {context} refused")
    if st.kind != .dir then
      return .error (.invalidGitDir targetCheck s!"{context} is not a directory")
  let realRes : Except GitError String ←
    try
      let rp ← IO.FS.realPath (System.FilePath.mk targetCheck)
      pure (.ok rp.toString)
    catch e =>
      pure (.error (.invalidGitDir targetCheck s!"realPath failed for {context}: {e}"))
  match realRes with
  | .error e => return .error e
  | .ok realDir =>
    let cleanReal := stripTrailingSlashes realDir
    match ← Posix.lstatPath cleanReal with
    | .error .symlinkRefused =>
      return .error (.symlinkOrTraversalRefused cleanReal s!"symlinked canonical {context} refused")
    | .error e =>
      return .error (.posixError e)
    | .ok rst =>
      if rst.kind == .symlink then
        return .error (.symlinkOrTraversalRefused cleanReal s!"symlinked canonical {context} refused")
      if rst.kind != .dir then
        return .error (.invalidGitDir cleanReal s!"canonical {context} is not a directory")
      return .ok cleanReal

def readFileNoFollowBounded (path : String) (maxBytes : UInt64) : IO (Except GitError ByteArray) := do
  if path.isEmpty || hasNulChar path then
    return .error (.invalidArgument "empty or NUL path")
  match ← Posix.lstatPath path with
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused path "symlink refused")
  | .error e => return .error (.posixError e)
  | .ok stBefore =>
    if stBefore.kind == .symlink then
      return .error (.symlinkOrTraversalRefused path "symlink refused")
    if stBefore.kind != .file then
      return .error (.configUnreadable path s!"expected regular file, got {reprStr stBefore.kind}")
    if stBefore.size > maxBytes then
      return .error (.outputTooLarge stBefore.size.toNat maxBytes.toNat)
    match ← Posix.openReadOnlyNoFollow path with
    | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused path "O_NOFOLLOW refused symlink")
    | .error e => return .error (.posixError e)
    | .ok fd =>
      try
        match ← Posix.verifyFdInode fd path with
        | .error e => return .error (.posixError e)
        | .ok () =>
          match ← Posix.lstatPath path with
          | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused path "symlink refused after open")
          | .error e => return .error (.posixError e)
          | .ok stAfter =>
            if stAfter.kind == .symlink then
              return .error (.symlinkOrTraversalRefused path "symlink refused after open")
            if stAfter.kind != .file then
              return .error (.configUnreadable path s!"expected regular file, got {reprStr stAfter.kind}")
            if stAfter.size > maxBytes then
              return .error (.outputTooLarge stAfter.size.toNat maxBytes.toNat)
            let bytesRes : Except GitError ByteArray ←
              try
                let bs ← IO.FS.readBinFile (System.FilePath.mk path)
                pure (.ok bs)
              catch e =>
                pure (.error (.configUnreadable path s!"failed to read file: {e}"))
            match bytesRes with
            | .error e => return .error e
            | .ok bytes =>
              match ← Posix.verifyFdInode fd path with
              | .error e => return .error (.posixError e)
              | .ok () =>
                if bytes.size.toUInt64 > maxBytes then
                  return .error (.outputTooLarge bytes.size maxBytes.toNat)
                return .ok bytes
      finally
        let _ ← Posix.closeFd fd

def readUtf8FileNoFollowBounded (path : String) (maxBytes : UInt64) : IO (Except GitError String) := do
  match ← readFileNoFollowBounded path maxBytes with
  | .error e => return .error e
  | .ok bytes =>
    match String.fromUTF8? bytes with
    | some s => return .ok s
    | none => return .error (.invalidUtf8 path)

@[expose] def stripSingleTrailingNewline (raw : String) : String :=
  match raw.toList.reverse with
  | '\n' :: '\r' :: rest => String.ofList rest.reverse
  | '\n' :: rest => String.ofList rest.reverse
  | _ => raw

@[expose] def hasTrailingHorizSpace (s : String) : Bool :=
  match s.toList.reverse with
  | last :: _ => isHorizSpace last
  | [] => false

@[expose] def hasLeadingOrTrailingHorizSpace (s : String) : Bool :=
  match s.toList with
  | [] => false
  | first :: _ => isHorizSpace first || hasTrailingHorizSpace s

inductive WorktreeTargetPolicy where
  | forbidden
  | exactDir (baseGitDir : String) (expectedWorktree : String)
  | confinedUnderRoots (baseGitDir : String) (allowedRoots : List String)
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def commonRootFromCommonDir (commonDir : String) : Option String :=
  let clean := stripTrailingSlashes commonDir
  if clean.endsWith "/.git" && clean.length > 5 then
    let parent := String.ofList (clean.toList.take (clean.length - 5))
    if parent.startsWith "/" && parent != "/" then some parent else none
  else
    none

def validateConfinedUnpopulatedWorktree
    (configPath : String)
    (lineNum : Nat)
    (baseGitDir : String)
    (allowedRoots : List String)
    (wtVal : String) : IO (Except GitError Unit) := do
  if allowedRoots.isEmpty then
    return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
  if wtVal.isEmpty || hasNulChar wtVal || VandVCore.hasForbiddenControl wtVal false || hasLeadingOrTrailingHorizSpace wtVal then
    return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
  let joined :=
    if wtVal.startsWith "/" then wtVal else joinPath baseGitDir wtVal
  let stripped := stripTrailingSlashes joined
  if stripped.isEmpty || !stripped.startsWith "/" || stripped == "/" then
    return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
  let rawSegs := (stripped.splitOn "/").filter (fun s => !s.isEmpty)
  let mut cur := ""
  let mut symStack : List Bool := []
  let mut inMissing := false
  let mut missingTailRev : List String := []
  for seg in rawSegs do
    if inMissing then
      if seg == "." || seg == ".." || seg.toList.contains '\\' then
        return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
      missingTailRev := seg :: missingTailRev
    else if seg == "." then
      match symStack with
      | true :: _ =>
        return .error (.symlinkOrTraversalRefused wtVal "symlink component before '.' refused in unpopulated module core.worktree")
      | _ =>
        cur := if cur.isEmpty then "/." else cur ++ "/."
    else if seg == ".." then
      match symStack with
      | true :: _ =>
        return .error (.symlinkOrTraversalRefused wtVal "symlink traversal before '..' refused in unpopulated module core.worktree")
      | false :: rest =>
        symStack := rest
        cur := if cur.isEmpty then "/.." else cur ++ "/.."
      | [] =>
        cur := if cur.isEmpty then "/.." else cur ++ "/.."
    else
      let cand := cur ++ "/" ++ seg
      match ← Posix.lstatPath cand with
      | .error .symlinkRefused =>
        return .error (.symlinkOrTraversalRefused cand "symlink component refused in unpopulated module core.worktree")
      | .error .notFound =>
        match symStack with
        | true :: _ =>
          return .error (.symlinkOrTraversalRefused cand "symlink parent before missing tail refused in unpopulated module core.worktree")
        | _ =>
          inMissing := true
          missingTailRev := [seg]
      | .error _ =>
        return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
      | .ok st =>
        if st.kind == .symlink then
          if !wtVal.startsWith "/" then
            return .error (.symlinkOrTraversalRefused cand "symlink component refused in unpopulated module core.worktree")
          let symRealRes : Except GitError String ←
            try
              let rp ← IO.FS.realPath (System.FilePath.mk cand)
              pure (.ok (stripTrailingSlashes rp.toString))
            catch _ =>
              pure (.error (.symlinkOrTraversalRefused cand "unresolvable symlink in unpopulated module core.worktree"))
          match symRealRes with
          | .error e => return .error e
          | .ok symReal =>
            let isRootAncestor := allowedRoots.any fun root =>
              !symReal.isEmpty && symReal != "/" && root.startsWith (symReal ++ "/")
            if !isRootAncestor then
              return .error (.symlinkOrTraversalRefused cand "symlink component refused in unpopulated module core.worktree")
        cur := cand
        symStack := (st.kind == .symlink) :: symStack
  if !inMissing then
    match symStack with
    | true :: _ =>
      return .error (.symlinkOrTraversalRefused wtVal "symlinked target refused in unpopulated module core.worktree")
    | _ => pure ()
    let targetCheck := if cur.isEmpty then "/" else cur
    match ← Posix.lstatPath targetCheck with
    | .error .symlinkRefused =>
      return .error (.symlinkOrTraversalRefused targetCheck "symlinked target refused in unpopulated module core.worktree")
    | .error _ =>
      return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
    | .ok st =>
      if st.kind == .symlink then
        return .error (.symlinkOrTraversalRefused targetCheck "symlinked target refused in unpopulated module core.worktree")
      if st.kind != .dir then
        return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
    let realRes : Except GitError String ←
      try
        let rp ← IO.FS.realPath (System.FilePath.mk targetCheck)
        pure (.ok (stripTrailingSlashes rp.toString))
      catch _ =>
        pure (.error (.dangerousConfigKey configPath "core.worktree" lineNum))
    match realRes with
    | .error e => return .error e
    | .ok canonTarget =>
      if allowedRoots.any (fun root => !root.isEmpty && root != "/" && canonTarget.startsWith (root ++ "/")) then
        return .ok ()
      else
        return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
  else
    let existingPrefix := if cur.isEmpty then "/" else cur
    match ← Posix.lstatPath existingPrefix with
    | .error .symlinkRefused =>
      return .error (.symlinkOrTraversalRefused existingPrefix "symlinked prefix refused in unpopulated module core.worktree")
    | .error _ =>
      return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
    | .ok st =>
      if st.kind == .symlink then
        return .error (.symlinkOrTraversalRefused existingPrefix "symlinked prefix refused in unpopulated module core.worktree")
      if st.kind != .dir then
        return .error (.dangerousConfigKey configPath "core.worktree" lineNum)
    let realRes : Except GitError String ←
      try
        let rp ← IO.FS.realPath (System.FilePath.mk existingPrefix)
        pure (.ok (stripTrailingSlashes rp.toString))
      catch _ =>
        pure (.error (.dangerousConfigKey configPath "core.worktree" lineNum))
    match realRes with
    | .error e => return .error e
    | .ok canonExisting =>
      let missingTail := missingTailRev.reverse
      let finalTarget := missingTail.foldl joinPath canonExisting
      let confined := allowedRoots.any fun root =>
        !root.isEmpty && root != "/" &&
          (canonExisting == root || canonExisting.startsWith (root ++ "/")) &&
          finalTarget.startsWith (root ++ "/")
      if confined then
        return .ok ()
      else
        return .error (.dangerousConfigKey configPath "core.worktree" lineNum)

def scanConfigFileIfExists
    (path : String)
    (required : Bool)
    (maxBytes : UInt64)
    (worktreePolicy : WorktreeTargetPolicy := .forbidden) :
    IO (Except GitError Unit) := do
  match ← Posix.lstatPath path with
  | .error .notFound =>
    if required then
      return .error (.configUnreadable path "required git config file not found")
    else
      return .ok ()
  | .error .symlinkRefused =>
    return .error (.symlinkOrTraversalRefused path "symlinked git config refused")
  | .error e =>
    return .error (.posixError e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.symlinkOrTraversalRefused path "symlinked git config refused")
    if st.kind != .file then
      return .error (.configUnreadable path "git config path is not a regular file")
    match ← readUtf8FileNoFollowBounded path maxBytes with
    | .error e => return .error e
    | .ok raw =>
      match worktreePolicy with
      | .forbidden => return scanGitConfigContent path raw
      | .exactDir baseGitDir expectedWorktree =>
        match scanGitConfigContentWithWorktrees path raw true with
        | .error e => return .error e
        | .ok wtEntries =>
          for (wtVal, lineNum) in wtEntries do
            if wtVal.isEmpty || hasNulChar wtVal || VandVCore.hasForbiddenControl wtVal false || hasLeadingOrTrailingHorizSpace wtVal then
              return .error (.dangerousConfigKey path "core.worktree" lineNum)
            match ← resolveKernelDirPath (some baseGitDir) wtVal "submodule core.worktree" with
            | .error (.symlinkOrTraversalRefused p d) =>
              return .error (.symlinkOrTraversalRefused p d)
            | .error _ =>
              return .error (.dangerousConfigKey path "core.worktree" lineNum)
            | .ok resolvedWt =>
              if !isAllowedConfigKey "core" false "worktree" resolvedWt (some expectedWorktree) then
                return .error (.dangerousConfigKey path "core.worktree" lineNum)
          return .ok ()
      | .confinedUnderRoots baseGitDir allowedRoots =>
        match scanGitConfigContentWithWorktrees path raw true with
        | .error e => return .error e
        | .ok wtEntries =>
          for (wtVal, lineNum) in wtEntries do
            match ← validateConfinedUnpopulatedWorktree path lineNum baseGitDir allowedRoots wtVal with
            | .error e => return .error e
            | .ok () => pure ()
          return .ok ()

@[expose] def parseGitDirPointer (dotGitPath : String) (raw : String) : Except GitError String :=
  if hasNulChar raw then
    .error (.invalidGitDir dotGitPath "NUL byte in .git pointer file")
  else
    let line := stripSingleTrailingNewline raw
    if line.toList.contains '\n' || line.toList.contains '\r' then
      .error (.invalidGitDir dotGitPath "unexpected newline in .git pointer file")
    else if !line.startsWith "gitdir: " then
      .error (.invalidGitDir dotGitPath "missing 'gitdir: ' prefix in .git file")
    else
      let target := (line.dropPrefix "gitdir: ").toString
      if target.isEmpty || hasNulChar target || VandVCore.hasForbiddenControl target false || hasLeadingOrTrailingHorizSpace target then
        .error (.invalidGitDir dotGitPath "invalid gitdir target in .git file")
      else
        .ok target

@[expose] def isValidRefName (ref : String) : Bool :=
  VandVCore.isStrictToken ref VandVCore.maxTrackingRefBytes &&
    ref != "@" &&
    !ref.startsWith "-" &&
    !ref.startsWith "/" &&
    !ref.endsWith "/" &&
    !ref.endsWith "." &&
    !ref.endsWith ".lock" &&
    (ref.splitOn "..").length == 1 &&
    (ref.splitOn "@{").length == 1 &&
    !ref.toList.contains '\\' &&
    !ref.toList.contains '~' &&
    !ref.toList.contains '^' &&
    !ref.toList.contains ':' &&
    !ref.toList.contains '?' &&
    !ref.toList.contains '*' &&
    !ref.toList.contains '[' &&
    let segs := ref.splitOn "/"
    !segs.isEmpty && segs.all (fun s => !s.isEmpty && !s.startsWith "." && !s.endsWith ".lock")

@[expose] def isLowerAsciiHexChar (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'f')

@[expose] def isValidHeadOid (s : String) : Bool :=
  let cs := s.toList
  (cs.length == 40 || cs.length == 64) && cs.all isLowerAsciiHexChar

@[expose] def validateHeadContent (gitDir : String) (raw : String) : Except GitError Unit :=
  if raw.utf8ByteSize > 255 then
    .error (.invalidGitDir gitDir "HEAD exceeds 255-byte limit")
  else if hasNulChar raw then
    .error (.invalidGitDir gitDir "NUL byte in HEAD")
  else
    let line := stripSingleTrailingNewline raw
    if line.toList.contains '\n' || line.toList.contains '\r' then
      .error (.invalidGitDir gitDir "unexpected newline in HEAD")
    else if line.startsWith "ref: " then
      let refTarget := (line.dropPrefix "ref: ").toString
      if refTarget.isEmpty ||
         !refTarget.startsWith "refs/" ||
         hasNulChar refTarget ||
         VandVCore.hasForbiddenControl refTarget false ||
         hasLeadingOrTrailingHorizSpace refTarget ||
         !isValidRefName refTarget then
        .error (.invalidGitDir gitDir "invalid symref target in HEAD")
      else
        .ok ()
    else if isValidHeadOid line then
      .ok ()
    else
      .error (.invalidGitDir gitDir "invalid HEAD content")

def verifyRegularHead (gitDir : String) (maxBytes : UInt64) : IO (Except GitError Unit) := do
  let headPath := joinPath gitDir "HEAD"
  match ← Posix.lstatPath headPath with
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused headPath "symlinked HEAD refused")
  | .error e => return .error (.invalidGitDir gitDir s!"HEAD check failed: {reprStr e}")
  | .ok st =>
    if st.kind == .symlink then
      return .error (.symlinkOrTraversalRefused headPath "symlinked HEAD refused")
    if st.kind != .file then
      return .error (.invalidGitDir gitDir "HEAD is not a regular file")
    if st.size > 255 then
      return .error (.invalidGitDir gitDir "HEAD exceeds 255-byte limit")
    match ← readUtf8FileNoFollowBounded headPath (min maxBytes 255) with
    | .error (.outputTooLarge _ _) =>
      return .error (.invalidGitDir gitDir "HEAD exceeds 255-byte limit")
    | .error e => return .error e
    | .ok raw => return validateHeadContent gitDir raw

def verifyReadableNonSymlinkDir (dirPath : String) (label : String) : IO (Except GitError Unit) := do
  match ← Posix.lstatPath dirPath with
  | .error .symlinkRefused =>
    return .error (.symlinkOrTraversalRefused dirPath s!"symlinked {label} dir refused")
  | .error e =>
    return .error (.invalidGitDir dirPath s!"{label} dir check failed: {reprStr e}")
  | .ok st =>
    if st.kind == .symlink then
      return .error (.symlinkOrTraversalRefused dirPath s!"symlinked {label} dir refused")
    if st.kind != .dir then
      return .error (.invalidGitDir dirPath s!"{label} entry is not a directory")
    if (st.mode &&& 0o111) == 0 then
      return .error (.invalidGitDir dirPath s!"non-searchable {label} dir")
    match ← Posix.lstatPath (joinPath dirPath ".") with
    | .error e =>
      return .error (.invalidGitDir dirPath s!"{label} dir searchability check failed: {reprStr e}")
    | .ok dotSt =>
      if dotSt.kind != .dir || dotSt.dev != st.dev || dotSt.ino != st.ino then
        return .error (.invalidGitDir dirPath s!"{label} dir identity mismatch")
      try
        let _ ← (System.FilePath.mk dirPath).readDir
        return .ok ()
      catch e =>
        return .error (.invalidGitDir dirPath s!"unreadable {label} dir: {e}")

@[expose] def parseCommonDirContent (gitDir : String) (raw : String) : Except GitError String :=
  if hasNulChar raw then
    .error (.invalidGitDir gitDir "NUL byte in commondir file")
  else
    let target := stripSingleTrailingNewline raw
    if target.isEmpty || hasNulChar target || VandVCore.hasForbiddenControl target false || hasLeadingOrTrailingHorizSpace target then
      .error (.invalidGitDir gitDir "invalid commondir content")
    else
      .ok target

def resolveCommonDir (gitDir : String) (maxBytes : UInt64) : IO (Except GitError String) := do
  let commonFile := joinPath gitDir "commondir"
  match ← Posix.lstatPath commonFile with
  | .error .notFound => return .ok gitDir
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused commonFile "symlinked commondir refused")
  | .error e => return .error (.posixError e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.symlinkOrTraversalRefused commonFile "symlinked commondir refused")
    if st.kind != .file then
      return .error (.invalidGitDir gitDir "commondir is not a regular file")
    match ← readUtf8FileNoFollowBounded commonFile (min maxBytes 8192) with
    | .error e => return .error e
    | .ok raw =>
      match parseCommonDirContent gitDir raw with
      | .error e => return .error e
      | .ok target =>
        resolveKernelDirPath (some gitDir) target "common git dir"

def scanLegacyRemoteDirEmpty (dirPath : String) (keyName : String) : IO (Except GitError Unit) := do
  match ← Posix.lstatPath dirPath with
  | .error .notFound => return .ok ()
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused dirPath "symlinked legacy remote dir refused")
  | .error e => return .error (.posixError e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.symlinkOrTraversalRefused dirPath "symlinked legacy remote dir refused")
    if st.kind != .dir then
      return .error (.invalidGitDir dirPath "legacy remote entry is not a directory")
    let entries ←
      try
        (System.FilePath.mk dirPath).readDir
      catch e =>
        return .error (.configUnreadable dirPath s!"unreadable legacy remote dir: {e}")
    match entries.toList with
    | [] => return .ok ()
    | entry :: _ =>
      return .error (.dangerousConfigKey (joinPath dirPath entry.fileName) keyName 1)

def scanGitLayoutConfigAndLegacyRemotes
    (cfg : GitExecConfig)
    (layout : GitLayout)
    (allowedWorktreeTarget? : Option String := none) :
    IO (Except GitError GitLayout) := do
  let wtPolicy : WorktreeTargetPolicy :=
    match allowedWorktreeTarget? with
    | some exp => .exactDir layout.gitDir exp
    | none => .forbidden
  match ← scanConfigFileIfExists (joinPath layout.gitDir "config") (layout.commonDir == layout.gitDir) cfg.maxConfigBytes wtPolicy with
  | .error e => return .error e
  | .ok () => pure ()
  match ← scanConfigFileIfExists (joinPath layout.gitDir "config.worktree") false cfg.maxConfigBytes wtPolicy with
  | .error e => return .error e
  | .ok () => pure ()
  if layout.commonDir != layout.gitDir then
    match ← scanConfigFileIfExists (joinPath layout.commonDir "config") true cfg.maxConfigBytes wtPolicy with
    | .error e => return .error e
    | .ok () => pure ()
    match ← scanConfigFileIfExists (joinPath layout.commonDir "config.worktree") false cfg.maxConfigBytes wtPolicy with
    | .error e => return .error e
    | .ok () => pure ()
  match ← scanLegacyRemoteDirEmpty (joinPath layout.commonDir "remotes") "legacy.remotes" with
  | .error e => return .error e
  | .ok () => pure ()
  match ← scanLegacyRemoteDirEmpty (joinPath layout.commonDir "branches") "legacy.branches" with
  | .error e => return .error e
  | .ok () => pure ()
  if layout.gitDir != layout.commonDir then
    match ← scanLegacyRemoteDirEmpty (joinPath layout.gitDir "remotes") "legacy.remotes" with
    | .error e => return .error e
    | .ok () => pure ()
    match ← scanLegacyRemoteDirEmpty (joinPath layout.gitDir "branches") "legacy.branches" with
    | .error e => return .error e
    | .ok () => pure ()
  return .ok layout

def verifyAndScanGitDir
    (cfg : GitExecConfig)
    (repoDir : String)
    (gitDir : String)
    (isBare : Bool)
    (allowedWorktreeTarget? : Option String := none) : IO (Except GitError GitLayout) := do
  let nestedDotGit := joinPath gitDir ".git"
  match ← Posix.lstatPath nestedDotGit with
  | .error .notFound => pure ()
  | .error .symlinkRefused =>
    return .error (.symlinkOrTraversalRefused nestedDotGit "symlinked nested .git inside gitdir refused")
  | .error e =>
    return .error (.posixError e)
  | .ok nst =>
    if nst.kind == .symlink then
      return .error (.symlinkOrTraversalRefused nestedDotGit "symlinked nested .git inside gitdir refused")
    return .error (.invalidGitDir gitDir "nested .git entry inside gitdir refused")
  match ← verifyRegularHead gitDir cfg.maxConfigBytes with
  | .error e => return .error e
  | .ok () =>
    match ← resolveCommonDir gitDir cfg.maxConfigBytes with
    | .error e => return .error e
    | .ok commonDir =>
      match ← verifyReadableNonSymlinkDir (joinPath commonDir "objects") "objects" with
      | .error e => return .error e
      | .ok () =>
        match ← verifyReadableNonSymlinkDir (joinPath commonDir "refs") "refs" with
        | .error e => return .error e
        | .ok () =>
          scanGitLayoutConfigAndLegacyRemotes cfg
            { repoDir := repoDir, gitDir := gitDir, commonDir := commonDir, isBare := isBare }
            allowedWorktreeTarget?

def resolveAndScanRepoWithAllowedWorktree
    (cfg : GitExecConfig)
    (repoDir : String)
    (allowedWorktreeTarget? : Option String := none) : IO (Except GitError GitLayout) := do
  let cleanRepo ← match ← resolveKernelDirPath none repoDir "repoDir" with
    | .ok p => pure p
    | .error e => return .error e
  let dotGit := joinPath cleanRepo ".git"
  match ← Posix.lstatPath dotGit with
  | .error .notFound =>
    verifyAndScanGitDir cfg cleanRepo cleanRepo true allowedWorktreeTarget?
  | .error .symlinkRefused =>
    return .error (.symlinkOrTraversalRefused dotGit "symlinked .git refused")
  | .error e =>
    return .error (.posixError e)
  | .ok dst =>
    if dst.kind == .symlink then
      return .error (.symlinkOrTraversalRefused dotGit "symlinked .git refused")
    else if dst.kind == .dir then
      verifyAndScanGitDir cfg cleanRepo dotGit false allowedWorktreeTarget?
    else if dst.kind == .file then
      match ← readUtf8FileNoFollowBounded dotGit (min cfg.maxConfigBytes 8192) with
      | .error e => return .error e
      | .ok rawPtr =>
        match parseGitDirPointer dotGit rawPtr with
        | .error e => return .error e
        | .ok target =>
          match ← resolveKernelDirPath (some cleanRepo) target "linked gitdir" with
          | .error e => return .error e
          | .ok gitDir =>
            verifyAndScanGitDir cfg cleanRepo gitDir false allowedWorktreeTarget?
    else
      return .error (.invalidGitDir dotGit "unexpected .git file kind")

def resolveAndScanRepo (cfg : GitExecConfig) (repoDir : String) : IO (Except GitError GitLayout) :=
  resolveAndScanRepoWithAllowedWorktree cfg repoDir none

def isExecutableCandidate (path : String) : IO Bool := do
  if !path.startsWith "/" || hasNulChar path then
    return false
  match ← Posix.lstatPath path with
  | .error _ => return false
  | .ok st =>
    match st.kind with
    | .file => return (st.mode &&& 0o111) != 0
    | .symlink =>
      try
        let resolved ← IO.FS.realPath (System.FilePath.mk path)
        match ← Posix.lstatPath resolved.toString with
        | .ok tst => return tst.kind == .file && (tst.mode &&& 0o111) != 0
        | .error _ => return false
      catch _ =>
        return false
    | _ => return false

def resolveGitExe (override? : Option String := none) : IO (Except GitError String) := do
  match override? with
  | some p =>
    if ← isExecutableCandidate p then
      return .ok p
    else
      return .error (.gitNotFound s!"configured git executable not found or not executable: {p}")
  | none =>
    let mut candidates : List String := []
    match ← IO.getEnv "PATH" with
    | some pathVal =>
      for seg in pathVal.splitOn ":" do
        if seg.startsWith "/" && !hasNulChar seg then
          candidates := candidates ++ [joinPath seg "git"]
    | none => pure ()
    for fallback in ["/usr/bin/git", "/usr/local/bin/git", "/opt/homebrew/bin/git"] do
      if !candidates.contains fallback then
        candidates := candidates ++ [fallback]
    for cand in candidates do
      if ← isExecutableCandidate cand then
        return .ok cand
    return .error (.gitNotFound "could not locate git executable on absolute PATH or standard locations")

def resolveSshExe (override? : Option String := none) : IO (Except GitError String) := do
  match override? with
  | some p =>
    if ← isExecutableCandidate p then
      match formatSshCommandValue p with
      | .ok _ => return .ok p
      | .error e => return .error e
    else
      return .error (.gitNotFound s!"configured ssh executable not found or not executable: {p}")
  | none =>
    let mut candidates : List String := []
    match ← IO.getEnv "PATH" with
    | some pathVal =>
      for seg in pathVal.splitOn ":" do
        if seg.startsWith "/" && !hasNulChar seg then
          candidates := candidates ++ [joinPath seg "ssh"]
    | none => pure ()
    for fallback in ["/usr/bin/ssh", "/usr/local/bin/ssh", "/opt/homebrew/bin/ssh"] do
      if !candidates.contains fallback then
        candidates := candidates ++ [fallback]
    for cand in candidates do
      if ← isExecutableCandidate cand then
        match formatSshCommandValue cand with
        | .ok _ => return .ok cand
        | .error _ => pure ()
    return .error (.gitNotFound "could not locate ssh executable on absolute PATH or standard locations")

@[expose] def parseGitBoolValue (raw : String) : Option Bool :=
  match VandVCore.asciiLower (VandVCore.trimStr raw) with
  | "true" | "yes" | "on" | "1" => some true
  | "false" | "no" | "off" | "0" | "" => some false
  | _ => none

@[expose] def applyOperatorGitConfigEntry
    (configPath : String)
    (line : Nat)
    (secLower : String)
    (sub? : Option String)
    (keyLower : String)
    (val : String)
    (acc : OperatorGitConfig) : Except GitError OperatorGitConfig :=
  match secLower, sub?, keyLower with
  | "user", none, "name" =>
    if !isSafeConfigScalar val then
      .error (.configUnreadable configPath s!"control character in user.name at line {line}")
    else
      .ok { acc with userName := if val.isEmpty then none else some val }
  | "user", none, "email" =>
    if !isSafeConfigScalar val then
      .error (.configUnreadable configPath s!"control character in user.email at line {line}")
    else
      .ok { acc with userEmail := if val.isEmpty then none else some val }
  | "user", none, "signingkey" =>
    if !isSafeConfigScalar val then
      .error (.configUnreadable configPath s!"control character in user.signingkey at line {line}")
    else
      .ok { acc with userSigningKey := if val.isEmpty then none else some val }
  | "commit", none, "gpgsign" =>
    match parseGitBoolValue val with
    | some b => .ok { acc with commitGpgSign := b }
    | none => .error (.configUnreadable configPath s!"invalid boolean for commit.gpgsign at line {line}")
  | "gpg", none, "format" =>
    if val.isEmpty then
      .ok { acc with gpgFormat := none }
    else if isAllowedGpgFormat val then
      .ok { acc with gpgFormat := some (VandVCore.asciiLower val) }
    else
      .error (.configUnreadable configPath s!"unsupported gpg.format '{val}' at line {line}")
  | "gpg", none, "program" =>
    if !isSafeConfigScalar val then
      .error (.configUnreadable configPath s!"control character in gpg.program at line {line}")
    else
      .ok { acc with gpgProgram := if val.isEmpty then none else some val }
  | "gpg", some "ssh", "program" =>
    if !isSafeConfigScalar val then
      .error (.configUnreadable configPath s!"control character in gpg.ssh.program at line {line}")
    else
      .ok { acc with gpgSshProgram := if val.isEmpty then none else some val }
  | "gpg", some "ssh", "defaultkeycommand" =>
    if !isSafeConfigScalar val then
      .error (.configUnreadable configPath s!"control character in gpg.ssh.defaultkeycommand at line {line}")
    else
      .ok { acc with gpgSshDefaultKeyCommand := if val.isEmpty then none else some val }
  | _, _, _ => .ok acc

@[expose] def parseOperatorGlobalGitConfig (configPath raw : String) : Except GitError OperatorGitConfig :=
  if hasNulChar raw then
    .error (.configUnreadable configPath "NUL byte forbidden in operator global git config")
  else
    let chars0 :=
      match raw.toList with
      | c :: rest => if c.val == 0xFEFF then rest else c :: rest
      | [] => []
    let rec readKey (xs : List Char) (acc : List Char) : List Char × List Char :=
      match xs with
      | c :: rest =>
        if isKeyNameChar c then readKey rest (c :: acc)
        else (acc.reverse, xs)
      | [] => (acc.reverse, [])
    let rec loop (fuel : Nat) (xs : List Char) (line : Nat)
        (curSec : Option (String × Option String)) (acc : OperatorGitConfig) :
        Except GitError OperatorGitConfig :=
      match fuel with
      | 0 => .error (.configUnreadable configPath s!"operator global git config scan fuel exhausted at line {line}")
      | fuel' + 1 =>
        match xs with
        | [] => .ok acc
        | '\r' :: '\n' :: rest => loop fuel' rest (line + 1) curSec acc
        | '\n' :: rest => loop fuel' rest (line + 1) curSec acc
        | '\r' :: rest => loop fuel' rest line curSec acc
        | ' ' :: rest | '\t' :: rest => loop fuel' rest line curSec acc
        | '#' :: rest | ';' :: rest => loop fuel' (skipCommentToEol rest) line curSec acc
        | '[' :: rest =>
          match parseConfigSectionHeaderWithSub configPath line rest with
          | .error e => .error e
          | .ok (secLower, sub?, afterHeader) =>
            loop fuel' afterHeader line (some (secLower, sub?)) acc
        | c :: _ =>
          if !VandVCore.isAsciiLetter c then
            .error (.configUnreadable configPath s!"malformed operator global git config syntax at line {line}")
          else
            match curSec with
            | none =>
              .error (.configUnreadable configPath s!"operator global git config entry outside section at line {line}")
            | some (secLower, sub?) =>
              let (keyChars, afterKey) := readKey xs []
              let keyLower := VandVCore.asciiLower (String.ofList keyChars)
              let afterSpace := afterKey.dropWhile isHorizSpace
              match afterSpace with
              | [] =>
                applyOperatorGitConfigEntry configPath line secLower sub? keyLower "true" acc
              | '\r' :: '\n' :: rest =>
                match applyOperatorGitConfigEntry configPath line secLower sub? keyLower "true" acc with
                | .error e => .error e
                | .ok acc' => loop fuel' rest (line + 1) curSec acc'
              | '\n' :: rest =>
                match applyOperatorGitConfigEntry configPath line secLower sub? keyLower "true" acc with
                | .error e => .error e
                | .ok acc' => loop fuel' rest (line + 1) curSec acc'
              | '#' :: rest | ';' :: rest =>
                match applyOperatorGitConfigEntry configPath line secLower sub? keyLower "true" acc with
                | .error e => .error e
                | .ok acc' => loop fuel' (skipCommentToEol rest) line curSec acc'
              | '=' :: valStart =>
                match parseConfigValue configPath line valStart with
                | .error e => .error e
                | .ok (valTrimmed, nextLine, restAfterVal) =>
                  match applyOperatorGitConfigEntry configPath line secLower sub? keyLower valTrimmed acc with
                  | .error e => .error e
                  | .ok acc' => loop fuel' restAfterVal nextLine curSec acc'
              | _ =>
                .error (.configUnreadable configPath s!"malformed operator global git config assignment at line {line}")
    loop (chars0.length + 2) chars0 1 none {}

def isSafeAbsDirEnv (raw? : Option String) : Option String :=
  match raw? with
  | none => none
  | some raw =>
    let trimmed := stripTrailingSlashes raw
    let segs := trimmed.splitOn "/"
    if trimmed.startsWith "/" && trimmed != "/" && !hasNulChar trimmed &&
       !VandVCore.hasForbiddenControl trimmed false && !segs.contains ".." then
      some trimmed
    else
      none

def tryLoadOperatorGitConfigFile (baseDir : String) (relSegs : List String) (maxBytes : UInt64) :
    IO (Except GitError (Option OperatorGitConfig)) := do
  if relSegs.any (fun s =>
      s.isEmpty || s == "." || s == ".." || s.toList.contains '/' || s.toList.contains '\\' ||
      hasNulChar s || VandVCore.hasForbiddenControl s false) then
    return .error (.symlinkOrTraversalRefused baseDir "invalid relative operator global gitconfig path")
  match relSegs.reverse with
  | [] =>
    return .error (.symlinkOrTraversalRefused baseDir "empty relative operator global gitconfig path")
  | fileSeg :: dirSegsRev =>
    match ← Posix.lstatPath baseDir with
    | .error .notFound => return .ok none
    | .error e => return .error (.posixError e)
    | .ok baseSt =>
      if baseSt.kind != .dir && baseSt.kind != .symlink then
        return .ok none
    let mut cur := baseDir
    for seg in dirSegsRev.reverse do
      cur := joinPath cur seg
      match ← Posix.lstatPath cur with
      | .error .notFound => return .ok none
      | .error .symlinkRefused =>
        return .error (.symlinkOrTraversalRefused cur "symlinked operator global gitconfig directory refused")
      | .error e => return .error (.posixError e)
      | .ok st =>
        if st.kind == .symlink then
          return .error (.symlinkOrTraversalRefused cur "symlinked operator global gitconfig directory refused")
        if st.kind != .dir then
          return .ok none
    let cand := joinPath cur fileSeg
    match ← Posix.lstatPath cand with
    | .error .notFound => return .ok none
    | .error .symlinkRefused =>
      return .error (.symlinkOrTraversalRefused cand "symlinked operator global gitconfig refused")
    | .error e => return .error (.posixError e)
    | .ok st =>
      if st.kind == .symlink then
        return .error (.symlinkOrTraversalRefused cand "symlinked operator global gitconfig refused")
      if st.kind != .file then
        return .error (.configUnreadable cand "operator global gitconfig is not a regular file")
      let resolved ← match ← Posix.resolveConfined baseDir cand with
        | .ok p => pure p
        | .error .notFound => return .ok none
        | .error .symlinkRefused =>
          return .error (.symlinkOrTraversalRefused cand "symlinked operator global gitconfig refused")
        | .error .outsideRoot =>
          return .error (.symlinkOrTraversalRefused cand "operator global gitconfig escaped base directory")
        | .error e => return .error (.posixError e)
      match ← readUtf8FileNoFollowBounded resolved maxBytes with
      | .error e => return .error e
      | .ok raw =>
        match parseOperatorGlobalGitConfig resolved raw with
        | .error e => return .error e
        | .ok parsed => return .ok (some parsed)

def loadOperatorGlobalGitConfigFrom
    (home? xdgConfigHome? : Option String)
    (maxBytes : UInt64 := 262144) : IO (Except GitError OperatorGitConfig) := do
  let mut candidates : List (String × List String) := []
  if let some h := isSafeAbsDirEnv home? then
    candidates := candidates ++ [(h, [".gitconfig"])]
  match isSafeAbsDirEnv xdgConfigHome? with
  | some x =>
    candidates := candidates ++ [(x, ["git", "config"])]
  | none =>
    if let some h := isSafeAbsDirEnv home? then
      candidates := candidates ++ [(h, [".config", "git", "config"])]
  for (baseDir, relSegs) in candidates do
    match ← tryLoadOperatorGitConfigFile baseDir relSegs maxBytes with
    | .error e => return .error e
    | .ok (some parsed) => return .ok parsed
    | .ok none => pure ()
  return .ok {}

def loadOperatorGlobalGitConfig (cfg : GitExecConfig) : IO (Except GitError OperatorGitConfig) := do
  match cfg.operatorHomeOverride with
  | some h => loadOperatorGlobalGitConfigFrom (some h) none cfg.maxConfigBytes
  | none =>
    let home? ← IO.getEnv "HOME"
    let xdg? ← IO.getEnv "XDG_CONFIG_HOME"
    loadOperatorGlobalGitConfigFrom home? xdg? cfg.maxConfigBytes

def resolveGhExe (override? : Option String := none) : IO (Option String) := do
  match override? with
  | some p =>
    if ← isExecutableCandidate p then
      match formatGhCredentialHelperValue p with
      | .ok _ => return some p
      | .error _ => return none
    else
      return none
  | none =>
    let mut candidates : List String := []
    match ← IO.getEnv "PATH" with
    | some pathVal =>
      for seg in pathVal.splitOn ":" do
        if seg.startsWith "/" && !hasNulChar seg then
          candidates := candidates ++ [joinPath seg "gh"]
    | none => pure ()
    for fallback in ["/opt/homebrew/bin/gh", "/usr/local/bin/gh", "/usr/bin/gh"] do
      if !candidates.contains fallback then
        candidates := candidates ++ [fallback]
    for cand in candidates do
      if ← isExecutableCandidate cand then
        match formatGhCredentialHelperValue cand with
        | .ok _ => return some cand
        | .error _ => pure ()
    return none

def collectAmbientGitEnv
    (allowSshAuthEnv : Bool := false)
    (allowHttpsAuthEnv : Bool := false)
    (homeOverride? : Option String := none) : IO (List (String × String)) := do
  let mut acc : List (String × String) := []
  let keys :=
    (allowedAmbientEnvKeys ++
      (if allowSshAuthEnv then sshTransportAmbientEnvKeys else []) ++
      (if allowHttpsAuthEnv then httpsAuthAmbientEnvKeys else [])).eraseDups
  for k in keys do
    if k == "HOME" then
      match homeOverride? with
      | some h => acc := acc ++ [(k, h)]
      | none =>
        match ← IO.getEnv k with
        | some v => acc := acc ++ [(k, v)]
        | none => pure ()
    else
      match ← IO.getEnv k with
      | some v => acc := acc ++ [(k, v)]
      | none => pure ()
  return acc

def createPrivateScratchDir : IO (Except GitError String) := do
  let tmpBase :=
    match ← IO.getEnv "TMPDIR" with
    | some v =>
      let trimmed := stripTrailingSlashes (VandVCore.trimStr v)
      if trimmed.startsWith "/" && trimmed != "/" && !hasNulChar trimmed && !VandVCore.hasForbiddenControl trimmed false then
        trimmed
      else
        "/tmp"
    | none => "/tmp"
  let pid ← Posix.getPid
  let rec attempt (n : Nat) : IO (Except GitError String) := do
    match n with
    | 0 => return .error (.posixError .wouldBlock)
    | k + 1 =>
      let ns ← IO.monoNanosNow
      let dir := joinPath tmpBase s!"vv-git-{pid}-{ns}-{k}"
      match ← Posix.mkdir0700 dir false with
      | .ok () => return .ok dir
      | .error (.osError _) => attempt k
      | .error e => return .error (.posixError e)
  attempt 32

def removeDirQuiet (dir : String) : IO Unit := do
  try
    IO.FS.removeDirAll (System.FilePath.mk dir)
  catch _ =>
    pure ()

def runGitRawPgid
    (cfg : GitExecConfig)
    (cwd : String)
    (gitArgs : Array String)
    (transports : List TrustedTransport := [])
    (extraSafeEnv : List (String × String) := [])
    (stdinPayload? : Option String := none)
    (authOverlay : GitAuthOverlay := .none) : IO (Except GitError GitOutput) := do
  let gitExe ← match ← resolveGitExe cfg.gitExeOverride with
    | .ok p => pure p
    | .error e => return .error e
  let allowSshTransport := transports.contains .ssh
  let sshExe? ←
    if allowSshTransport then
      match ← resolveSshExe cfg.sshExeOverride with
      | .ok p => pure (some p)
      | .error e => return .error e
    else
      pure none
  let (ghCredExe?, allowHttpsAuth, allowSigningEnv, signingArgs) ←
    match authOverlay with
    | .none => pure (none, false, false, #[])
    | .githubHttpsAuth =>
      if transports.contains .https then
        match ← resolveGhExe cfg.ghExeOverride with
        | some ghExe => pure (some ghExe, true, false, #[])
        | none => pure (none, false, false, #[])
      else
        pure (none, false, false, #[])
    | .operatorSigning opCfg =>
      if opCfg.commitGpgSign then
        pure (none, false, true, operatorSigningConfigArgs opCfg)
      else
        pure (none, false, false, #[])
  let allowSshEnv := allowSshTransport || allowSigningEnv
  let ambient ← collectAmbientGitEnv allowSshEnv allowHttpsAuth cfg.operatorHomeOverride
  let envArr ← match buildScrubbedGitEnv ambient cwd extraSafeEnv allowSshEnv allowHttpsAuth with
    | .ok arr => pure arr
    | .error e => return .error e
  let fullGitArgs := neutralizationConfigArgs transports sshExe? ghCredExe? ++ signingArgs ++ gitArgs
  let scratchDir ← match ← createPrivateScratchDir with
    | .ok d => pure d
    | .error e => return .error e
  try
    let outPath := joinPath scratchDir "stdout"
    let errPath := joinPath scratchDir "stderr"
    let outFd ← match ← Posix.openFile0600 outPath true false with
      | .ok fd => pure fd
      | .error e => return .error (.posixError e)
    let errFd ← match ← Posix.openFile0600 errPath true false with
      | .ok fd => pure fd
      | .error e =>
        let _ ← Posix.closeFd outFd
        return .error (.posixError e)
    let procRes : Except GitError Posix.ProcResult ←
      try
        match stdinPayload? with
        | none =>
          match ← Posix.runPgid gitExe fullGitArgs false envArr cwd (some outFd) (some errFd) cfg.timeoutMs cfg.graceMs with
          | .ok pr => pure (.ok pr)
          | .error e => pure (.error (.posixError e))
        | some stdinText =>
          if hasNulChar stdinText then
            pure (.error (.invalidArgument "NUL byte forbidden in git stdin payload"))
          else
            let inPath := joinPath scratchDir "stdin"
            match ← Posix.openFile0600 inPath true false with
            | .error e => pure (.error (.posixError e))
            | .ok inFd =>
              let _ ← Posix.closeFd inFd
              let writeRes : Except GitError Unit ←
                try
                  IO.FS.writeFile (System.FilePath.mk inPath) stdinText
                  pure (.ok ())
                catch e =>
                  pure (.error (.configUnreadable inPath s!"failed to write git stdin payload: {e}"))
              match writeRes with
              | .error e => pure (.error e)
              | .ok () =>
                let shArgs : Array String :=
                  #["-c", "in=\"$1\"; shift; exec \"$@\" < \"$in\"", "_", inPath, gitExe] ++ fullGitArgs
                match ← Posix.runPgid "/bin/sh" shArgs false envArr cwd (some outFd) (some errFd) cfg.timeoutMs cfg.graceMs with
                | .ok pr => pure (.ok pr)
                | .error e => pure (.error (.posixError e))
      finally
        let _ ← Posix.closeFd outFd
        let _ ← Posix.closeFd errFd
    match procRes with
    | .error e => return .error e
    | .ok pr =>
      if pr.timedOut then
        return .error (.timedOut cfg.timeoutMs)
      let outBytes ← match ← readFileNoFollowBounded outPath cfg.maxOutputBytes with
        | .ok bs => pure bs
        | .error e => return .error e
      let errText ← match ← readUtf8FileNoFollowBounded errPath cfg.maxOutputBytes with
        | .ok s => pure s
        | .error (.invalidUtf8 _) => pure "<non-utf8 stderr>"
        | .error e => return .error e
      return .ok { exitCode := pr.exitCode, stdoutBytes := outBytes, stderr := errText }
  finally
    removeDirQuiet scratchDir

@[expose] def hasColonBeforeSlash (s : String) : Bool :=
  let rec go : List Char → Bool
    | [] => false
    | ':' :: _ => true
    | '/' :: _ => false
    | _ :: rest => go rest
  go s.toList

@[expose] def hasBracketHostToken (s : String) : Bool :=
  (s.splitOn "@[").length > 1

@[expose] def hasRemoteHelperPrefix (s : String) : Bool :=
  match s.splitOn "::" with
  | helper :: _ :: _ =>
    !helper.isEmpty &&
      helper.toList.all (fun c => c != '/' && c != '@' && c != '[' && c != ']' && c != ':')
  | _ => false

@[expose] def isValidIpv6HostChar (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F') || c == ':' || c == '.'

@[expose] def isValidIpv6Literal (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty && cs.contains ':' && cs.all isValidIpv6HostChar

@[expose] def isValidHostNameChar (c : Char) : Bool :=
  VandVCore.isAsciiLetter c || VandVCore.isAsciiDigit c || c == '.' || c == '-' || c == '_'

@[expose] def isValidHostName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | first :: _ =>
    (VandVCore.isAsciiLetter first || VandVCore.isAsciiDigit first) &&
      s.toList.all isValidHostNameChar

@[expose] def isValidUserChar (c : Char) : Bool :=
  !isHorizSpace c && c != '/' && c != ':' && c != '@' && c != '[' && c != ']' && c.val >= 33 && c.val != 127

@[expose] def isValidUrlAuthority (afterScheme : String) : Bool :=
  if afterScheme.isEmpty || afterScheme.startsWith "/" then
    false
  else
    let authChars := afterScheme.toList.takeWhile (fun c => c != '/' && c != '?' && c != '#')
    if authChars.isEmpty || authChars.any (fun c => isHorizSpace c || c.val < 33 || c.val == 127) then
      false
    else
      let auth := String.ofList authChars
      let hostPortOpt : Option String :=
        match auth.splitOn "@" with
        | [hp] => some hp
        | [userInfo, hp] =>
          if userInfo.isEmpty || userInfo.toList.any (fun c => c == '[' || c == ']') then none
          else some hp
        | _ => none
      match hostPortOpt with
      | none => false
      | some hp =>
        if hp.startsWith "[" then
          match (String.ofList (hp.toList.drop 1)).splitOn "]" with
          | [ipv6, tail] =>
            if !isValidIpv6Literal ipv6 then false
            else if tail.isEmpty then true
            else if tail.startsWith ":" then
              let port := String.ofList (tail.toList.drop 1)
              !port.isEmpty && port.toList.all VandVCore.isAsciiDigit
            else false
          | _ => false
        else
          match hp.splitOn ":" with
          | [host] => isValidHostName host
          | [host, port] =>
            isValidHostName host && !port.isEmpty && port.toList.all VandVCore.isAsciiDigit
          | _ => false

@[expose] def isValidScpSshRemote (r : String) : Bool :=
  let rec splitOptionalUser (xs : List Char) (accRev : List Char) : Option (Option String × List Char) :=
    match xs with
    | [] => some (none, accRev.reverse)
    | '@' :: rest =>
      if accRev.isEmpty then none
      else some (some (String.ofList accRev.reverse), rest)
    | '/' :: _ => some (none, accRev.reverse ++ xs)
    | ':' :: _ => some (none, accRev.reverse ++ xs)
    | '[' :: _ => some (none, accRev.reverse ++ xs)
    | c :: rest => splitOptionalUser rest (c :: accRev)
  match splitOptionalUser r.toList [] with
  | none => false
  | some (user?, afterUser) =>
    let userOk :=
      match user? with
      | none => true
      | some u => !u.isEmpty && u.toList.all isValidUserChar
    if !userOk then
      false
    else
      match afterUser with
      | '[' :: rest =>
        let ipv6Chars := rest.takeWhile (· != ']')
        match rest.dropWhile (· != ']') with
        | ']' :: ':' :: pathChars =>
          let pathStr := String.ofList pathChars
          isValidIpv6Literal (String.ofList ipv6Chars) &&
            !pathStr.isEmpty &&
            !pathStr.startsWith ":" &&
            !hasBracketHostToken pathStr &&
            !hasNulChar pathStr &&
            !VandVCore.hasForbiddenControl pathStr false
        | _ => false
      | _ =>
        let hostChars := afterUser.takeWhile (· != ':')
        match afterUser.dropWhile (· != ':') with
        | ':' :: pathChars =>
          let hostStr := String.ofList hostChars
          let pathStr := String.ofList pathChars
          isValidHostName hostStr &&
            !pathStr.isEmpty &&
            !pathStr.startsWith ":" &&
            !hasBracketHostToken pathStr &&
            !hasNulChar pathStr &&
            !VandVCore.hasForbiddenControl pathStr false
        | _ => false

@[expose] def classifyLocalRemotePath (baseRepoDir : String) (rawRemote : String) :
    Except GitError (Option String) :=
  let r := rawRemote
  let rLow := VandVCore.asciiLower r
  if r.isEmpty || hasNulChar r || VandVCore.hasForbiddenControl r false || hasLeadingOrTrailingHorizSpace r then
    .error (.invalidArgument s!"invalid remote url or path: {rawRemote}")
  else if r.startsWith "~" then
    .error (.invalidArgument s!"leading tilde remote path refused: {rawRemote}")
  else if rLow.startsWith "file://" then
    let afterScheme := String.ofList (r.toList.drop 7)
    if afterScheme.toList.contains '%' then
      .error (.invalidArgument s!"percent-encoded file:// remote refused: {rawRemote}")
    else if hasBracketHostToken afterScheme then
      .error (.invalidArgument s!"bracketed-host file:// remote refused: {rawRemote}")
    else if afterScheme.startsWith "/" then
      .ok (some afterScheme)
    else
      let afterLow := VandVCore.asciiLower afterScheme
      if afterLow.startsWith "localhost/" then
        let rest := String.ofList (afterScheme.toList.drop 9)
        .ok (some rest)
      else
        .error (.invalidArgument s!"unsupported file:// remote host: {rawRemote}")
  else if rLow.startsWith "https://" then
    let afterScheme := String.ofList (r.toList.drop 8)
    if isValidUrlAuthority afterScheme then
      .ok none
    else
      .error (.invalidArgument s!"invalid https:// remote url: {rawRemote}")
  else if rLow.startsWith "ssh://" then
    let afterScheme := String.ofList (r.toList.drop 6)
    if isValidUrlAuthority afterScheme then
      .ok none
    else
      .error (.invalidArgument s!"invalid ssh:// remote url: {rawRemote}")
  else if (r.splitOn "://").length > 1 then
    .error (.invalidArgument s!"unsupported remote url scheme: {rawRemote}")
  else if hasRemoteHelperPrefix r then
    .error (.invalidArgument s!"remote helper syntax refused: {rawRemote}")
  else if r.startsWith "/" then
    if hasBracketHostToken r then
      .error (.invalidArgument s!"bracketed-host local remote path refused: {rawRemote}")
    else
      .ok (some r)
  else if r.startsWith "./" || r.startsWith "../" then
    if hasBracketHostToken r then
      .error (.invalidArgument s!"bracketed-host local remote path refused: {rawRemote}")
    else
      .ok (some (joinPath baseRepoDir r))
  else if isValidScpSshRemote r then
    .ok none
  else if hasBracketHostToken r || r.startsWith "[" || hasColonBeforeSlash r then
    .error (.invalidArgument s!"unsupported or malformed remote url or path: {rawRemote}")
  else
    .ok (some (joinPath baseRepoDir r))

@[expose] def validateLocalRemotePathArg (path : String) : Except GitError String :=
  if !path.startsWith "/" then
    .error (.invalidArgument s!"absolute local remote path required: {path}")
  else
    match classifyLocalRemotePath "/" path with
    | .error e => .error e
    | .ok (some resolved) =>
      if resolved == path then
        .ok resolved
      else
        .error (.invalidArgument s!"ambiguous local remote path refused: {path}")
    | .ok none =>
      .error (.invalidArgument s!"non-local scheme syntax in local remote path refused: {path}")

def scanHooksDirForActiveHooks (hooksDir : String) : IO (Except GitError Unit) := do
  match ← Posix.lstatPath hooksDir with
  | .error .notFound => return .ok ()
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused hooksDir "symlinked hooks dir refused")
  | .error e => return .error (.posixError e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.symlinkOrTraversalRefused hooksDir "symlinked hooks dir refused")
    if st.kind != .dir then
      return .error (.invalidGitDir hooksDir "hooks entry is not a directory")
    let entries ←
      try
        (System.FilePath.mk hooksDir).readDir
      catch e =>
        return .error (.configUnreadable hooksDir s!"unreadable hooks dir: {e}")
    for entry in entries do
      let name := entry.fileName
      if !name.endsWith ".sample" then
        return .error (.dangerousConfigKey (joinPath hooksDir name) "hooks.active" 1)
    return .ok ()

def scanLayoutHooks (layout : GitLayout) : IO (Except GitError Unit) := do
  match ← scanHooksDirForActiveHooks (joinPath layout.commonDir "hooks") with
  | .error e => return .error e
  | .ok () =>
    if layout.gitDir != layout.commonDir then
      scanHooksDirForActiveHooks (joinPath layout.gitDir "hooks")
    else
      return .ok ()

def scanLocalRemoteIfPath (cfg : GitExecConfig) (baseRepoDir : String) (remote : String) :
    IO (Except GitError Unit) := do
  match classifyLocalRemotePath baseRepoDir remote with
  | .error e => return .error e
  | .ok none => return .ok ()
  | .ok (some localPath) =>
    match ← resolveAndScanRepo cfg localPath with
    | .error e => return .error e
    | .ok layout => scanLayoutHooks layout

def runGitOnVerifiedLayout
    (cfg : GitExecConfig)
    (layout : GitLayout)
    (args : Array String)
    (transports : List TrustedTransport := [])
    (extraSafeEnv : List (String × String) := [])
    (stdinPayload? : Option String := none)
    (authOverlay : GitAuthOverlay := .none) : IO (Except GitError GitOutput) :=
  let scopedArgs :=
    if layout.isBare then
      #["--git-dir=" ++ layout.gitDir] ++ args
    else
      #["--git-dir=" ++ layout.gitDir, "--work-tree=" ++ layout.repoDir] ++ args
  runGitRawPgid cfg layout.repoDir scopedArgs transports extraSafeEnv stdinPayload? authOverlay

def runGitOnRepo
    (cfg : GitExecConfig)
    (repoDir : String)
    (args : Array String)
    (transports : List TrustedTransport := [])
    (extraSafeEnv : List (String × String) := [])
    (stdinPayload? : Option String := none)
    (authOverlay : GitAuthOverlay := .none) : IO (Except GitError GitOutput) := do
  let layout ← match ← resolveAndScanRepo cfg repoDir with
    | .ok l => pure l
    | .error e => return .error e
  runGitOnVerifiedLayout cfg layout args transports extraSafeEnv stdinPayload? authOverlay

def runGitOnRepoChecked
    (cfg : GitExecConfig)
    (repoDir : String)
    (args : Array String)
    (transports : List TrustedTransport := [])
    (extraSafeEnv : List (String × String) := [])
    (stdinPayload? : Option String := none)
    (authOverlay : GitAuthOverlay := .none) : IO (Except GitError String) := do
  match ← runGitOnRepo cfg repoDir args transports extraSafeEnv stdinPayload? authOverlay with
  | .error e => return .error e
  | .ok out =>
    if out.exitCode != 0 then
      return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))
    match String.fromUTF8? out.stdoutBytes with
    | some s => return .ok s
    | none => return .error (.invalidUtf8 "git stdout")

@[expose] def splitNulBytes (bs : ByteArray) : Except GitError (List ByteArray) :=
  if bs.isEmpty then
    .ok []
  else
    let bytes := bs.toList
    match bytes.reverse with
    | 0 :: _ =>
      let rec go (xs : List UInt8) (cur : List UInt8) (acc : List ByteArray) : List ByteArray :=
        match xs with
        | [] => acc.reverse
        | b :: rest =>
          if b == 0 then
            go rest [] (ByteArray.mk cur.reverse.toArray :: acc)
          else
            go rest (b :: cur) acc
      .ok (go bytes [] [])
    | _ => .error (.commandFailed 1 "truncated NUL-delimited git output")

def readConfiguredRemoteUrls (cfg : GitExecConfig) (repoDir : String) (configKey : String) :
    IO (Except GitError (List String)) := do
  match ← runGitOnRepo cfg repoDir #["config", "--null", "--get-all", "--", configKey] with
  | .error e => return .error e
  | .ok out =>
    if out.exitCode == 1 && out.stdoutBytes.isEmpty then
      return .ok []
    else if out.exitCode != 0 then
      return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))
    else
      match splitNulBytes out.stdoutBytes with
      | .error e => return .error e
      | .ok recs =>
        let mut urls : List String := []
        for recBytes in recs do
          match String.fromUTF8? recBytes with
          | some s => urls := urls ++ [s]
          | none => return .error (.invalidUtf8 configKey)
        return .ok urls

@[expose] def isValidRemoteToken (remote : String) : Bool :=
  !remote.isEmpty &&
    !remote.startsWith "-" &&
    !hasNulChar remote &&
    !VandVCore.hasForbiddenControl remote false &&
    !hasLeadingOrTrailingHorizSpace remote

def scanRemoteTargetAndResolveAuth
    (cfg : GitExecConfig)
    (repoDir : String)
    (remote : String)
    (transports : List TrustedTransport)
    (forPush : Bool := false) : IO (Except GitError GitAuthOverlay) := do
  if !isValidRemoteToken remote then
    return .error (.invalidArgument s!"invalid remote: {remote}")
  let layout ← match ← resolveAndScanRepo cfg repoDir with
    | .ok l => pure l
    | .error e => return .error e
  let effectiveUrls ←
    if remote.startsWith "/" then
      match ← scanLocalRemoteIfPath cfg layout.repoDir remote with
      | .error e => return .error e
      | .ok () => pure [remote]
    else
      let urls ← match ← readConfiguredRemoteUrls cfg layout.repoDir s!"remote.{remote}.url" with
        | .ok us => pure us
        | .error e => return .error e
      let pushUrls ← match ← readConfiguredRemoteUrls cfg layout.repoDir s!"remote.{remote}.pushurl" with
        | .ok ps => pure ps
        | .error e => return .error e
      if !isValidRefName remote then
        if !urls.isEmpty || !pushUrls.isEmpty then
          return .error (.dangerousConfigKey (joinPath layout.gitDir "config") s!"remote.{remote}" 1)
        match ← scanLocalRemoteIfPath cfg layout.repoDir remote with
        | .error e => return .error e
        | .ok () => pure [remote]
      else
        for rawUrl in urls do
          match ← scanLocalRemoteIfPath cfg layout.repoDir rawUrl with
          | .error e => return .error e
          | .ok () => pure ()
        for rawPushUrl in pushUrls do
          match ← scanLocalRemoteIfPath cfg layout.repoDir rawPushUrl with
          | .error e => return .error e
          | .ok () => pure ()
        if urls.isEmpty then
          match ← scanLocalRemoteIfPath cfg layout.repoDir remote with
          | .error e => return .error e
          | .ok () => pure ()
        let resolved :=
          if forPush then
            if !pushUrls.isEmpty then pushUrls
            else if !urls.isEmpty then urls
            else [remote]
          else
            if !urls.isEmpty then urls
            else [remote]
        pure resolved
  if !transports.contains .https then
    return .ok .none
  if !effectiveUrls.isEmpty && effectiveUrls.all isTrustedGitHubHttpsUrl then
    return .ok .githubHttpsAuth
  else
    return .ok .none

def scanRemoteTargetIfLocal (cfg : GitExecConfig) (repoDir : String) (remote : String) :
    IO (Except GitError Unit) := do
  match ← scanRemoteTargetAndResolveAuth cfg repoDir remote [] false with
  | .ok _ => return .ok ()
  | .error e => return .error e

@[expose] def parseLsRemoteExactOutput (raw : String) (fullRef : String) :
    Except GitError (Option VandVCore.CommitSha) := do
  let mut matched : List VandVCore.CommitSha := []
  for rawLine in raw.splitOn "\n" do
    let line :=
      match rawLine.toList.reverse with
      | '\r' :: rev => String.ofList rev.reverse
      | _ => rawLine
    if !line.isEmpty then
      match line.splitOn "\t" with
      | [oidRaw, refName] =>
        if refName == fullRef then
          match VandVCore.CommitSha.parse oidRaw with
          | .ok sha => matched := matched ++ [sha]
          | .error e => throw (.decodeError e)
      | _ => pure ()
  match matched with
  | [] => return none
  | [sha] => return some sha
  | _ => throw (.commandFailed 1 s!"ambiguous ls-remote entries for {fullRef}")

def lsRemoteExact
    (cfg : GitExecConfig)
    (repoDir : String)
    (remote : String)
    (fullRef : String)
    (transports : List TrustedTransport) : IO (Except GitError (Option VandVCore.CommitSha)) := do
  if !isValidRemoteToken remote then
    return .error (.invalidArgument s!"invalid remote: {remote}")
  if !isValidRefName fullRef then
    return .error (.invalidArgument s!"invalid ref: {fullRef}")
  match ← scanRemoteTargetAndResolveAuth cfg repoDir remote transports false with
  | .error e => return .error e
  | .ok authOverlay =>
    match ← runGitOnRepoChecked cfg repoDir #["ls-remote", "--refs", "--", remote, fullRef] transports [] none authOverlay with
    | .error e => return .error e
    | .ok out => return parseLsRemoteExactOutput out fullRef

def revParseCommit (cfg : GitExecConfig) (repoDir : String) (rev : String) :
    IO (Except GitError VandVCore.CommitSha) := do
  if rev.isEmpty || rev.startsWith "-" || hasNulChar rev || VandVCore.hasForbiddenControl rev false then
    return .error (.invalidArgument s!"invalid revision: {rev}")
  match ← runGitOnRepoChecked cfg repoDir #["rev-parse", "--verify", "--end-of-options", rev ++ "^{commit}"] with
  | .error e => return .error e
  | .ok out =>
    match VandVCore.CommitSha.parse out with
    | .ok sha => return .ok sha
    | .error e => return .error (.decodeError e)

def revParseTree (cfg : GitExecConfig) (repoDir : String) (commitSha : VandVCore.CommitSha) :
    IO (Except GitError VandVCore.CommitSha) := do
  match ← runGitOnRepoChecked cfg repoDir #["rev-parse", "--verify", "--end-of-options", commitSha.value ++ "^{tree}"] with
  | .error e => return .error e
  | .ok out =>
    match VandVCore.CommitSha.parse out with
    | .ok sha => return .ok sha
    | .error e => return .error (.decodeError e)

def isAncestor
    (cfg : GitExecConfig)
    (repoDir : String)
    (ancestor descendant : VandVCore.CommitSha) : IO (Except GitError Bool) := do
  match ← runGitOnRepo cfg repoDir #["merge-base", "--is-ancestor", ancestor.value, descendant.value] with
  | .error e => return .error e
  | .ok out =>
    if out.exitCode == 0 then return .ok true
    else if out.exitCode == 1 then return .ok false
    else return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))

def commitObjectExists (cfg : GitExecConfig) (repoDir : String) (sha : VandVCore.CommitSha) :
    IO (Except GitError Bool) := do
  match ← runGitOnRepo cfg repoDir #["cat-file", "-t", sha.value] with
  | .error e => return .error e
  | .ok out =>
    if out.exitCode != 0 then
      return .ok false
    match String.fromUTF8? out.stdoutBytes with
    | some s => return .ok (VandVCore.trimStr s == "commit")
    | none => return .error (.invalidUtf8 "cat-file -t")

def verifyUpstreamCommit
    (cfg : GitExecConfig)
    (repoDir : String)
    (landedCommit targetHead : VandVCore.CommitSha) : IO (Except GitError UpstreamCommitProbe) := do
  match ← commitObjectExists cfg repoDir landedCommit with
  | .error e => return .error e
  | .ok false =>
    return .ok { landedCommit, commitExists := false, isAncestorOrPinned := false }
  | .ok true =>
    match ← isAncestor cfg repoDir landedCommit targetHead with
    | .error e => return .error e
    | .ok anc =>
      return .ok { landedCommit, commitExists := true, isAncestorOrPinned := anc }

def fetchTrustedDefaultBranch
    (cfg : GitExecConfig)
    (repoDir : String)
    (remote : String)
    (defaultBranch : String)
    (transports : List TrustedTransport) : IO (Except GitError VandVCore.CommitSha) := do
  let branch := VandVCore.BranchRef.stripHeadsPrefix (VandVCore.trimStr defaultBranch)
  if !isValidRemoteToken remote then
    return .error (.invalidArgument s!"invalid remote: {remote}")
  if !isValidRefName ("refs/heads/" ++ branch) then
    return .error (.invalidArgument s!"invalid default branch: {defaultBranch}")
  let remoteRef := "refs/heads/" ++ branch
  let expectedSha ← match ← lsRemoteExact cfg repoDir remote remoteRef transports with
    | .error e => return .error e
    | .ok none => return .error (.commandFailed 1 s!"remote {remote} does not advertise {remoteRef}")
    | .ok (some sha) => pure sha
  let pid ← Posix.getPid
  let ns ← IO.monoNanosNow
  let localTrackingRef := s!"refs/vandv/trusted/tmp-{pid}-{ns}/{branch}"
  let refspec := s!"+{remoteRef}:{localTrackingRef}"
  match ← scanRemoteTargetAndResolveAuth cfg repoDir remote transports false with
  | .error e => return .error e
  | .ok authOverlay =>
    match ← runGitOnRepoChecked cfg repoDir #["fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--no-recurse-submodules", "--refmap=", "--", remote, refspec] transports [] none authOverlay with
    | .error e => return .error e
    | .ok _ =>
      let fetchedRes ← revParseCommit cfg repoDir localTrackingRef
      match fetchedRes with
      | .error e =>
        let _ ← runGitOnRepo cfg repoDir #["update-ref", "--no-deref", "-d", localTrackingRef]
        return .error e
      | .ok fetchedSha =>
        let _ ← runGitOnRepo cfg repoDir #["update-ref", "--no-deref", "-d", localTrackingRef, fetchedSha.value]
        if fetchedSha != expectedSha then
          return .error (.commandFailed 1 s!"fetched {remoteRef} resolved to {fetchedSha.value}, expected {expectedSha.value}")
        return .ok fetchedSha

@[expose] def mirrorRemoteNamespace (rawRemote : String) : String :=
  let trimmed := VandVCore.trimStr rawRemote
  if !trimmed.isEmpty &&
     !trimmed.startsWith "/" &&
     !trimmed.startsWith "." &&
     !trimmed.startsWith "-" &&
     (trimmed.splitOn "://").length == 1 &&
     !trimmed.toList.contains ':' &&
     !trimmed.toList.contains '/' &&
     !trimmed.toList.contains '\\' &&
     isValidRefName ("refs/remotes/" ++ trimmed ++ "/head") then
    trimmed
  else
    "origin"

def syncBareMirrorBaseRefs
    (cfg : GitExecConfig)
    (bareDir : String)
    (rawRemote : String)
    (baseBranch : String)
    (baseSha : VandVCore.CommitSha)
    (updateRemoteHead : Bool := true) : IO (Except GitError Unit) := do
  let branch := VandVCore.BranchRef.stripHeadsPrefix (VandVCore.trimStr baseBranch)
  let remoteNs := mirrorRemoteNamespace rawRemote
  let remoteRef := s!"refs/remotes/{remoteNs}/{branch}"
  let headRef := s!"refs/heads/{branch}"
  let remoteHeadRef := s!"refs/remotes/{remoteNs}/HEAD"
  if branch.isEmpty || branch.startsWith "-" || branch == "HEAD" || branch == "@" ||
     !isValidRefName remoteRef || !isValidRefName headRef || !isValidRefName remoteHeadRef then
    return .error (.invalidArgument s!"invalid bare mirror base ref for branch '{baseBranch}'")
  let layout ← match ← resolveAndScanRepo cfg bareDir with
    | .ok l => pure l
    | .error e => return .error e
  if !layout.isBare then
    return .error (.invalidGitDir bareDir "syncBareMirrorBaseRefs requires a bare repository")
  let bareFlag ← match ← runGitOnVerifiedLayout cfg layout #["rev-parse", "--is-bare-repository"] with
    | .error e => return .error e
    | .ok out =>
      if out.exitCode != 0 then
        return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))
      match String.fromUTF8? out.stdoutBytes with
      | some s => pure (VandVCore.trimStr s)
      | none => return .error (.invalidUtf8 "rev-parse --is-bare-repository")
  if bareFlag != "true" then
    return .error (.invalidGitDir bareDir "syncBareMirrorBaseRefs requires a bare repository")
  match ← commitObjectExists cfg bareDir baseSha with
  | .error e => return .error e
  | .ok false =>
    return .error (.commandFailed 1 s!"base commit {baseSha.value} not found in bare mirror")
  | .ok true => pure ()
  let payload :=
    s!"update {remoteRef} {baseSha.value}\n" ++
    s!"update {headRef} {baseSha.value}\n"
  match ← runGitOnVerifiedLayout cfg layout #["update-ref", "--no-deref", "--stdin"] [] [] (some payload) with
  | .error e => return .error e
  | .ok out =>
    if out.exitCode != 0 then
      return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))
  if updateRemoteHead then
    match ← runGitOnVerifiedLayout cfg layout #["symbolic-ref", remoteHeadRef, remoteRef] with
    | .error e => return .error e
    | .ok out =>
      if out.exitCode != 0 then
        return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))
  return .ok ()

@[expose] def parseSingleLsTreeRecord (relPath : String) (recStr : String) :
    Except GitError (String × String × String) :=
  match recStr.splitOn "\t" with
  | [metaPart, entryPath] =>
    if entryPath != relPath then
      .error (.untrustedBlobMode relPath s!"path mismatch: {entryPath}")
    else
      match metaPart.splitOn " " with
      | [mode, objType, oid] =>
        if objType != "blob" || (mode != "100644" && mode != "100755") then
          .error (.untrustedBlobMode relPath s!"{mode} {objType}")
        else if !VandVCore.isValidSha40 oid then
          .error (.untrustedBlobMode relPath s!"invalid blob oid: {oid}")
        else
          .ok (mode, objType, oid)
      | _ => .error (.untrustedBlobMode relPath "malformed ls-tree metadata")
  | _ => .error (.untrustedBlobMode relPath "malformed ls-tree record")

def readTrustedRegularBlob
    (cfg : GitExecConfig)
    (repoDir : String)
    (commitSha : VandVCore.CommitSha)
    (relPath : String) : IO (Except GitError TrustedBlob) := do
  let normPath := VandVCore.trimStr relPath
  if !VandVCore.isValidRepoBlobPath normPath then
    return .error (.invalidArgument s!"invalid repo blob path: {relPath}")
  match ← runGitOnRepo cfg repoDir #["ls-tree", "-z", commitSha.value, "--", normPath] with
  | .error e => return .error e
  | .ok lsOut =>
    if lsOut.exitCode != 0 then
      return .error (.commandFailed lsOut.exitCode (VandVCore.trimStr lsOut.stderr))
    let recs ← match splitNulBytes lsOut.stdoutBytes with
      | .ok rs => pure rs
      | .error e => return .error e
    match recs with
    | [] => return .error (.blobNotFound normPath)
    | [recBytes] =>
      let recStr ← match String.fromUTF8? recBytes with
        | some s => pure s
        | none => return .error (.invalidUtf8 "ls-tree record")
      let (mode, _, blobOid) ← match parseSingleLsTreeRecord normPath recStr with
        | .ok v => pure v
        | .error e => return .error e
      let sizeStr ← match ← runGitOnRepoChecked cfg repoDir #["cat-file", "-s", blobOid] with
        | .ok s => pure (VandVCore.trimStr s)
        | .error e => return .error e
      let blobSize ← match sizeStr.toNat? with
        | some n => pure n
        | none => return .error (.commandFailed 1 s!"invalid blob size output: {sizeStr}")
      if blobSize.toUInt64 > cfg.maxBlobBytes then
        return .error (.outputTooLarge blobSize cfg.maxBlobBytes.toNat)
      let blobCfg := { cfg with maxOutputBytes := min cfg.maxOutputBytes (cfg.maxBlobBytes + 1) }
      match ← runGitOnRepo blobCfg repoDir #["cat-file", "-p", blobOid] with
      | .error e => return .error e
      | .ok catOut =>
        if catOut.exitCode != 0 then
          return .error (.commandFailed catOut.exitCode (VandVCore.trimStr catOut.stderr))
        if catOut.stdoutBytes.size.toUInt64 > cfg.maxBlobBytes then
          return .error (.outputTooLarge catOut.stdoutBytes.size cfg.maxBlobBytes.toNat)
        match String.fromUTF8? catOut.stdoutBytes with
        | some content => return .ok { path := normPath, mode, blobOid, content }
        | none => return .error (.invalidUtf8 normPath)
    | _ => return .error (.untrustedBlobMode normPath "ambiguous multiple ls-tree records")

@[expose] def extractPrTemplatePathFromYaml (rawYaml : String) : Option String :=
  match VandVCore.parseYaml rawYaml with
  | .ok (.map entries) =>
    match VandVCore.yamlFindEntry entries "pr" with
    | some (.map prEntries) =>
      match VandVCore.yamlFindEntry prEntries "template" with
      | some (.str s) =>
        let t := VandVCore.trimStr s
        if t.isEmpty then none else some t
      | _ => none
    | _ => none
  | _ => none

def loadTrustedRepoConfig
    (cfg : GitExecConfig)
    (repoDir : String)
    (repoId : VandVCore.RepoId)
    (remote : String)
    (defaultBranch : String)
    (transports : List TrustedTransport) : IO (Except GitError LoadedTrustedPolicy) := do
  let trustedSha ← match ← fetchTrustedDefaultBranch cfg repoDir remote defaultBranch transports with
    | .ok sha => pure sha
    | .error e => return .error e
  let cfgBlob ← match ← readTrustedRegularBlob cfg repoDir trustedSha VandVCore.repoConfigFileName with
    | .ok b => pure b
    | .error e => return .error e
  let configDigest ← match VandVCore.PolicyDigest.parse ("git-blob:" ++ cfgBlob.blobOid) with
    | .ok d => pure d
    | .error e => return .error (.decodeError e)
  let (prTemplateRegularBlob, prTemplateContent) ←
    match extractPrTemplatePathFromYaml cfgBlob.content with
    | none => pure (false, none)
    | some tplPath =>
      match ← readTrustedRegularBlob cfg repoDir trustedSha tplPath with
      | .ok tplBlob => pure (true, some tplBlob.content)
      | .error _ => pure (false, none)
  let trustCtx : VandVCore.RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo := repoId
      trustedDefaultBranch := defaultBranch
      trustedCommitSha := trustedSha
      configDigest := configDigest
      prTemplateRegularBlob := prTemplateRegularBlob }
  match VandVCore.decodeRepoConfigYaml trustCtx (.content cfgBlob.content) with
  | .error e => return .error (.decodeError e)
  | .ok decoded =>
    return .ok
      { trustedCommitSha := trustedSha
        configBlobOid := cfgBlob.blobOid
        decoded := decoded
        prTemplateContent := prTemplateContent }

def resolveWorktreePathConfined (worktreeDir : String) (relPath : String) :
    IO (Except GitError String) := do
  if worktreeDir.isEmpty || hasNulChar worktreeDir then
    return .error (.invalidArgument "empty or NUL worktreeDir")
  if relPath.isEmpty || relPath.startsWith "/" || hasNulChar relPath ||
     VandVCore.hasForbiddenControl relPath false || relPath.toList.contains '\\' then
    return .error (.symlinkOrTraversalRefused relPath "relative confined path required")
  let segs := relPath.splitOn "/"
  if segs.isEmpty || segs.any (fun s => s.isEmpty || s == "." || s == "..") then
    return .error (.symlinkOrTraversalRefused relPath "traversal segment refused")
  let cleanRoot := stripTrailingSlashes worktreeDir
  match ← Posix.lstatPath cleanRoot with
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused cleanRoot "symlinked worktree root refused")
  | .error e => return .error (.posixError e)
  | .ok rst =>
    if rst.kind == .symlink then
      return .error (.symlinkOrTraversalRefused cleanRoot "symlinked worktree root refused")
    if rst.kind != .dir then
      return .error (.invalidGitDir cleanRoot "worktree root is not a directory")
  let mut cur := cleanRoot
  for seg in segs do
    cur := joinPath cur seg
    match ← Posix.lstatPath cur with
    | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused cur "symlink component refused")
    | .error e => return .error (.posixError e)
    | .ok st =>
      if st.kind == .symlink then
        return .error (.symlinkOrTraversalRefused cur "symlink component refused")
  match ← Posix.resolveConfined cleanRoot cur with
  | .ok resolved => return .ok resolved
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused cur "symlink refused by resolveConfined")
  | .error .outsideRoot => return .error (.symlinkOrTraversalRefused cur "path escaped worktree root")
  | .error e => return .error (.posixError e)

def readWorktreeFileConfined
    (worktreeDir : String)
    (relPath : String)
    (maxBytes : UInt64 := 1048576) : IO (Except GitError String) := do
  match ← resolveWorktreePathConfined worktreeDir relPath with
  | .error e => return .error e
  | .ok resolved => readUtf8FileNoFollowBounded resolved maxBytes

def worktreePathExistsConfined (worktreeDir : String) (relPath : String) : IO Bool := do
  match ← resolveWorktreePathConfined worktreeDir relPath with
  | .ok _ => return true
  | .error _ => return false

def initBareGateRepo (cfg : GitExecConfig) (bareDir : String) : IO (Except GitError Unit) := do
  if bareDir.isEmpty || hasNulChar bareDir then
    return .error (.invalidArgument "empty or NUL bareDir")
  let cleanBare := stripTrailingSlashes bareDir
  match ← Posix.mkdir0700 cleanBare true with
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused cleanBare "symlinked bareDir refused")
  | .error e => return .error (.posixError e)
  | .ok () =>
    let absBare ← match ← resolveKernelDirPath none cleanBare "bareDir" with
      | .ok p => pure p
      | .error e => return .error e
    match ← runGitRawPgid cfg absBare #["init", "--bare", "--", absBare] with
    | .error e => return .error e
    | .ok out =>
      if out.exitCode != 0 then
        return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))
      match ← runGitOnRepoChecked cfg absBare #["config", "core.repositoryformatversion", "1"] with
      | .error e => return .error e
      | .ok _ =>
        match ← runGitOnRepoChecked cfg absBare #["config", "extensions.worktreeConfig", "true"] with
        | .error e => return .error e
        | .ok _ =>
          match ← runGitOnRepoChecked cfg absBare #["config", "core.hooksPath", "/dev/null"] with
          | .error e => return .error e
          | .ok _ =>
            match ← runGitOnRepoChecked cfg absBare #["rev-parse", "--is-bare-repository"] with
            | .error e => return .error e
            | .ok bareFlag =>
              if VandVCore.trimStr bareFlag != "true" then
                return .error (.invalidGitDir absBare "initialized gate repo is not bare")
              return .ok ()

def addDetachedWorktree
    (cfg : GitExecConfig)
    (bareDir : String)
    (worktreeParentDir : String)
    (worktreeName : String)
    (commitSha : VandVCore.CommitSha) : IO (Except GitError String) := do
  if !VandVCore.isStrictToken worktreeName VandVCore.maxIdentifierBytes ||
     worktreeName == "." || worktreeName == ".." ||
     worktreeName.toList.contains '/' || worktreeName.toList.contains '\\' then
    return .error (.invalidArgument s!"invalid worktree name: {worktreeName}")
  let cleanParent := stripTrailingSlashes worktreeParentDir
  match ← Posix.mkdir0700 cleanParent true with
  | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused cleanParent "symlinked worktree parent refused")
  | .error e => return .error (.posixError e)
  | .ok () =>
    let absParent ← match ← resolveKernelDirPath none cleanParent "worktreeParentDir" with
      | .ok p => pure p
      | .error e => return .error e
    let wtDir := joinPath absParent worktreeName
    match ← Posix.lstatPath wtDir with
    | .error .notFound => pure ()
    | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused wtDir "symlink at worktree path refused")
    | .error e => return .error (.posixError e)
    | .ok _ => return .error (.invalidArgument s!"worktree path already exists: {wtDir}")
    match ← runGitOnRepoChecked cfg bareDir #["worktree", "add", "--detach", "--", wtDir, commitSha.value] with
    | .error e => return .error e
    | .ok _ =>
      let confinedWt ← match ← resolveWorktreePathConfined absParent worktreeName with
        | .ok r => pure r
        | .error e => return .error e
      match ← runGitOnRepoChecked cfg confinedWt #["config", "--worktree", "core.bare", "false"] with
      | .error e => return .error e
      | .ok _ =>
        match ← runGitOnRepoChecked cfg confinedWt #["config", "--worktree", "core.hooksPath", "/dev/null"] with
        | .error e => return .error e
        | .ok _ =>
          match ← revParseCommit cfg confinedWt "HEAD" with
          | .error e => return .error e
          | .ok headSha =>
            if headSha != commitSha then
              return .error (.commandFailed 1 s!"detached worktree HEAD {headSha.value} != {commitSha.value}")
            return .ok confinedWt

def removeDetachedWorktree
    (cfg : GitExecConfig)
    (bareDir : String)
    (worktreeParentDir : String)
    (worktreeDir : String) : IO (Except GitError Unit) := do
  let cleanParent := stripTrailingSlashes worktreeParentDir
  let cleanWt := stripTrailingSlashes worktreeDir
  let confinedWt ← match ← Posix.resolveConfined cleanParent cleanWt with
    | .ok r => pure r
    | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused cleanWt "symlink refused during worktree cleanup")
    | .error .outsideRoot => return .error (.symlinkOrTraversalRefused cleanWt "worktree outside parent root")
    | .error e => return .error (.posixError e)
  match ← runGitOnRepoChecked cfg bareDir #["worktree", "remove", "--force", "--", confinedWt] with
  | .error e => return .error e
  | .ok _ =>
    let _ ← runGitOnRepo cfg bareDir #["worktree", "prune", "--expire", "now"]
    return .ok ()

@[expose] def inProgressSequencerMarkers : List String :=
  ["rebase-merge", "rebase-apply", "MERGE_HEAD", "CHERRY_PICK_HEAD", "REVERT_HEAD"]

def hasInProgressSequencer (gitDir : String) : IO (Except GitError Bool) := do
  for marker in inProgressSequencerMarkers do
    let p := joinPath gitDir marker
    match ← Posix.lstatPath p with
    | .ok _ => return .ok true
    | .error .notFound => pure ()
    | .error e => return .error (.posixError e)
  return .ok false

@[expose] def splitFirstTab (context : String) (recStr : String) :
    Except GitError (String × String) :=
  match recStr.splitOn "\t" with
  | metaPart :: pathFirst :: pathRest =>
    .ok (metaPart, String.intercalate "\t" (pathFirst :: pathRest))
  | _ =>
    .error (.commandFailed 1 s!"malformed {context} record (missing tab)")

def listTrackedSubmodulePaths (cfg : GitExecConfig) (layout : GitLayout) :
    IO (Except GitError (List String)) := do
  let mut subs : List String := []
  match ← runGitOnVerifiedLayout cfg layout #["ls-files", "--stage", "-z"] with
  | .error e => return .error e
  | .ok stageOut =>
    if stageOut.exitCode != 0 then
      return .error (.commandFailed stageOut.exitCode (VandVCore.trimStr stageOut.stderr))
    match splitNulBytes stageOut.stdoutBytes with
    | .error e => return .error e
    | .ok recs =>
      for recBytes in recs do
        match String.fromUTF8? recBytes with
        | none => return .error (.invalidUtf8 "ls-files --stage")
        | some s =>
          match splitFirstTab "ls-files --stage" s with
          | .error e => return .error e
          | .ok (metaPart, path) =>
            if metaPart.startsWith "160000 " && !subs.contains path then
              subs := subs ++ [path]
  match ← runGitOnVerifiedLayout cfg layout #["rev-parse", "--verify", "--quiet", "--end-of-options", "HEAD^{commit}"] with
  | .error e => return .error e
  | .ok headOut =>
    if headOut.exitCode == 0 then
      match ← runGitOnVerifiedLayout cfg layout #["ls-tree", "-r", "-z", "HEAD"] with
      | .error e => return .error e
      | .ok treeOut =>
        if treeOut.exitCode != 0 then
          return .error (.commandFailed treeOut.exitCode (VandVCore.trimStr treeOut.stderr))
        match splitNulBytes treeOut.stdoutBytes with
        | .error e => return .error e
        | .ok recs =>
          for recBytes in recs do
            match String.fromUTF8? recBytes with
            | none => return .error (.invalidUtf8 "ls-tree HEAD")
            | some s =>
              match splitFirstTab "ls-tree HEAD" s with
              | .error e => return .error e
              | .ok (metaPart, path) =>
                if metaPart.startsWith "160000 " && !subs.contains path then
                  subs := subs ++ [path]
  return .ok subs

def probeConfinedSubmoduleDir (repoDir : String) (subRelPath : String) :
    IO (Except GitError (Option String)) := do
  if subRelPath.isEmpty || subRelPath.startsWith "/" || hasNulChar subRelPath ||
     VandVCore.hasForbiddenControl subRelPath false || subRelPath.toList.contains '\\' then
    return .error (.symlinkOrTraversalRefused subRelPath "invalid submodule path")
  let segs := subRelPath.splitOn "/"
  if segs.isEmpty || segs.any (fun s => s.isEmpty || s == "." || s == "..") then
    return .error (.symlinkOrTraversalRefused subRelPath "traversal segment in submodule path refused")
  let cleanRoot := stripTrailingSlashes repoDir
  let rec walk (cur : String) : List String → IO (Except GitError (Option String))
    | [] => return .ok none
    | [last] => do
      let nextCur := joinPath cur last
      match ← Posix.lstatPath nextCur with
      | .error .notFound => return .ok none
      | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused nextCur "symlinked submodule path refused")
      | .error e => return .error (.posixError e)
      | .ok st =>
        if st.kind == .symlink then
          return .error (.symlinkOrTraversalRefused nextCur "symlinked submodule path refused")
        if st.kind != .dir then
          return .ok none
        match ← Posix.resolveConfined cleanRoot nextCur with
        | .ok resolved =>
          let cleanResolved := stripTrailingSlashes resolved
          if cleanResolved.startsWith (cleanRoot ++ "/") then
            return .ok (some cleanResolved)
          else
            return .error (.symlinkOrTraversalRefused nextCur "submodule escaped repo root")
        | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused nextCur "symlink refused by resolveConfined")
        | .error .outsideRoot => return .error (.symlinkOrTraversalRefused nextCur "submodule escaped repo root")
        | .error e => return .error (.posixError e)
    | seg :: rest => do
      let nextCur := joinPath cur seg
      match ← Posix.lstatPath nextCur with
      | .error .notFound => return .ok none
      | .error .symlinkRefused => return .error (.symlinkOrTraversalRefused nextCur "symlinked submodule parent refused")
      | .error e => return .error (.posixError e)
      | .ok st =>
        if st.kind == .symlink then
          return .error (.symlinkOrTraversalRefused nextCur "symlinked submodule parent refused")
        if st.kind != .dir then
          return .ok none
        walk nextCur rest
  walk cleanRoot segs

def scanModulesDirRecursive
    (cfg : GitExecConfig)
    (dirPath : String)
    (allowedWorktrees : List (String × String))
    (unpopulatedRoots : List String := [])
    (maxDepth : Nat := 8) : IO (Except GitError Unit) := do
  match ← Posix.lstatPath dirPath with
  | .error .notFound => return .ok ()
  | .error .symlinkRefused =>
    return .error (.symlinkOrTraversalRefused dirPath "symlinked modules dir refused")
  | .error e => return .error (.posixError e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.symlinkOrTraversalRefused dirPath "symlinked modules dir refused")
    if st.kind != .dir then
      return .error (.invalidGitDir dirPath "modules entry is not a directory")
    let rec walkDir (curDir : String) (remDepth : Nat) : IO (Except GitError Unit) := do
      let canonDir ← match ← resolveKernelDirPath none curDir "git modules dir" with
        | .ok p => pure p
        | .error e => return .error e
      let nestedDotGit := joinPath canonDir ".git"
      match ← Posix.lstatPath nestedDotGit with
      | .error .notFound => pure ()
      | .error .symlinkRefused =>
        return .error (.symlinkOrTraversalRefused nestedDotGit "symlinked nested .git inside modules dir refused")
      | .error e => return .error (.posixError e)
      | .ok nst =>
        if nst.kind == .symlink then
          return .error (.symlinkOrTraversalRefused nestedDotGit "symlinked nested .git inside modules dir refused")
        return .error (.invalidGitDir canonDir "nested .git entry inside modules dir refused")
      let wtPolicy : WorktreeTargetPolicy :=
        match (allowedWorktrees.find? (fun p => p.1 == canonDir)).map (·.2) with
        | some exp => .exactDir canonDir exp
        | none =>
          if unpopulatedRoots.isEmpty then .forbidden
          else .confinedUnderRoots canonDir unpopulatedRoots
      match ← scanConfigFileIfExists (joinPath canonDir "config") false cfg.maxConfigBytes wtPolicy with
      | .error e => return .error e
      | .ok () => pure ()
      match ← scanConfigFileIfExists (joinPath canonDir "config.worktree") false cfg.maxConfigBytes wtPolicy with
      | .error e => return .error e
      | .ok () => pure ()
      match ← scanLegacyRemoteDirEmpty (joinPath canonDir "remotes") "legacy.remotes" with
      | .error e => return .error e
      | .ok () => pure ()
      match ← scanLegacyRemoteDirEmpty (joinPath canonDir "branches") "legacy.branches" with
      | .error e => return .error e
      | .ok () => pure ()
      let commonFile := joinPath canonDir "commondir"
      match ← Posix.lstatPath commonFile with
      | .error .notFound => pure ()
      | .error .symlinkRefused =>
        return .error (.symlinkOrTraversalRefused commonFile "symlinked commondir inside modules dir refused")
      | .error e => return .error (.posixError e)
      | .ok _ =>
        match ← resolveCommonDir canonDir cfg.maxConfigBytes with
        | .error e => return .error e
        | .ok modCommonDir =>
          if modCommonDir != canonDir then
            match ← scanConfigFileIfExists (joinPath modCommonDir "config") true cfg.maxConfigBytes wtPolicy with
            | .error e => return .error e
            | .ok () => pure ()
            match ← scanConfigFileIfExists (joinPath modCommonDir "config.worktree") false cfg.maxConfigBytes wtPolicy with
            | .error e => return .error e
            | .ok () => pure ()
            match ← scanLegacyRemoteDirEmpty (joinPath modCommonDir "remotes") "legacy.remotes" with
            | .error e => return .error e
            | .ok () => pure ()
            match ← scanLegacyRemoteDirEmpty (joinPath modCommonDir "branches") "legacy.branches" with
            | .error e => return .error e
            | .ok () => pure ()
      let hasHead ← match ← Posix.lstatPath (joinPath canonDir "HEAD") with
        | .ok _ => pure true
        | .error .notFound => pure false
        | .error .symlinkRefused =>
          return .error (.symlinkOrTraversalRefused (joinPath canonDir "HEAD") "symlinked HEAD inside modules dir refused")
        | .error e => return .error (.posixError e)
      let hasConfig ← match ← Posix.lstatPath (joinPath canonDir "config") with
        | .ok _ => pure true
        | .error .notFound => pure false
        | .error e => return .error (.posixError e)
      let isModuleGitDir := hasHead || hasConfig
      let entries ←
        try
          (System.FilePath.mk canonDir).readDir
        catch e =>
          return .error (.configUnreadable canonDir s!"unreadable modules dir: {e}")
      let skipGitInternals : List String :=
        ["objects", "refs", "logs", "info", "hooks", "branches", "remotes"]
      for entry in entries do
        let childPath := joinPath canonDir entry.fileName
        match ← Posix.lstatPath childPath with
        | .error .symlinkRefused =>
          return .error (.symlinkOrTraversalRefused childPath "symlink inside git modules dir refused")
        | .error e => return .error (.posixError e)
        | .ok cst =>
          if cst.kind == .symlink then
            return .error (.symlinkOrTraversalRefused childPath "symlink inside git modules dir refused")
          if cst.kind == .dir then
            if !(isModuleGitDir && skipGitInternals.contains entry.fileName) then
              match remDepth with
              | 0 =>
                return .error (.invalidGitDir childPath "git modules directory nesting depth exceeds limit")
              | nextDepth + 1 =>
                match ← walkDir childPath nextDepth with
                | .error e => return .error e
                | .ok () => pure ()
      return .ok ()
    walkDir dirPath maxDepth

def scanPopulatedSubmodulesAndModules
    (cfg : GitExecConfig)
    (layout : GitLayout)
    (maxDepth : Nat := 8) : IO (Except GitError (List String)) := do
  let rec scanTree (curLayout : GitLayout) (remDepth : Nat) :
      IO (Except GitError (List String × List (String × String) × List String)) := do
    let subPaths ← match ← listTrackedSubmodulePaths cfg curLayout with
      | .ok ps => pure ps
      | .error e => return .error e
    let mut allowedWts : List (String × String) := []
    let mut extraModRoots : List String := []
    for subRel in subPaths do
      match ← probeConfinedSubmoduleDir curLayout.repoDir subRel with
      | .error e => return .error e
      | .ok none => pure ()
      | .ok (some confinedSubDir) =>
        let subDotGit := joinPath confinedSubDir ".git"
        match ← Posix.lstatPath subDotGit with
        | .error .notFound => pure ()
        | .error .symlinkRefused =>
          return .error (.symlinkOrTraversalRefused subDotGit "symlinked submodule .git refused")
        | .error e => return .error (.posixError e)
        | .ok dst =>
          if dst.kind == .symlink then
            return .error (.symlinkOrTraversalRefused subDotGit "symlinked submodule .git refused")
          else if dst.kind == .dir || dst.kind == .file then
            match remDepth with
            | 0 =>
              return .error (.invalidGitDir confinedSubDir "populated submodule nesting depth exceeds limit")
            | nextDepth + 1 =>
              let subLayout ← match ← resolveAndScanRepoWithAllowedWorktree cfg confinedSubDir (some confinedSubDir) with
                | .ok l => pure l
                | .error e => return .error e
              allowedWts := allowedWts ++ [(subLayout.gitDir, confinedSubDir)]
              extraModRoots := extraModRoots ++ [joinPath subLayout.commonDir "modules"]
              if subLayout.gitDir != subLayout.commonDir then
                extraModRoots := extraModRoots ++ [joinPath subLayout.gitDir "modules"]
              match ← scanTree subLayout nextDepth with
              | .error e => return .error e
              | .ok (_, nestedWts, nestedMods) =>
                allowedWts := allowedWts ++ nestedWts
                extraModRoots := extraModRoots ++ nestedMods
          else
            return .error (.invalidGitDir subDotGit "unexpected submodule .git file kind")
    return .ok (subPaths, allowedWts, extraModRoots)
  if layout.isBare then
    match ← scanModulesDirRecursive cfg (joinPath layout.commonDir "modules") [] [] maxDepth with
    | .error e => return .error e
    | .ok () =>
      if layout.gitDir != layout.commonDir then
        match ← scanModulesDirRecursive cfg (joinPath layout.gitDir "modules") [] [] maxDepth with
        | .error e => return .error e
        | .ok () => return .ok []
      else
        return .ok []
  else
    let mut unpopRoots : List String := []
    if layout.repoDir.startsWith "/" && layout.repoDir != "/" then
      unpopRoots := [layout.repoDir]
    if let some rawCommonRoot := commonRootFromCommonDir layout.commonDir then
      match ← resolveKernelDirPath none rawCommonRoot "common superproject root" with
      | .ok canonCommonRoot =>
        if canonCommonRoot.startsWith "/" && canonCommonRoot != "/" && !unpopRoots.contains canonCommonRoot then
          unpopRoots := unpopRoots ++ [canonCommonRoot]
      | .error e => return .error e
    let (topSubPaths, allowedWts, extraModRoots) ← match ← scanTree layout maxDepth with
      | .ok v => pure v
      | .error e => return .error e
    let rootMods :=
      if layout.gitDir != layout.commonDir then
        [joinPath layout.commonDir "modules", joinPath layout.gitDir "modules"]
      else
        [joinPath layout.commonDir "modules"]
    for modRoot in (rootMods ++ extraModRoots).eraseDups do
      match ← scanModulesDirRecursive cfg modRoot allowedWts unpopRoots maxDepth with
      | .error e => return .error e
      | .ok () => pure ()
    return .ok topSubPaths

@[expose] def parsePorcelainV1Z
    (recs : List ByteArray)
    (submodulePaths : List String) : Except GitError (List String × Bool × Bool) :=
  let rec go (xs : List ByteArray) (skipNext : Bool) (dirtyRev : List String) (hasUntracked : Bool) (hasDirtySub : Bool) :
      Except GitError (List String × Bool × Bool) :=
    match xs with
    | [] =>
      if skipNext then
        .error (.commandFailed 1 "truncated rename/copy record in git status --porcelain=v1 -z")
      else
        .ok (dirtyRev.reverse, hasUntracked, hasDirtySub)
    | recBytes :: rest =>
      if skipNext then
        go rest false dirtyRev hasUntracked hasDirtySub
      else
        match String.fromUTF8? recBytes with
        | none => .error (.invalidUtf8 "git status porcelain")
        | some entry =>
          let cs := entry.toList
          match cs with
          | x :: y :: ' ' :: pathChars =>
            let path := String.ofList pathChars
            let isRenameOrCopy := x == 'R' || x == 'C' || y == 'R' || y == 'C'
            if x == '?' && y == '?' then
              go rest isRenameOrCopy dirtyRev true hasDirtySub
            else
              let subDirty := hasDirtySub || submodulePaths.contains path
              go rest isRenameOrCopy (entry :: dirtyRev) hasUntracked subDirty
          | _ => .error (.commandFailed 1 "malformed git status --porcelain=v1 -z entry")
  go recs false [] false false

@[expose] def parseLsFilesVerboseZ (recs : List ByteArray) : Except GitError (Bool × List String) :=
  let rec go (xs : List ByteArray) (hasHiddenFlag : Bool) (unmergedRev : List String) :
      Except GitError (Bool × List String) :=
    match xs with
    | [] => .ok (hasHiddenFlag, unmergedRev.reverse)
    | recBytes :: rest =>
      match String.fromUTF8? recBytes with
      | none => .error (.invalidUtf8 "git ls-files -v")
      | some entry =>
        match entry.toList with
        | tag :: ' ' :: _ =>
          if 'a' <= tag && tag <= 'z' then
            go rest true unmergedRev
          else if tag == 'S' then
            go rest true unmergedRev
          else if tag == 'M' then
            go rest hasHiddenFlag (entry :: unmergedRev)
          else if tag == 'H' then
            go rest hasHiddenFlag unmergedRev
          else
            .error (.commandFailed 1 s!"unexpected git ls-files -v tag: {tag}")
        | _ => .error (.commandFailed 1 "malformed git ls-files -v -z entry")
  go recs false []

def probeRawGitStatus (cfg : GitExecConfig) (worktreeDir : String) :
    IO (Except GitError VandVCore.RawGitStatusPayload) := do
  let layout ← match ← resolveAndScanRepo cfg worktreeDir with
    | .ok l => pure l
    | .error e => return .error e
  if layout.isBare then
    return .error (.invalidGitDir worktreeDir "bare repository is not a worktree")
  let subPaths ← match ← scanPopulatedSubmodulesAndModules cfg layout with
    | .ok ps => pure ps
    | .error e => return .error e
  let hasSeq ← match ← hasInProgressSequencer layout.gitDir with
    | .ok b => pure b
    | .error _ =>
      return .ok
        { readable := false
          hasInProgressGitOp := false
          porcelainEntries := []
          hasUntracked := false
          hasAssumeUnchangedOrSkipWorktree := false
          hasDirtySubmodule := false }
  let statusOut ← match ← runGitOnVerifiedLayout cfg layout #["status", "--porcelain=v1", "-z", "-uall", "--ignored=no", "--ignore-submodules=none"] with
    | .ok o => pure o
    | .error e => return .error e
  if statusOut.exitCode != 0 then
    return .ok
      { readable := false
        hasInProgressGitOp := hasSeq
        porcelainEntries := []
        hasUntracked := false
        hasAssumeUnchangedOrSkipWorktree := false
        hasDirtySubmodule := false }
  let statusRecs ← match splitNulBytes statusOut.stdoutBytes with
    | .ok rs => pure rs
    | .error _ =>
      return .ok
        { readable := false
          hasInProgressGitOp := hasSeq
          porcelainEntries := []
          hasUntracked := false
          hasAssumeUnchangedOrSkipWorktree := false
          hasDirtySubmodule := false }
  let (porcelainEntries, hasUntracked, hasDirtySub) ←
    match parsePorcelainV1Z statusRecs subPaths with
    | .ok v => pure v
    | .error _ =>
      return .ok
        { readable := false
          hasInProgressGitOp := hasSeq
          porcelainEntries := []
          hasUntracked := false
          hasAssumeUnchangedOrSkipWorktree := false
          hasDirtySubmodule := false }
  let lsFilesOut ← match ← runGitOnVerifiedLayout cfg layout #["ls-files", "-v", "-z"] with
    | .ok o => pure o
    | .error e => return .error e
  if lsFilesOut.exitCode != 0 then
    return .ok
      { readable := false
        hasInProgressGitOp := hasSeq
        porcelainEntries := porcelainEntries
        hasUntracked := hasUntracked
        hasAssumeUnchangedOrSkipWorktree := false
        hasDirtySubmodule := hasDirtySub }
  let lsRecs ← match splitNulBytes lsFilesOut.stdoutBytes with
    | .ok rs => pure rs
    | .error _ =>
      return .ok
        { readable := false
          hasInProgressGitOp := hasSeq
          porcelainEntries := porcelainEntries
          hasUntracked := hasUntracked
          hasAssumeUnchangedOrSkipWorktree := false
          hasDirtySubmodule := hasDirtySub }
  match parseLsFilesVerboseZ lsRecs with
  | .error _ =>
    return .ok
      { readable := false
        hasInProgressGitOp := hasSeq
        porcelainEntries := porcelainEntries
        hasUntracked := hasUntracked
        hasAssumeUnchangedOrSkipWorktree := false
        hasDirtySubmodule := hasDirtySub }
  | .ok (hasHiddenFlag, unmergedEntries) =>
    return .ok
      { readable := true
        hasInProgressGitOp := hasSeq
        porcelainEntries := porcelainEntries ++ unmergedEntries
        hasUntracked := hasUntracked
        hasAssumeUnchangedOrSkipWorktree := hasHiddenFlag
        hasDirtySubmodule := hasDirtySub }

def probeWorktreeCleanliness (cfg : GitExecConfig) (worktreeDir : String) :
    IO (Except GitError VandVCore.WorktreeCleanliness) := do
  match ← probeRawGitStatus cfg worktreeDir with
  | .error e => return .error e
  | .ok raw =>
    match VandVCore.decodeGitCleanliness raw with
    | .ok cl => return .ok cl
    | .error e => return .error (.decodeError e)

def diffNoExt (cfg : GitExecConfig) (repoDir : String) (args : Array String) :
    IO (Except GitError String) := do
  let layout ← match ← resolveAndScanRepo cfg repoDir with
    | .ok l => pure l
    | .error e => return .error e
  if !layout.isBare then
    match ← scanPopulatedSubmodulesAndModules cfg layout with
    | .error e => return .error e
    | .ok _ => pure ()
  match ← runGitOnVerifiedLayout cfg layout (#["diff", "--no-ext-diff", "--no-textconv", "--ignore-submodules=none"] ++ args) with
  | .error e => return .error e
  | .ok out =>
    if out.exitCode != 0 then
      return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))
    match String.fromUTF8? out.stdoutBytes with
    | some s => return .ok s
    | none => return .error (.invalidUtf8 "git diff stdout")

def currentBranchRef (cfg : GitExecConfig) (worktreeDir : String) :
    IO (Except GitError (Option String)) := do
  match ← runGitOnRepo cfg worktreeDir #["symbolic-ref", "--quiet", "HEAD"] with
  | .error e => return .error e
  | .ok out =>
    if out.exitCode == 0 then
      match String.fromUTF8? out.stdoutBytes with
      | some s => return .ok (some (VandVCore.trimStr s))
      | none => return .error (.invalidUtf8 "symbolic-ref HEAD")
    else if out.exitCode == 1 then
      return .ok none
    else
      return .error (.commandFailed out.exitCode (VandVCore.trimStr out.stderr))

def directRefTarget (cfg : GitExecConfig) (repoDir : String) (fullRef : String) :
    IO (Except GitError (Option VandVCore.CommitSha)) := do
  if !isValidRefName fullRef then
    return .error (.invalidArgument s!"invalid ref: {fullRef}")
  match ← runGitOnRepo cfg repoDir #["symbolic-ref", "--quiet", "--no-recurse", fullRef] with
  | .error e => return .error e
  | .ok symOut =>
    if symOut.exitCode == 0 then
      return .error (.invalidArgument s!"symbolic ref refused where direct ref required: {fullRef}")
    else if symOut.exitCode != 1 then
      return .error (.commandFailed symOut.exitCode (VandVCore.trimStr symOut.stderr))
    match ← runGitOnRepo cfg repoDir #["rev-parse", "--verify", "--quiet", "--end-of-options", fullRef ++ "^{commit}"] with
    | .error e => return .error e
    | .ok revOut =>
      if revOut.exitCode != 0 then
        return .ok none
      match String.fromUTF8? revOut.stdoutBytes with
      | none => return .error (.invalidUtf8 "rev-parse ref")
      | some raw =>
        match VandVCore.CommitSha.parse raw with
        | .ok sha => return .ok (some sha)
        | .error e => return .error (.decodeError e)

def updateRefCas
    (cfg : GitExecConfig)
    (repoDir : String)
    (fullRef : String)
    (newOid : VandVCore.CommitSha)
    (expectedOldOid : Option VandVCore.CommitSha) : IO (Except GitError Unit) := do
  if !isValidRefName fullRef then
    return .error (.invalidArgument s!"invalid ref: {fullRef}")
  let oldStr :=
    match expectedOldOid with
    | some old => old.value
    | none => VandVCore.nullCommitShaStr
  match ← runGitOnRepoChecked cfg repoDir #["update-ref", "--no-deref", fullRef, newOid.value, oldStr] with
  | .ok _ => return .ok ()
  | .error e => return .error e

def deleteRefCas
    (cfg : GitExecConfig)
    (repoDir : String)
    (fullRef : String)
    (expectedOldOid : VandVCore.CommitSha) : IO (Except GitError Unit) := do
  if !isValidRefName fullRef then
    return .error (.invalidArgument s!"invalid ref: {fullRef}")
  match ← runGitOnRepoChecked cfg repoDir #["update-ref", "--no-deref", "-d", fullRef, expectedOldOid.value] with
  | .ok _ => return .ok ()
  | .error e => return .error e

@[expose] def encodeRefTxnLine : RefTxnOp → Except GitError String
  | .create fullRef newOid =>
    if !isValidRefName fullRef then
      .error (.invalidArgument s!"invalid ref in transaction: {fullRef}")
    else
      .ok s!"create {fullRef} {newOid.value}\n"
  | .update fullRef newOid oldOid? =>
    if !isValidRefName fullRef then
      .error (.invalidArgument s!"invalid ref in transaction: {fullRef}")
    else
      let oldStr := match oldOid? with | some o => o.value | none => VandVCore.nullCommitShaStr
      .ok s!"update {fullRef} {newOid.value} {oldStr}\n"
  | .delete fullRef oldOid =>
    if !isValidRefName fullRef then
      .error (.invalidArgument s!"invalid ref in transaction: {fullRef}")
    else
      .ok s!"delete {fullRef} {oldOid.value}\n"
  | .verify fullRef oldOid? =>
    if !isValidRefName fullRef then
      .error (.invalidArgument s!"invalid ref in transaction: {fullRef}")
    else
      let oldStr := match oldOid? with | some o => o.value | none => VandVCore.nullCommitShaStr
      .ok s!"verify {fullRef} {oldStr}\n"

def applyRefTransactionAtomic
    (cfg : GitExecConfig)
    (repoDir : String)
    (ops : List RefTxnOp) : IO (Except GitError Unit) := do
  if ops.isEmpty then
    return .error (.invalidArgument "empty ref transaction")
  let mut payload := ""
  for op in ops do
    match encodeRefTxnLine op with
    | .error e => return .error e
    | .ok line => payload := payload ++ line
  match ← runGitOnRepoChecked cfg repoDir #["update-ref", "--no-deref", "--stdin"] [] [] (some payload) with
  | .ok _ => return .ok ()
  | .error e => return .error e

end VandVShell.Git
