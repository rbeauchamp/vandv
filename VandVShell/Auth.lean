module

public import VandVCore.Types
public import VandVShell.Posix

public section

namespace VandVShell.Auth

def agentTurnEnvVar : String := "VANDV_AGENT_TURN"
def repoCommandEnvVar : String := "VANDV_REPO_COMMAND"
def legacyGateEnvVar : String := "NO_MISTAKES_GATE"

def blockedAncestryCommands : List String :=
  [ "vandv",
    "no-mistakes",
    "agy",
    "claude",
    "codex",
    "gemini",
    "aider",
    "opencode",
    "acpx",
    "cursor-agent",
    "copilot-agent" ]

def nestedEnvMarkerVars : List String :=
  [agentTurnEnvVar, repoCommandEnvVar, legacyGateEnvVar]

def scrubbedExactEnvKeysLower : List String :=
  [ "gh_token",
    "github_token",
    "gh_enterprise_token",
    "github_enterprise_token",
    "ssh_auth_sock",
    "ssh_agent_pid",
    "ssh_askpass",
    "ssh_askpass_require",
    "ld_preload",
    "ld_library_path",
    "ld_audit",
    "ld_debug",
    "git_ssh",
    "git_ssh_command",
    "git_askpass",
    "git_exec_path",
    "git_config_parameters",
    "git_config_count",
    "git_external_diff",
    "git_dir",
    "git_work_tree",
    "git_index_file",
    "git_object_directory",
    "git_alternate_object_directories",
    "git_common_dir",
    "git_template_dir",
    "git_editor",
    "git_sequence_editor",
    "git_proxy_command",
    "git_pager" ]

def scrubbedEnvKeyPrefixesLower : List String :=
  [ "dyld_",
    "git_config_key_",
    "git_config_value_",
    "vandv_owner_" ]

inductive OperatorChannel where
  | interactiveTty
  | explicitOperatorChannel (channelId : String) (attestedByHost : Bool)
  deriving @[expose] DecidableEq, @[expose] Repr

structure OwnerAuthConfig where
  channel : OperatorChannel := .interactiveTty
  maxAncestryDepth : Nat := 64
  extraBlockedAncestors : List String := []
  deriving @[expose] DecidableEq, @[expose] Repr

structure OwnerAuthEvidence where
  isStdinTty : Bool
  hasControllingTty : Bool
  selfPid : UInt32
  ancestry : List Posix.ProcInfo
  envMarkers : List (String × String)
  isSinglePathCommand : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

inductive AuthError where
  | nonInteractiveTtyRequired (isStdinTty : Bool) (hasControllingTty : Bool)
  | unverifiedOperatorChannel (detail : String)
  | nestedAgentEnvironment (marker : String) (value : String)
  | ancestryUnavailable (detail : String)
  | agentProcessAncestryDetected (pid : UInt32) (command : String) (matchedToken : String)
  | authorityRejected (err : VandVCore.DecodeError)
  | envCaptureFailed (detail : String)
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def asciiLowerChar (c : Char) : Char :=
  if 'A' <= c && c <= 'Z' then Char.ofNat (c.toNat + 32) else c

@[expose] def asciiLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

@[expose] def hasPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, s :: ss => p == s && hasPrefixChars ps ss

@[expose] def strStartsWith (s pre : String) : Bool :=
  hasPrefixChars pre.toList s.toList

@[expose] def isForbiddenEnvKey (rawKey : String) : Bool :=
  let key := asciiLower (VandVCore.trimStr rawKey)
  key.isEmpty ||
  scrubbedExactEnvKeysLower.contains key ||
  scrubbedEnvKeyPrefixesLower.any (fun pre => strStartsWith key pre)

@[expose] def splitEnvEntry (entry : String) : Option (String × String) :=
  let rec go : List Char → List Char → Option (String × String)
    | [], _ => none
    | '=' :: rest, keyRev =>
      let key := String.ofList keyRev.reverse
      if key.isEmpty then none else some (key, String.ofList rest)
    | c :: rest, keyRev =>
      if c == Char.ofNat 0 then none else go rest (c :: keyRev)
  if entry.toList.contains (Char.ofNat 0) then none else go entry.toList []

@[expose] def filterEnvByKey (env : Array String) (keep : String → Bool) : Array String :=
  env.foldl
    (fun acc entry =>
      match splitEnvEntry entry with
      | some (k, _) => if keep k then acc.push entry else acc
      | none => acc)
    #[]

@[expose] def dedupEnvLastWins (entries : Array String) : Array String :=
  let revDedup :=
    entries.toList.reverse.foldl
      (fun (acc : List String × List String) entry =>
        match splitEnvEntry entry with
        | some (k, _) =>
          if acc.1.contains k then acc
          else (k :: acc.1, entry :: acc.2)
        | none => acc)
      ([], [])
  revDedup.2.toArray

@[expose] def mergeEnvEntries (base : Array String) (overrides : Array String) : Array String :=
  dedupEnvLastWins (base ++ overrides)

@[expose] def scrubAgentEnv (env : Array String) : Array String :=
  let cleaned :=
    filterEnvByKey env fun k =>
      let kl := asciiLower k
      !isForbiddenEnvKey k &&
      kl != asciiLower agentTurnEnvVar &&
      kl != "git_terminal_prompt"
  (cleaned.push "GIT_TERMINAL_PROMPT=0").push (agentTurnEnvVar ++ "=1")

@[expose] def scrubRepoCommandEnv (env : Array String) : Array String :=
  let cleaned :=
    filterEnvByKey env fun k =>
      let kl := asciiLower k
      !isForbiddenEnvKey k &&
      kl != asciiLower repoCommandEnvVar &&
      kl != "git_terminal_prompt"
  (cleaned.push "GIT_TERMINAL_PROMPT=0").push (repoCommandEnvVar ++ "=1")

def splitNullTerminatedBytes (data : ByteArray) : Array String :=
  let n := data.size
  let rec go (idx start : Nat) (acc : Array String) : Nat → Array String
    | 0 => acc
    | fuel + 1 =>
      if idx >= n then
        if start < n then
          match String.fromUTF8? (data.extract start n) with
          | some s => if s.isEmpty then acc else acc.push s
          | none => acc
        else
          acc
      else
        if data[idx]? == some 0 then
          let acc' :=
            if start < idx then
              match String.fromUTF8? (data.extract start idx) with
              | some s => if s.isEmpty then acc else acc.push s
              | none => acc
            else
              acc
          go (idx + 1) (idx + 1) acc' fuel
        else
          go (idx + 1) start acc fuel
  go 0 0 #[] (n + 1)

def loaderEnvClearList : Array (String × Option String) :=
  #[ ("LD_PRELOAD", none),
     ("LD_LIBRARY_PATH", none),
     ("LD_AUDIT", none),
     ("LD_DEBUG", none),
     ("DYLD_INSERT_LIBRARIES", none),
     ("DYLD_LIBRARY_PATH", none),
     ("DYLD_FALLBACK_LIBRARY_PATH", none),
     ("DYLD_FRAMEWORK_PATH", none),
     ("DYLD_FALLBACK_FRAMEWORK_PATH", none),
     ("DYLD_FORCE_FLAT_NAMESPACE", none),
     ("DYLD_IMAGE_SUFFIX", none),
     ("DYLD_SHARED_REGION", none) ]

def captureAmbientEnv : IO (Except AuthError (Array String)) := do
  let procEnvironRes ←
    try
      let bytes ← IO.FS.readBinFile (System.FilePath.mk "/proc/self/environ")
      pure (some (splitNullTerminatedBytes bytes))
    catch _ =>
      pure none
  match procEnvironRes with
  | some entries => return .ok entries
  | none =>
    try
      let child ← IO.Process.spawn
        { cmd := "/usr/bin/env"
          args := #["-0"]
          env := loaderEnvClearList
          stdin := .null
          stdout := .piped
          stderr := .null }
      let bytes ← child.stdout.readBinToEnd
      let code ← child.wait
      if code != 0 then
        return .error (.envCaptureFailed s!"/usr/bin/env -0 exited with code {code}")
      return .ok (splitNullTerminatedBytes bytes)
    catch e =>
      return .error (.envCaptureFailed (toString e))

def scrubCurrentAgentEnv (extraEnv : Array String := #[]) : IO (Except AuthError (Array String)) := do
  match ← captureAmbientEnv with
  | .error err => return .error err
  | .ok ambient => return .ok (scrubAgentEnv (mergeEnvEntries ambient extraEnv))

def scrubCurrentRepoCommandEnv (extraEnv : Array String := #[]) : IO (Except AuthError (Array String)) := do
  match ← captureAmbientEnv with
  | .error err => return .error err
  | .ok ambient => return .ok (scrubRepoCommandEnv (mergeEnvEntries ambient extraEnv))

@[expose] def basenameOf (path : String) : String :=
  let trimmed := VandVCore.trimStr path
  let revNoSlash := trimmed.toList.reverse.dropWhile (· == '/')
  let baseRev := revNoSlash.takeWhile (· != '/')
  String.ofList baseRev.reverse

@[expose] def splitAsciiSpaceTokens (s : String) : List String :=
  let rec go : List Char → List Char → List String → List String
    | [], cur, acc =>
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc'.reverse
    | c :: rest, cur, acc =>
      if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
        let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] acc'
      else
        go rest (c :: cur) acc
  go s.toList [] []

@[expose] def isShellWrapperName (name : String) : Bool :=
  ["sh", "bash", "zsh", "dash", "ash", "ksh", "node", "python", "python3", "ruby", "perl"].contains name

@[expose] def envTargetToken : List String → Option String
  | [] => none
  | tok :: rest =>
    if tok == "--" then
      rest.head?
    else if tok == "-u" || tok == "-C" || tok == "-S" then
      match rest with
      | _ :: tail => envTargetToken tail
      | [] => none
    else if tok.startsWith "-" then
      envTargetToken rest
    else if tok.toList.contains '=' then
      envTargetToken rest
    else
      some tok

@[expose] def shellScriptTargetToken : List String → Option String
  | [] => none
  | tok :: rest =>
    if tok == "-c" || tok == "-lc" || tok == "-ec" || tok == "-euo" then
      none
    else if tok == "--" then
      rest.head?
    else if tok.startsWith "-" then
      if tok.toList.contains 'c' then none else shellScriptTargetToken rest
    else
      some tok

@[expose] def extractProcessExeNames (isSinglePath : Bool) (command : String) : List String :=
  let trimmed := VandVCore.trimStr command
  if trimmed.isEmpty then
    []
  else if isSinglePath then
    let base := asciiLower (basenameOf trimmed)
    if base.isEmpty then [] else [base]
  else
    match splitAsciiSpaceTokens trimmed with
    | [] => []
    | first :: rest =>
      let b0 := asciiLower (basenameOf first)
      if b0.isEmpty then
        []
      else if b0 == "env" then
        match envTargetToken rest with
        | some wrapped =>
          let bw := asciiLower (basenameOf wrapped)
          if bw.isEmpty || bw == b0 then [b0] else [b0, bw]
        | none => [b0]
      else if isShellWrapperName b0 then
        match shellScriptTargetToken rest with
        | some scriptTok =>
          let bs := asciiLower (basenameOf scriptTok)
          if bs.isEmpty || bs == b0 then [b0] else [b0, bs]
        | none => [b0]
      else
        [b0]

@[expose] def firstBlockedToken? (blockedLower : List String) (candidates : List String) : Option String :=
  candidates.find? fun c => blockedLower.contains c

@[expose] def findBlockedAncestor?
    (blockedLower : List String)
    (isSinglePath : Bool)
    (ancestors : List Posix.ProcInfo) : Option (Posix.ProcInfo × String) :=
  ancestors.findSome? fun info =>
    let names := extractProcessExeNames isSinglePath info.command
    (firstBlockedToken? blockedLower names).map fun tok => (info, tok)

@[expose] def evaluateOwnerAuth
    (cfg : OwnerAuthConfig)
    (ev : OwnerAuthEvidence)
    (ownership : VandVCore.RepoOwnership)
    (actor : VandVCore.ActorId)
    (principal : VandVCore.Principal)
    (changeAuthorsAndFixers : List VandVCore.ActorId) :
    Except AuthError VandVCore.OwnerAuthorityProof :=
  match cfg.channel with
  | .interactiveTty =>
    if !ev.isStdinTty || !ev.hasControllingTty then
      .error (.nonInteractiveTtyRequired ev.isStdinTty ev.hasControllingTty)
    else
      evaluateAncestryAndMint
  | .explicitOperatorChannel channelId attested =>
    let cid := VandVCore.trimStr channelId
    if !attested then
      .error (.unverifiedOperatorChannel "explicit operator channel was not attested by host")
    else if !VandVCore.isStrictToken cid VandVCore.maxIdentifierBytes then
      .error (.unverifiedOperatorChannel "explicit operator channel identifier is empty or invalid")
    else
      evaluateAncestryAndMint
where
  evaluateAncestryAndMint : Except AuthError VandVCore.OwnerAuthorityProof :=
    if cfg.maxAncestryDepth == 0 then
      .error (.ancestryUnavailable "maxAncestryDepth must be positive")
    else
      match ev.envMarkers with
      | (marker, val) :: _ => .error (.nestedAgentEnvironment marker val)
      | [] =>
        match ev.ancestry with
        | [] => .error (.ancestryUnavailable "process ancestry chain is empty")
        | first :: rest =>
          if first.pid != ev.selfPid then
            .error (.ancestryUnavailable s!"ancestry head pid {first.pid} does not match self pid {ev.selfPid}")
          else if first.ppid != 0 && rest.isEmpty then
            .error (.ancestryUnavailable s!"parent process {first.ppid} could not be inspected")
          else
            let strictAncestors := rest.filter fun info => info.pid != ev.selfPid
            let blockedLower :=
              (blockedAncestryCommands ++ cfg.extraBlockedAncestors).map fun s =>
                asciiLower (VandVCore.trimStr s)
            match findBlockedAncestor? blockedLower ev.isSinglePathCommand strictAncestors with
            | some (info, tok) => .error (.agentProcessAncestryDetected info.pid info.command tok)
            | none =>
              let truncated :=
                ev.ancestry.length >= cfg.maxAncestryDepth &&
                match ev.ancestry.getLast? with
                | some last => last.ppid != 0 && last.ppid != last.pid
                | none => true
              if truncated then
                .error (.ancestryUnavailable s!"process ancestry truncated at depth limit {cfg.maxAncestryDepth} before reaching init root")
              else
                match VandVCore.AuthorityProof.mintOwner
                  ownership actor principal .explicitInteractive changeAuthorsAndFixers with
                | .ok proof => .ok proof
                | .error err => .error (.authorityRejected err)

def collectNestedEnvMarkers : IO (List (String × String)) := do
  let mut found : List (String × String) := []
  for varName in nestedEnvMarkerVars do
    match ← IO.getEnv varName with
    | some val =>
      let trimmed := VandVCore.trimStr val
      if !trimmed.isEmpty then
        found := found ++ [(varName, trimmed)]
    | none => pure ()
  return found

def probeOwnerAuth (maxDepth : Nat := 64) : IO OwnerAuthEvidence := do
  let stdinTty ← Posix.isStdinTty
  let ctrlTty ← Posix.hasControllingTty
  let selfPid ← Posix.getPid
  let ancestry ← Posix.procAncestry selfPid maxDepth
  let envMarkers ← collectNestedEnvMarkers
  return
    { isStdinTty := stdinTty
      hasControllingTty := ctrlTty
      selfPid := selfPid
      ancestry := ancestry
      envMarkers := envMarkers
      isSinglePathCommand := System.Platform.isOSX }

def authenticateOwner
    (cfg : OwnerAuthConfig)
    (ownership : VandVCore.RepoOwnership)
    (actor : VandVCore.ActorId)
    (principal : VandVCore.Principal)
    (changeAuthorsAndFixers : List VandVCore.ActorId) :
    IO (Except AuthError VandVCore.OwnerAuthorityProof) := do
  let ev ← probeOwnerAuth cfg.maxAncestryDepth
  return evaluateOwnerAuth cfg ev ownership actor principal changeAuthorsAndFixers

def authenticateOwnerProof
    (cfg : OwnerAuthConfig)
    (ownership : VandVCore.RepoOwnership)
    (actor : VandVCore.ActorId)
    (principal : VandVCore.Principal)
    (changeAuthorsAndFixers : List VandVCore.ActorId) :
    IO (Except AuthError VandVCore.AuthorityProof) := do
  match ← authenticateOwner cfg ownership actor principal changeAuthorsAndFixers with
  | .ok proof => return .ok (.owner proof)
  | .error err => return .error err

end VandVShell.Auth
