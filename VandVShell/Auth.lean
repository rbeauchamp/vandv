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
    "git_config",
    "git_config_global",
    "git_config_system",
    "git_http_extraheader",
    "git_allow_protocol",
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
  [ "ld_",
    "dyld_",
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

def loaderEnvUnsetArgs : Array String :=
  #[ "-u", "LD_PRELOAD",
     "-u", "LD_LIBRARY_PATH",
     "-u", "LD_AUDIT",
     "-u", "LD_DEBUG",
     "-u", "DYLD_INSERT_LIBRARIES",
     "-u", "DYLD_LIBRARY_PATH",
     "-u", "DYLD_FALLBACK_LIBRARY_PATH",
     "-u", "DYLD_FRAMEWORK_PATH",
     "-u", "DYLD_FALLBACK_FRAMEWORK_PATH",
     "-u", "DYLD_FORCE_FLAT_NAMESPACE",
     "-u", "DYLD_IMAGE_SUFFIX",
     "-u", "DYLD_SHARED_REGION",
     "-0" ]

private def stripTrailingSlashesAuth (p : String) : String :=
  if p.isEmpty then
    ""
  else
    let rev := p.toList.reverse.dropWhile (· == '/')
    if rev.isEmpty then "/" else String.ofList rev.reverse

private def allocTempCaptureDir (baseRoot : String) (dirPrefix : String) :
    IO (Except AuthError (String × Posix.StatInfo)) := do
  let pid ← Posix.getPid
  let cleanRoot := stripTrailingSlashesAuth baseRoot
  let rec attempt : Nat → IO (Except AuthError (String × Posix.StatInfo))
    | 0 => pure (.error (.envCaptureFailed s!"failed to allocate temp capture dir under {cleanRoot}"))
    | fuel + 1 => do
      let ns ← IO.monoNanosNow
      let rnd ← IO.rand 0 0xFFFFFFFF
      let cand := s!"{cleanRoot}/{dirPrefix}-{pid}-{ns}-{rnd}"
      match ← Posix.mkdir0700 cand false with
      | .ok () =>
        match ← Posix.lstatPath cand with
        | .ok st =>
          if st.kind == .dir && st.mode == 0o700 then
            return .ok (cand, st)
          else
            return .error (.envCaptureFailed s!"temp capture dir {cand} failed 0700 check")
        | .error e => return .error (.envCaptureFailed s!"lstat temp capture dir failed: {reprStr e}")
      | .error (.osError _) => attempt fuel
      | .error e => return .error (.envCaptureFailed s!"mkdir0700 temp capture dir failed: {reprStr e}")
  attempt 16

private def cleanupTempCaptureDir (dir : String) (expectedStat : Posix.StatInfo) : IO Unit := do
  match ← Posix.lstatPath dir with
  | .ok st =>
    if st.kind == .dir && st.dev == expectedStat.dev && st.ino == expectedStat.ino then
      try
        IO.FS.removeDirAll (System.FilePath.mk dir)
      catch _ =>
        pure ()
  | .error _ => pure ()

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
    let tmpBase :=
      match ← IO.getEnv "TMPDIR" with
      | some t =>
        let trimmed := VandVCore.trimStr t
        if trimmed.isEmpty then "/tmp" else trimmed
      | none => "/tmp"
    match ← allocTempCaptureDir tmpBase "vandv-env" with
    | .error err => return .error err
    | .ok (tmpDir, dirStat) =>
      let outPath := tmpDir ++ "/env.out"
      try
        match ← Posix.openFile0600 outPath true true with
        | .error err => return .error (.envCaptureFailed s!"open env capture file failed: {reprStr err}")
        | .ok outFd =>
          let runRes ← Posix.runPgid "/usr/bin/env" loaderEnvUnsetArgs true #[] "" (some outFd) none 5000 1000
          let _ ← Posix.closeFd outFd
          match runRes with
          | .error err => return .error (.envCaptureFailed s!"/usr/bin/env -0 runPgid failed: {reprStr err}")
          | .ok procRes =>
            if procRes.timedOut then
              return .error (.envCaptureFailed "/usr/bin/env -0 timed out")
            if procRes.exitCode != 0 then
              return .error (.envCaptureFailed s!"/usr/bin/env -0 exited with code {procRes.exitCode}")
            let bytesRes : Except AuthError ByteArray ←
              try
                let bytes ← IO.FS.readBinFile (System.FilePath.mk outPath)
                pure (.ok bytes)
              catch e =>
                pure (.error (.envCaptureFailed (toString e)))
            match bytesRes with
            | .ok bytes => return .ok (splitNullTerminatedBytes bytes)
            | .error err => return .error err
      finally
        cleanupTempCaptureDir tmpDir dirStat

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

@[expose] def isPosixShellName (name : String) : Bool :=
  ["sh", "bash", "zsh", "dash", "ash", "ksh"].contains name

@[expose] def isShellWrapperName (name : String) : Bool :=
  isPosixShellName name || ["node", "python", "python3", "ruby", "perl"].contains name

inductive EnvShortFlagEffect where
  | takesNextArg
  | splitString (inlineRest : String)
  | standalone
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def classifyEnvShortFlags : List Char → EnvShortFlagEffect
  | [] => .standalone
  | 'u' :: [] => .takesNextArg
  | 'u' :: _ => .standalone
  | 'C' :: [] => .takesNextArg
  | 'C' :: _ => .standalone
  | 'a' :: [] => .takesNextArg
  | 'a' :: _ => .standalone
  | 'S' :: rest => .splitString (String.ofList rest)
  | _ :: rest => classifyEnvShortFlags rest

@[expose] def skipEnvAssignments : List String → Option (String × List String)
  | [] => none
  | tok :: rest =>
    if tok.toList.contains '=' then
      skipEnvAssignments rest
    else
      some (tok, rest)

@[expose] def envTargetAndRestAux : Nat → List String → Option (String × List String)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tok :: rest =>
    if tok == "--" then
      skipEnvAssignments rest
    else if tok == "--unset" || tok == "--chdir" || tok == "--argv0" then
      match rest with
      | _ :: tail => envTargetAndRestAux fuel tail
      | [] => none
    else if tok == "--split-string" then
      envTargetAndRestAux fuel rest
    else if tok.startsWith "--split-string=" then
      let sub := (tok.dropPrefix "--split-string=").toString
      if sub.isEmpty then envTargetAndRestAux fuel rest
      else envTargetAndRestAux fuel (sub :: rest)
    else if tok.startsWith "--" || tok == "-" then
      envTargetAndRestAux fuel rest
    else if tok.startsWith "-" then
      match classifyEnvShortFlags ((tok.dropPrefix "-").toString.toList) with
      | .takesNextArg =>
        match rest with
        | _ :: tail => envTargetAndRestAux fuel tail
        | [] => none
      | .splitString inlineRest =>
        if inlineRest.isEmpty then envTargetAndRestAux fuel rest
        else envTargetAndRestAux fuel (inlineRest :: rest)
      | .standalone => envTargetAndRestAux fuel rest
    else if tok.toList.contains '=' then
      envTargetAndRestAux fuel rest
    else
      some (tok, rest)

@[expose] def envTargetAndRest (tokens : List String) : Option (String × List String) :=
  envTargetAndRestAux (tokens.length * 2 + 1) tokens

inductive ShortFlagEffect where
  | inlineCommand
  | consumeArgs (count : Nat)
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def classifyPosixShellShortFlags (allowInlineC : Bool) (chars : List Char) : ShortFlagEffect :=
  if allowInlineC && chars.contains 'c' then
    .inlineCommand
  else
    .consumeArgs (chars.filter (· == 'o')).length

@[expose] def dropExactArgs? : Nat → List String → Option (List String)
  | 0, xs => some xs
  | _ + 1, [] => none
  | n + 1, _ :: xs => dropExactArgs? n xs

@[expose] def nodeValueFlags : List String :=
  [ "-r",
    "--require",
    "--import",
    "--loader",
    "-C",
    "--conditions",
    "--env-file",
    "--redirect-warnings",
    "--title",
    "--diagnostic-dir",
    "--icu-data-dir",
    "--inspect-port",
    "--max-old-space-size",
    "--heapsnapshot-signal" ]

@[expose] def shellScriptTargetAndRestAux (wrapper : String) :
    Nat → List String → Option (String × List String)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tok :: rest =>
    if tok == "--" then
      match rest with
      | script :: tail => some (script, tail)
      | [] => none
    else if isPosixShellName wrapper then
      if tok == "-" then
        match rest with
        | script :: tail => some (script, tail)
        | [] => none
      else if tok.startsWith "--" then
        if tok == "--rcfile" || tok == "--init-file" then
          match rest with
          | _ :: tail => shellScriptTargetAndRestAux wrapper fuel tail
          | [] => none
        else
          shellScriptTargetAndRestAux wrapper fuel rest
      else if tok.startsWith "-" then
        match classifyPosixShellShortFlags true ((tok.dropPrefix "-").toString.toList) with
        | .inlineCommand => none
        | .consumeArgs n =>
          match dropExactArgs? n rest with
          | some tail => shellScriptTargetAndRestAux wrapper fuel tail
          | none => none
      else if tok.startsWith "+" && tok != "+" && !tok.startsWith "++" then
        match classifyPosixShellShortFlags false ((tok.dropPrefix "+").toString.toList) with
        | .inlineCommand => none
        | .consumeArgs n =>
          match dropExactArgs? n rest with
          | some tail => shellScriptTargetAndRestAux wrapper fuel tail
          | none => none
      else
        some (tok, rest)
    else if wrapper == "node" then
      if tok == "-e" || tok == "--eval" || tok == "-p" || tok == "--print" ||
         tok.startsWith "--eval=" || tok.startsWith "--print=" then
        none
      else if nodeValueFlags.contains tok then
        match rest with
        | _ :: tail => shellScriptTargetAndRestAux wrapper fuel tail
        | [] => none
      else if tok.startsWith "-" then
        shellScriptTargetAndRestAux wrapper fuel rest
      else
        some (tok, rest)
    else if wrapper == "python" || wrapper == "python3" then
      if tok == "-m" then
        match rest with
        | modName :: tail => some (modName, tail)
        | [] => none
      else if tok == "-W" || tok == "-X" then
        match rest with
        | _ :: tail => shellScriptTargetAndRestAux wrapper fuel tail
        | [] => none
      else if tok.startsWith "--" then
        shellScriptTargetAndRestAux wrapper fuel rest
      else if tok.startsWith "-" then
        if ((tok.dropPrefix "-").toString.toList).contains 'c' then none
        else shellScriptTargetAndRestAux wrapper fuel rest
      else
        some (tok, rest)
    else
      if tok == "-e" || tok == "-E" then
        none
      else if tok == "-I" || tok == "-r" || tok == "-C" then
        match rest with
        | _ :: tail => shellScriptTargetAndRestAux wrapper fuel tail
        | [] => none
      else if tok.startsWith "-" then
        shellScriptTargetAndRestAux wrapper fuel rest
      else
        some (tok, rest)

@[expose] def shellScriptTargetAndRest (wrapper : String) (tokens : List String) :
    Option (String × List String) :=
  shellScriptTargetAndRestAux wrapper (tokens.length + 1) tokens

@[expose] def extractWrappedExeNamesAux : Nat → List String → List String → List String
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | fuel + 1, first :: rest, acc =>
    let b0 := asciiLower (basenameOf first)
    if b0.isEmpty then
      acc.reverse
    else
      let acc' := if acc.contains b0 then acc else b0 :: acc
      if b0 == "env" then
        match envTargetAndRest rest with
        | some (wrapped, wrappedRest) =>
          extractWrappedExeNamesAux fuel (wrapped :: wrappedRest) acc'
        | none => acc'.reverse
      else if isShellWrapperName b0 then
        match shellScriptTargetAndRest b0 rest with
        | some (scriptTok, scriptRest) =>
          extractWrappedExeNamesAux fuel (scriptTok :: scriptRest) acc'
        | none => acc'.reverse
      else
        acc'.reverse

@[expose] def extractProcessExeNames (isSinglePath : Bool) (command : String) : List String :=
  let trimmed := VandVCore.trimStr command
  if trimmed.isEmpty then
    []
  else if isSinglePath then
    let base := asciiLower (basenameOf trimmed)
    if base.isEmpty then [] else [base]
  else
    extractWrappedExeNamesAux 8 (splitAsciiSpaceTokens trimmed) []

@[expose] def firstBlockedToken? (blockedLower : List String) (candidates : List String) : Option String :=
  candidates.find? fun c => blockedLower.contains c

@[expose] def findBlockedAncestor?
    (blockedLower : List String)
    (isSinglePath : Bool)
    (ancestors : List Posix.ProcInfo) : Option (Posix.ProcInfo × String) :=
  ancestors.findSome? fun info =>
    let names := extractProcessExeNames isSinglePath info.command
    (firstBlockedToken? blockedLower names).map fun tok => (info, tok)

@[expose] def ancestryChainValidAux (seen : List UInt32) : List Posix.ProcInfo → Bool
  | [] => false
  | [last] => !seen.contains last.pid && (last.ppid == 0 || last.ppid == last.pid)
  | a :: b :: rest =>
    !seen.contains a.pid &&
    a.ppid != 0 &&
    a.ppid == b.pid &&
    a.pid != b.pid &&
    ancestryChainValidAux (a.pid :: seen) (b :: rest)

@[expose] def ancestryChainReachesRoot (chain : List Posix.ProcInfo) : Bool :=
  ancestryChainValidAux [] chain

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
          else
            let strictAncestors := rest.filter fun info => info.pid != ev.selfPid
            let blockedLower :=
              (blockedAncestryCommands ++ cfg.extraBlockedAncestors).map fun s =>
                asciiLower (VandVCore.trimStr s)
            match findBlockedAncestor? blockedLower ev.isSinglePathCommand strictAncestors with
            | some (info, tok) => .error (.agentProcessAncestryDetected info.pid info.command tok)
            | none =>
              if !ancestryChainReachesRoot ev.ancestry then
                .error (.ancestryUnavailable s!"process ancestry chain is discontinuous or did not reach init root (depth {ev.ancestry.length}, limit {cfg.maxAncestryDepth})")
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
