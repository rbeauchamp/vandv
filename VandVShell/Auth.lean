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

@[expose] def dropPrefixChars : List Char → List Char → List Char
  | [], ys => ys
  | _ :: _, [] => []
  | p :: ps, y :: ys => if p == y then dropPrefixChars ps ys else y :: ys

@[expose] def strDropPrefix (s pre : String) : String :=
  if strStartsWith s pre then String.ofList (dropPrefixChars pre.toList s.toList) else s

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

def captureAmbientEnv : IO (Except AuthError (Array String)) := do
  match ← Posix.ambientEnv with
  | .ok entries => return .ok entries
  | .error err => return .error (.envCaptureFailed s!"ambientEnv failed: {reprStr err}")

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

@[expose] def splitAsciiWhitespaceTokens (s : String) : List String :=
  let rec go (cur : List Char) (acc : List String) : List Char → List String
    | [] =>
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc'.reverse
    | c :: rest =>
      if VandVCore.isAsciiWhitespace c then
        let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go [] acc' rest
      else
        go (c :: cur) acc rest
  go [] [] s.toList

@[expose] def hexDigitVal? (c : Char) : Option Nat :=
  if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
  else if 'a' <= c && c <= 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' <= c && c <= 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

@[expose] def percentDecodeAscii (s : String) : String :=
  let rec go : List Char → List Char → String
    | [], acc => String.ofList acc.reverse
    | '%' :: h1 :: h2 :: rest, acc =>
      match hexDigitVal? h1, hexDigitVal? h2 with
      | some v1, some v2 =>
        let byte := v1 * 16 + v2
        if byte > 0 && byte < 128 then
          go rest (Char.ofNat byte :: acc)
        else
          go rest (h2 :: h1 :: '%' :: acc)
      | _, _ => go (h1 :: h2 :: rest) ('%' :: acc)
    | c :: rest, acc => go rest (c :: acc)
  go s.toList []

@[expose] def hasSubstrChars : List Char → List Char → Bool
  | _, [] => false
  | [], _ :: _ => false
  | h :: hs, needle =>
    hasPrefixChars needle (h :: hs) || hasSubstrChars hs needle

@[expose] def hasSubstr (haystack needle : String) : Bool :=
  hasSubstrChars haystack.toList needle.toList

@[expose] def stripAsciiQuotes (s : String) : String :=
  String.ofList (s.toList.filter fun c => c != '\'' && c != '"')

@[expose] def stripAsciiControls (s : String) : String :=
  String.ofList (s.toList.filter fun c => c.toNat >= 32)

@[expose] def fallbackHaystacks (tok : String) : List String :=
  let h0 := asciiLower tok
  let noQuotes := stripAsciiQuotes tok
  let h1 := asciiLower noQuotes
  let noCtrlQuotes := stripAsciiControls noQuotes
  let h2 := asciiLower noCtrlQuotes
  let hs0 := [h0]
  let hs1 := if hs0.contains h1 then hs0 else hs0 ++ [h1]
  let hs2 := if hs1.contains h2 then hs1 else hs1 ++ [h2]
  if noCtrlQuotes.toList.contains '%' then
    let h3 := asciiLower (stripAsciiControls (stripAsciiQuotes (percentDecodeAscii noCtrlQuotes)))
    if hs2.contains h3 then hs2 else hs2 ++ [h3]
  else
    hs2

@[expose] def matchBlockedInFallback (blockedLower : List String) (tokens : List String) : Option String :=
  let nonEmptyBlocked := blockedLower.filter (!·.isEmpty)
  if nonEmptyBlocked.isEmpty then
    none
  else
    tokens.findSome? fun tok =>
      let haystacks := fallbackHaystacks tok
      nonEmptyBlocked.find? fun b => haystacks.any fun h => hasSubstr h b

@[expose] def isVersionSuffix (s : String) : Bool :=
  match s.toList with
  | [] => true
  | c :: rest => VandVCore.isAsciiDigit c && rest.all (fun ch => VandVCore.isAsciiDigit ch || ch == '.')

@[expose] def isVersionedName (base : String) (name : String) : Bool :=
  strStartsWith name base && isVersionSuffix (strDropPrefix name base)

inductive PosixShellKind where
  | bashLike
  | zsh
  | ksh
  | dashLike
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def classifyPosixShellCore? (name : String) : Option PosixShellKind :=
  if name == "sh" || isVersionedName "bash" name then some .bashLike
  else if isVersionedName "zsh" name then some .zsh
  else if isVersionedName "ksh" name then some .ksh
  else if name == "dash" || name == "ash" then some .dashLike
  else none

@[expose] def classifyPosixShell? (name : String) : Option PosixShellKind :=
  match classifyPosixShellCore? name with
  | some k => some k
  | none =>
    if strStartsWith name "-" then
      classifyPosixShellCore? (strDropPrefix name "-")
    else
      none

@[expose] def isPosixShellName (name : String) : Bool :=
  (classifyPosixShell? name).isSome

@[expose] def isPythonWrapperName (name : String) : Bool :=
  isVersionedName "python" name

@[expose] def isNodeWrapperName (name : String) : Bool :=
  isVersionedName "node" name || isVersionedName "nodejs" name

@[expose] def isRubyWrapperName (name : String) : Bool :=
  isVersionedName "ruby" name

@[expose] def isPerlWrapperName (name : String) : Bool :=
  isVersionedName "perl" name

@[expose] def isNonPosixInterpreterName (name : String) : Bool :=
  isPythonWrapperName name ||
  isNodeWrapperName name ||
  isRubyWrapperName name ||
  isPerlWrapperName name

@[expose] def isShellWrapperName (name : String) : Bool :=
  isPosixShellName name || isNonPosixInterpreterName name

inductive WrapperTarget where
  | inlineEval
  | exactTarget (target : String) (rest : List String)
  | unknownFallback (remaining : List String)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive EnvShortFlagEffect where
  | takesNextArg
  | standalone
  | unknown
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def classifyEnvShortFlags : List Char → EnvShortFlagEffect
  | [] => .standalone
  | 'i' :: rest => classifyEnvShortFlags rest
  | 'v' :: rest => classifyEnvShortFlags rest
  | '0' :: rest => classifyEnvShortFlags rest
  | 'u' :: [] => .takesNextArg
  | 'u' :: _ => .standalone
  | 'C' :: [] => .takesNextArg
  | 'C' :: _ => .standalone
  | 'P' :: [] => .takesNextArg
  | 'P' :: _ => .standalone
  | 'a' :: [] => .takesNextArg
  | 'a' :: _ => .standalone
  | _ :: _ => .unknown

@[expose] def skipEnvAssignments : List String → WrapperTarget
  | [] => .inlineEval
  | tok :: rest =>
    if tok.toList.contains '=' then
      skipEnvAssignments rest
    else
      .exactTarget tok rest

@[expose] def envZeroArgLongFlags : List String :=
  ["--ignore-environment", "--null", "--debug", "--verbose"]

@[expose] def envOneArgLongFlags : List String :=
  ["--unset", "--chdir", "--argv0"]

@[expose] def isEnvInlineValueLongFlag (tok : String) : Bool :=
  strStartsWith tok "--unset=" ||
  strStartsWith tok "--chdir=" ||
  strStartsWith tok "--argv0="

@[expose] def envTargetAndRestAux : Nat → List String → WrapperTarget
  | 0, toks => .unknownFallback toks
  | _, [] => .inlineEval
  | fuel + 1, tok :: rest =>
    if tok == "--" then
      skipEnvAssignments rest
    else if tok == "-" then
      envTargetAndRestAux fuel rest
    else if envZeroArgLongFlags.contains tok || isEnvInlineValueLongFlag tok then
      envTargetAndRestAux fuel rest
    else if envOneArgLongFlags.contains tok then
      match rest with
      | _ :: tail => envTargetAndRestAux fuel tail
      | [] => .inlineEval
    else if strStartsWith tok "--" then
      .unknownFallback (tok :: rest)
    else if strStartsWith tok "-" then
      match classifyEnvShortFlags ((strDropPrefix tok "-").toList) with
      | .takesNextArg =>
        match rest with
        | _ :: tail => envTargetAndRestAux fuel tail
        | [] => .inlineEval
      | .standalone => envTargetAndRestAux fuel rest
      | .unknown => .unknownFallback (tok :: rest)
    else if tok.toList.contains '=' then
      skipEnvAssignments rest
    else
      .exactTarget tok rest

@[expose] def envTargetAndRest (tokens : List String) : WrapperTarget :=
  let fuel := tokens.foldl (fun acc t => acc + t.length + 2) 1
  envTargetAndRestAux fuel tokens

inductive ShortFlagEffect where
  | endOfOptions (consumeCount : Nat) (nextInline : Bool)
  | consumeArgs (count : Nat) (nextInline : Bool)
  | unknown
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def bashZeroArgChars : List Char :=
  ['a', 'b', 'e', 'f', 'h', 'i', 'k', 'l', 'm', 'n', 'p', 'r', 's', 't', 'u', 'v', 'x', 'B', 'C', 'D', 'H', 'P']

@[expose] def dashZeroArgChars : List Char :=
  ['a', 'b', 'e', 'f', 'h', 'i', 'l', 'm', 'n', 'p', 's', 'u', 'v', 'x', 'C', 'E', 'I', 'V']

@[expose] def zshZeroArgChars : List Char :=
  ['a', 'd', 'e', 'f', 'g', 'h', 'i', 'k', 'l', 'm', 'n', 'p', 'r', 's', 't', 'u', 'v', 'w', 'x', 'C', 'O']

@[expose] def kshZeroArgChars : List Char :=
  ['a', 'e', 'f', 'h', 'i', 'l', 'm', 'n', 'p', 'r', 's', 't', 'u', 'v', 'x', 'C']

@[expose] def posixShellZeroArgLongFlags (kind : PosixShellKind) : List String :=
  match kind with
  | .bashLike => ["--noprofile", "--norc", "--login", "--posix", "--restricted", "--verbose", "--noediting"]
  | .zsh => ["--login", "--interactive", "--norcs", "--noglobalrcs"]
  | .ksh => ["--login", "--noprofile", "--norc", "--posix", "--restricted"]
  | .dashLike => ["--login", "--posix"]

@[expose] def classifyPosixShellShortFlagsAux
    (kind : PosixShellKind)
    (isMinus : Bool)
    (consumeCount : Nat)
    (endOpts : Bool)
    (inlineCmd : Bool) : List Char → ShortFlagEffect
  | [] =>
    if endOpts then .endOfOptions consumeCount inlineCmd else .consumeArgs consumeCount inlineCmd
  | c :: rest =>
    if c == 'c' then
      classifyPosixShellShortFlagsAux kind isMinus consumeCount endOpts isMinus rest
    else
      match kind with
      | .bashLike =>
        if c == 'o' || c == 'O' then
          classifyPosixShellShortFlagsAux kind isMinus (consumeCount + 1) endOpts inlineCmd rest
        else if bashZeroArgChars.contains c then
          classifyPosixShellShortFlagsAux kind isMinus consumeCount endOpts inlineCmd rest
        else
          .unknown
      | .dashLike =>
        if c == 'o' then
          classifyPosixShellShortFlagsAux kind isMinus (consumeCount + 1) endOpts inlineCmd rest
        else if dashZeroArgChars.contains c then
          classifyPosixShellShortFlagsAux kind isMinus consumeCount endOpts inlineCmd rest
        else
          .unknown
      | .zsh =>
        if c == 'o' then
          let finalCount := if rest.isEmpty then consumeCount + 1 else consumeCount
          if endOpts then .endOfOptions finalCount inlineCmd else .consumeArgs finalCount inlineCmd
        else if isMinus && c == 'b' then
          classifyPosixShellShortFlagsAux kind isMinus consumeCount true inlineCmd rest
        else if zshZeroArgChars.contains c then
          classifyPosixShellShortFlagsAux kind isMinus consumeCount endOpts inlineCmd rest
        else
          .unknown
      | .ksh =>
        if c == 'o' || (isMinus && c == 'R') then
          let finalCount := if rest.isEmpty then consumeCount + 1 else consumeCount
          if endOpts then .endOfOptions finalCount inlineCmd else .consumeArgs finalCount inlineCmd
        else if kshZeroArgChars.contains c then
          classifyPosixShellShortFlagsAux kind isMinus consumeCount endOpts inlineCmd rest
        else
          .unknown

@[expose] def classifyPosixShellShortFlags
    (kind : PosixShellKind)
    (isMinus : Bool)
    (inlineCmd : Bool)
    (chars : List Char) : ShortFlagEffect :=
  classifyPosixShellShortFlagsAux kind isMinus 0 false inlineCmd chars

@[expose] def startsWithOptionPrefix (tok : String) : Bool :=
  strStartsWith tok "-" || strStartsWith tok "+"

@[expose] def dropOptionNameArgs? : Nat → List String → Option (List String)
  | 0, xs => some xs
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    if x.isEmpty || startsWithOptionPrefix x then
      none
    else
      dropOptionNameArgs? n xs

@[expose] def endOptionsOrFallback (tok : String) (rest : List String) : WrapperTarget :=
  match rest with
  | [] => .inlineEval
  | script :: tail =>
    if startsWithOptionPrefix script then
      .unknownFallback (tok :: rest)
    else
      .exactTarget script tail

@[expose] def posixShellTargetAndRestAux (shellKind : PosixShellKind) (inlineCmd : Bool) :
    Nat → List String → WrapperTarget
  | 0, toks => .unknownFallback toks
  | _, [] => .inlineEval
  | fuel + 1, tok :: rest =>
    if tok == "--" then
      if inlineCmd then
        .inlineEval
      else
        match rest with
        | script :: tail => .exactTarget script tail
        | [] => .inlineEval
    else if tok == "+" then
      match shellKind with
      | .bashLike | .dashLike => posixShellTargetAndRestAux shellKind inlineCmd fuel rest
      | .zsh | .ksh => if inlineCmd then .inlineEval else endOptionsOrFallback tok rest
    else if tok == "++" then
      if shellKind == .ksh then
        if inlineCmd then .inlineEval else endOptionsOrFallback tok rest
      else
        .unknownFallback (tok :: rest)
    else if tok == "-" then
      if shellKind == .ksh then
        posixShellTargetAndRestAux shellKind inlineCmd fuel rest
      else if inlineCmd then
        .inlineEval
      else
        endOptionsOrFallback tok rest
    else if strStartsWith tok "--" then
      if (posixShellZeroArgLongFlags shellKind).contains tok then
        posixShellTargetAndRestAux shellKind inlineCmd fuel rest
      else
        .unknownFallback (tok :: rest)
    else if strStartsWith tok "-" then
      match classifyPosixShellShortFlags shellKind true inlineCmd ((strDropPrefix tok "-").toList) with
      | .endOfOptions n nextInline =>
        match dropOptionNameArgs? n rest with
        | some tail => if nextInline then .inlineEval else endOptionsOrFallback tok tail
        | none => .unknownFallback (tok :: rest)
      | .consumeArgs n nextInline =>
        match dropOptionNameArgs? n rest with
        | some tail => posixShellTargetAndRestAux shellKind nextInline fuel tail
        | none => .unknownFallback (tok :: rest)
      | .unknown => .unknownFallback (tok :: rest)
    else if strStartsWith tok "+" then
      match classifyPosixShellShortFlags shellKind false inlineCmd ((strDropPrefix tok "+").toList) with
      | .endOfOptions n nextInline =>
        match dropOptionNameArgs? n rest with
        | some tail => if nextInline then .inlineEval else endOptionsOrFallback tok tail
        | none => .unknownFallback (tok :: rest)
      | .consumeArgs n nextInline =>
        match dropOptionNameArgs? n rest with
        | some tail => posixShellTargetAndRestAux shellKind nextInline fuel tail
        | none => .unknownFallback (tok :: rest)
      | .unknown => .unknownFallback (tok :: rest)
    else if inlineCmd then
      .inlineEval
    else
      .exactTarget tok rest

@[expose] def shellScriptTargetAndRest (wrapper : String) (tokens : List String) : WrapperTarget :=
  match classifyPosixShell? wrapper with
  | some shellKind => posixShellTargetAndRestAux shellKind false (tokens.length + 1) tokens
  | none => .unknownFallback tokens

structure ProcessAncestryExtract where
  exactNames : List String
  fallbackTokens : List String
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def extractWrappedAncestryAux : Nat → List String → List String → ProcessAncestryExtract
  | 0, toks, acc => { exactNames := acc.reverse, fallbackTokens := toks }
  | _ + 1, [], acc => { exactNames := acc.reverse, fallbackTokens := [] }
  | fuel + 1, first :: rest, acc =>
    let b0 := asciiLower (basenameOf first)
    if b0.isEmpty then
      { exactNames := acc.reverse, fallbackTokens := [] }
    else
      let acc' := if acc.contains b0 then acc else b0 :: acc
      if b0 == "env" then
        match envTargetAndRest rest with
        | .inlineEval => { exactNames := acc'.reverse, fallbackTokens := [] }
        | .exactTarget wrapped wrappedRest =>
          extractWrappedAncestryAux fuel (wrapped :: wrappedRest) acc'
        | .unknownFallback remaining =>
          { exactNames := acc'.reverse, fallbackTokens := remaining }
      else if isPosixShellName b0 then
        match shellScriptTargetAndRest b0 rest with
        | .inlineEval => { exactNames := acc'.reverse, fallbackTokens := [] }
        | .exactTarget scriptTok scriptRest =>
          extractWrappedAncestryAux fuel (scriptTok :: scriptRest) acc'
        | .unknownFallback remaining =>
          { exactNames := acc'.reverse, fallbackTokens := remaining }
      else if isNonPosixInterpreterName b0 then
        { exactNames := acc'.reverse, fallbackTokens := rest }
      else
        { exactNames := acc'.reverse, fallbackTokens := [] }

@[expose] def extractProcessAncestry (isSinglePath : Bool) (command : String) : ProcessAncestryExtract :=
  let trimmed := VandVCore.trimStr command
  if trimmed.isEmpty then
    { exactNames := [], fallbackTokens := [] }
  else if isSinglePath then
    let base := asciiLower (basenameOf trimmed)
    { exactNames := if base.isEmpty then [] else [base], fallbackTokens := [] }
  else
    extractWrappedAncestryAux 8 (splitAsciiWhitespaceTokens trimmed) []

@[expose] def extractProcInfoAncestry (isSinglePathFallback : Bool) (info : Posix.ProcInfo) : ProcessAncestryExtract :=
  let argvList := info.argv.toList
  if !argvList.isEmpty then
    let fromArgv := extractWrappedAncestryAux 8 argvList []
    let cmdTrimmed := VandVCore.trimStr info.command
    if cmdTrimmed.isEmpty || cmdTrimmed == argvList.headD "" then
      fromArgv
    else
      let fromCmd := extractWrappedAncestryAux 8 (cmdTrimmed :: argvList.drop 1) []
      { exactNames := (fromArgv.exactNames ++ fromCmd.exactNames).eraseDups
        fallbackTokens := (fromArgv.fallbackTokens ++ fromCmd.fallbackTokens).eraseDups }
  else
    extractProcessAncestry isSinglePathFallback info.command

@[expose] def firstBlockedToken? (blockedLower : List String) (candidates : List String) : Option String :=
  let nonEmptyBlocked := blockedLower.filter (!·.isEmpty)
  candidates.find? fun c => !c.isEmpty && nonEmptyBlocked.contains c

@[expose] def findBlockedAncestor?
    (blockedLower : List String)
    (isSinglePath : Bool)
    (ancestors : List Posix.ProcInfo) : Option (Posix.ProcInfo × String) :=
  ancestors.findSome? fun info =>
    let ext := extractProcInfoAncestry isSinglePath info
    match firstBlockedToken? blockedLower ext.exactNames with
    | some tok => some (info, tok)
    | none => (matchBlockedInFallback blockedLower ext.fallbackTokens).map fun tok => (info, tok)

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
      isSinglePathCommand := true }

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
