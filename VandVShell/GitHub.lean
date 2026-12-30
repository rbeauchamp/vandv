module

public import VandVShell.Host

public section

namespace VandVShell.GitHub

open VandVShell.Host

structure GitHubConfig where
  ghExecutable : Option String := none
  host : String := "github.com"
  repoSlug : String
  forkOwner : Option String := none
  draft : Bool := false
  workDir : String := ""
  tempDir : Option String := none
  commandTimeoutMs : UInt64 := 30000
  killGraceMs : UInt64 := 1000
  maxTransientRetries : Nat := 2
  retryDelayMs : Nat := 250
  extraEnv : List (String × String) := []
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def githubMaxPRBodyCodePoints : Nat := 65536
@[expose] def maxGraphQLCheckPages : Nat := 20
@[expose] def maxGhOutputBytes : UInt64 := 16777216

def knownReviewBotAppSlugs : List String :=
  ["greptile-apps"]

def isKnownReviewBotApp (appSlug : String) : Bool :=
  let norm := VandVCore.asciiLower (VandVCore.trimStr appSlug)
  if norm.isEmpty then false
  else knownReviewBotAppSlugs.contains norm

def commitChecksQuery : String :=
  "query($owner:String!,$name:String!,$oid:String!,$cursor:String){repository(owner:$owner,name:$name){object(expression:$oid){... on Commit{statusCheckRollup{contexts(first:100,after:$cursor){nodes{__typename ... on CheckRun{name status conclusion checkSuite{app{slug}}} ... on StatusContext{context state}} pageInfo{hasNextPage endCursor}}}}}}}"

def ghAllowedEnvKeys : List String :=
  [ "PATH",
    "HOME",
    "USER",
    "LOGNAME",
    "TMPDIR",
    "TEMP",
    "TMP",
    "LANG",
    "LC_ALL",
    "LC_CTYPE",
    "XDG_CONFIG_HOME",
    "XDG_CACHE_HOME",
    "XDG_STATE_HOME",
    "GH_TOKEN",
    "GITHUB_TOKEN",
    "GH_ENTERPRISE_TOKEN",
    "GITHUB_ENTERPRISE_TOKEN",
    "GH_HOST",
    "GH_CONFIG_DIR",
    "GH_REPO",
    "HTTP_PROXY",
    "HTTPS_PROXY",
    "NO_PROXY",
    "http_proxy",
    "https_proxy",
    "no_proxy",
    "SSL_CERT_FILE",
    "SSL_CERT_DIR",
    "REQUESTS_CA_BUNDLE",
    "CURL_CA_BUNDLE" ]

def isForbiddenGhEnvKey (key : String) : Bool :=
  let upper := key.toUpper
  upper.startsWith "LD_" ||
  upper.startsWith "DYLD_" ||
  upper == "GH_DEBUG" ||
  upper == "DEBUG" ||
  upper == "GIT_EXEC_PATH" ||
  upper == "GIT_SSH_COMMAND" ||
  upper == "GIT_ASKPASS" ||
  upper == "GIT_EXTERNAL_DIFF" ||
  upper == "GIT_CONFIG_PARAMETERS" ||
  upper == "GIT_CONFIG_COUNT" ||
  upper == "GIT_DIR" ||
  upper == "GIT_WORK_TREE"

def isValidEnvKey (key : String) : Bool :=
  !key.isEmpty &&
  !key.toList.contains '=' &&
  !key.toList.contains (Char.ofNat 0) &&
  !VandVCore.hasForbiddenControl key false

def filterGhEnvPairs (ambient : List (String × String)) (extra : List (String × String)) : Array String :=
  let allowed := ambient.filter fun (k, _) =>
    ghAllowedEnvKeys.contains k && !isForbiddenGhEnvKey k && isValidEnvKey k
  let safeExtra := extra.filter fun (k, v) =>
    !isForbiddenGhEnvKey k && isValidEnvKey k && !v.toList.contains (Char.ofNat 0)
  let forced : List (String × String) :=
    [ ("GH_PROMPT_DISABLED", "1"),
      ("GH_NO_UPDATE_NOTIFIER", "1"),
      ("NO_COLOR", "1") ]
  let merged := (allowed ++ safeExtra ++ forced).foldl
    (fun (acc : List (String × String)) (pair : String × String) =>
      let filtered := acc.filter (fun p => p.1 != pair.1)
      filtered ++ [pair])
    []
  (merged.map (fun (k, v) => k ++ "=" ++ v)).toArray

def buildGhEnv (extra : List (String × String)) : IO (Array String) := do
  let mut ambient : List (String × String) := []
  for key in ghAllowedEnvKeys do
    match ← IO.getEnv key with
    | some val => ambient := ambient ++ [(key, val)]
    | none => pure ()
  return filterGhEnvPairs ambient extra

def machineHomePathPrefixes : List String :=
  (["Users", "home", "root"].map fun seg => "/" ++ seg ++ "/") ++
  ["/" ++ "users" ++ "/", "C:\\" ++ "Users" ++ "\\", "c:\\" ++ "users" ++ "\\"]

def localDefectLedgerPatterns : List String :=
  [ "domain_change_defects",
    "domain_gate_escapes",
    "domain_churn_watermarks",
    "domain_two_part_closures",
    "domain_standing_closures",
    "domain_changesets",
    "domain_change_defect_attributions",
    "domain_gate_escape_changes",
    "domain_run_swept_changes",
    "defect_ledger",
    "defect ledger",
    "escape_ledger",
    "escape ledger",
    "gate_escapes",
    "gate escape history",
    "local defect history",
    "local escape history",
    "totalconfirmeddefectsobserved",
    "total_confirmed_defects",
    "churn_watermark",
    "/.vandv/",
    "/.no-mistakes/",
    "vandv.sqlite",
    "vandv.db" ]

def aiTrailerKeywords : List String :=
  [ "anthropic", "claude", "openai", "chatgpt", "codex", "copilot",
    "gemini", "antigravity", "deepmind", "cursor", "windsurf", "cody",
    "aider", "devin", "tabnine", "codeium", "supermaven", "kiro",
    "cline", "junie", "sweep", "mentat", "ai", "llm", "bot", "agent" ]

def hasPrivateKeyHeaderSegment (markerWord line : String) : Bool :=
  let privKey := "PRIVATE" ++ " " ++ "KEY"
  let isHeaderLabelChar (c : Char) : Bool :=
    ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == ' ' || c == '-'
  match line.splitOn (markerWord ++ " ") with
  | [] | [_] => false
  | _ :: afters =>
    afters.any fun seg =>
      match seg.splitOn privKey with
      | [] | [_] => false
      | between :: _ =>
        between.length <= 40 && between.toList.all isHeaderLabelChar

def hasPrivateKeyStartMarker (line : String) : Bool :=
  hasPrivateKeyHeaderSegment "BEGIN" line

def hasPrivateKeyEndMarker (line : String) : Bool :=
  hasPrivateKeyHeaderSegment "END" line

def privateKeyHeaderMarkers : List String :=
  [ "BEGIN " ++ "PRIVATE" ++ " " ++ "KEY",
    "BEGIN " ++ "RSA " ++ "PRIVATE" ++ " " ++ "KEY",
    "BEGIN " ++ "OPENSSH " ++ "PRIVATE" ++ " " ++ "KEY",
    "BEGIN " ++ "EC " ++ "PRIVATE" ++ " " ++ "KEY" ]

def credentialTokenPrefixes : List String :=
  [ "gh" ++ "p_",
    "gh" ++ "o_",
    "gh" ++ "u_",
    "gh" ++ "s_",
    "gh" ++ "r_",
    "github_" ++ "pat_",
    "xo" ++ "xb-",
    "xo" ++ "xp-",
    "xo" ++ "xa-",
    "xo" ++ "xo-",
    "xo" ++ "xs-" ]

def isAlnumAscii (c : Char) : Bool :=
  VandVCore.isAsciiLetter c || VandVCore.isAsciiDigit c

def isTokenIdChar (c : Char) : Bool :=
  isAlnumAscii c || c == '-' || c == '_'

def splitByPred (p : Char → Bool) (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc'.reverse
    | c :: rest =>
      if p c then
        go rest (c :: cur) acc
      else
        let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] acc'
  go s.toList [] []

def isCrockfordBase32Upper (c : Char) : Bool :=
  ('0' <= c && c <= '9') ||
  ('A' <= c && c <= 'H') ||
  ('J' <= c && c <= 'K') ||
  ('M' <= c && c <= 'N') ||
  ('P' <= c && c <= 'T') ||
  ('V' <= c && c <= 'Z')

def isUlidToken (tok : String) : Bool :=
  let cs := tok.toList
  match cs with
  | c0 :: rest =>
    cs.length == 26 &&
    '0' <= c0 && c0 <= '7' &&
    rest.all isCrockfordBase32Upper
  | [] => false

def isInternalRunIdToken (tok : String) : Bool :=
  let lower := VandVCore.asciiLower tok
  let tail? :=
    match stripPrefixOpt lower "run-" with
    | some t => some t
    | none => stripPrefixOpt lower "run_"
  match tail? with
  | none => false
  | some t =>
    t.length >= 6 &&
    t.toList.all isTokenIdChar &&
    t.toList.any VandVCore.isAsciiDigit

def isAwsKeyWithPrefix (pfx tok : String) : Bool :=
  match stripPrefixOpt tok pfx with
  | none => false
  | some rest =>
    rest.length == 16 &&
    rest.toList.all (fun c => ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z'))

def isAkiaToken (tok : String) : Bool :=
  isAwsKeyWithPrefix ("AK" ++ "IA") tok

def isAsiaToken (tok : String) : Bool :=
  isAwsKeyWithPrefix ("AS" ++ "IA") tok

def isAwsAccessKeyToken (tok : String) : Bool :=
  isAkiaToken tok || isAsiaToken tok

def hasConsecutivePair (a b : String) : List String → Bool
  | x :: y :: rest => (x == a && y == b) || hasConsecutivePair a b (y :: rest)
  | _ => false

def isGptToken (tok : String) : Bool :=
  match stripPrefixOpt tok "gpt" with
  | none => false
  | some rest => rest.toList.all VandVCore.isAsciiDigit

def isAiCoAuthorTrailerLine (rawLine : String) : Bool :=
  let prefixStr := "co-authored" ++ "-" ++ "by:"
  let lower := VandVCore.asciiLower (VandVCore.trimStr rawLine)
  match stripPrefixOpt lower prefixStr with
  | none => false
  | some after =>
    let words := splitByPred isAlnumAscii after
    words.any (fun w => aiTrailerKeywords.contains w || isGptToken w) ||
    hasConsecutivePair "amazon" "q" words ||
    hasConsecutivePair "q" "developer" words ||
    hasConsecutivePair "roo" "code" words

def collectLeakViolationsForText (label text : String) (forbiddenRunId : Option String) : List String :=
  let lower := VandVCore.asciiLower text
  let ctrlErrs :=
    if VandVCore.hasForbiddenControl text true then
      [s!"{label} contains forbidden ASCII control characters"]
    else []
  let homeErrs :=
    if machineHomePathPrefixes.any (fun pat => containsSubstr text pat) then
      [s!"{label} contains a machine-local home directory path"]
    else []
  let ledgerErrs :=
    match localDefectLedgerPatterns.find? (fun pat => containsSubstr lower pat) with
    | some pat => [s!"{label} leaks local defect/escape custody ledger content ({pat})"]
    | none => []
  let explicitRunIdErrs :=
    match forbiddenRunId with
    | some rid =>
      let trimmedRid := VandVCore.trimStr rid
      if !trimmedRid.isEmpty && containsSubstr text trimmedRid then
        [s!"{label} leaks unredacted internal run ID"]
      else []
    | none => []
  let runLabelErrs :=
    if containsSubstr lower "\"run_id\"" || containsSubstr lower "run_id:" || containsSubstr lower "run_id=" then
      [s!"{label} contains unredacted run_id metadata"]
    else []
  let idTokens := splitByPred isTokenIdChar text
  let alnumTokens := splitByPred isAlnumAscii text
  let ulidErrs :=
    if alnumTokens.any (fun tok => isUlidToken tok.toUpper) then
      [s!"{label} contains an unredacted ULID internal identifier"]
    else []
  let runTokErrs :=
    if idTokens.any isInternalRunIdToken then
      [s!"{label} contains an unredacted internal run-* identifier"]
    else []
  let trailerErrs :=
    if (splitLines text).any isAiCoAuthorTrailerLine then
      [s!"{label} contains a forbidden AI co-author trailer"]
    else []
  let privKeyErrs :=
    if privateKeyHeaderMarkers.any (fun pat => containsSubstr text pat) ||
       (splitLines text).any hasPrivateKeyStartMarker then
      [s!"{label} contains a private key header"]
    else []
  let tokenErrs :=
    if credentialTokenPrefixes.any (fun pat => containsSubstr text pat) || alnumTokens.any isAwsAccessKeyToken then
      [s!"{label} contains a credential token pattern"]
    else []
  ctrlErrs ++ homeErrs ++ ledgerErrs ++ explicitRunIdErrs ++ runLabelErrs ++
    ulidErrs ++ runTokErrs ++ trailerErrs ++ privKeyErrs ++ tokenErrs

def describePRTitleDecodeError : VandVCore.DecodeError → String
  | .emptyValue _ => "PR title must not be empty"
  | .controlCharacters _ => "PR title contains forbidden ASCII control characters"
  | .tooLong _ actual limit => s!"PR title exceeds maximum length of {limit} characters ({actual})"
  | .schemaViolation _ detail => detail
  | other => s!"invalid PR title: {reprStr other}"

def checkPRTitleOutboundHygiene
    (title : String)
    (forbiddenRunId : Option String := none) : Except HostError String :=
  match VandVCore.decodeExplicitPRTitle "PR title" title with
  | .error err => .error (.hygieneViolation [describePRTitleDecodeError err])
  | .ok cleanTitle =>
    let errs := collectLeakViolationsForText "PR title" cleanTitle forbiddenRunId
    if errs.isEmpty then .ok cleanTitle
    else .error (.hygieneViolation errs)

def checkOutboundLeakHygiene
    (title body : String)
    (forbiddenRunId : Option String := none) : Except HostError Unit :=
  let errs :=
    collectLeakViolationsForText "PR title" title forbiddenRunId ++
    collectLeakViolationsForText "PR body" body forbiddenRunId
  if errs.isEmpty then .ok ()
  else .error (.hygieneViolation errs)

def isTopLevelH1Line (rawLine : String) : Bool :=
  let chars := rawLine.toList
  let leadSpaces := countLeadingChar ' ' chars
  if leadSpaces > 3 then false
  else
    match chars.drop leadSpaces with
    | '#' :: [] => true
    | '#' :: ' ' :: _ => true
    | '#' :: '\t' :: _ => true
    | _ => false

def extractTemplateH1Headings (md : String) : List String :=
  let step (acc : FenceState × List String) (line : String) : FenceState × List String :=
    let wasOpen := acc.1.isOpen
    let nextFence := updateFenceState acc.1 line
    if wasOpen || nextFence.isOpen then
      (nextFence, acc.2)
    else if isTopLevelH1Line line then
      (nextFence, VandVCore.trimStr line :: acc.2)
    else
      (nextFence, acc.2)
  ((splitLines md).foldl step ({}, [])).2.reverse

def headingsPresentInOrder : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | req :: reqRest, cand :: candRest =>
    if req == cand then headingsPresentInOrder reqRest candRest
    else headingsPresentInOrder (req :: reqRest) candRest

def stripTemplateHtmlComments (tpl : String) : String :=
  let step (acc : FenceState × Bool × List String) (line : String) : FenceState × Bool × List String :=
    let (fence, inComment, outRev) := acc
    let wasOpen := fence.isOpen
    let nextFence := updateFenceState fence line
    if wasOpen || nextFence.isOpen then
      (nextFence, inComment, line :: outRev)
    else
      let (nextComment, cleaned) := stripHtmlCommentsFromLine inComment line
      let trimmed := VandVCore.trimStr cleaned
      if trimmed.isEmpty && (inComment || nextComment || containsSubstr line "<!--" || containsSubstr line "-->") then
        (nextFence, nextComment, outRev)
      else
        (nextFence, nextComment, cleaned :: outRev)
  let (_, _, revLines) := (splitLines tpl).foldl step ({}, false, [])
  let rec collapseBlank (xs : List String) (prevBlank : Bool) (accRev : List String) : List String :=
    match xs with
    | [] => accRev.reverse
    | l :: rest =>
      let isBlank := (VandVCore.trimStr l).isEmpty
      if isBlank && prevBlank then collapseBlank rest true accRev
      else collapseBlank rest isBlank (l :: accRev)
  let collapsed := collapseBlank revLines.reverse true []
  trimRightNewlines (String.intercalate "\n" collapsed)

def fillEmptyTemplateSections (cleanedTemplate : String) : String :=
  let lines := splitLines cleanedTemplate
  let rec go : Nat → List String → List String → List String
    | 0, _, accRev => accRev.reverse
    | _ + 1, [], accRev => accRev.reverse
    | _ + 1, [l], accRev =>
      if isTopLevelH1Line l then
        ("None." :: "" :: l :: accRev).reverse
      else
        (l :: accRev).reverse
    | fuel + 1, l :: rest, accRev =>
      if isTopLevelH1Line l then
        let nextNonBlank := rest.dropWhile (fun x => (VandVCore.trimStr x).isEmpty)
        match nextNonBlank with
        | [] => ("None." :: "" :: l :: accRev).reverse
        | nxt :: _ =>
          if isTopLevelH1Line nxt then
            go fuel nextNonBlank ("" :: "None." :: "" :: l :: accRev)
          else
            go fuel rest (l :: accRev)
      else
        go fuel rest (l :: accRev)
  trimRightNewlines (String.intercalate "\n" (go (lines.length + 1) lines []))

def validateTrustedTemplate (tpl : String) : Except HostError Unit :=
  if (VandVCore.trimStr tpl).isEmpty then
    .error (.hygieneViolation ["trusted pr.template must not be empty"])
  else if tpl.toList.contains (Char.ofNat 0) then
    .error (.hygieneViolation ["trusted pr.template must not contain NUL bytes"])
  else if hasReservedAppendixToken tpl || hasReservedAttestationToken tpl then
    .error (.hygieneViolation ["trusted pr.template must not contain reserved vandv appendix/attestation markers"])
  else
    .ok ()

def collapseInlineSpaces (s : String) : String :=
  String.intercalate " " (VandVCore.splitWhitespaceFields s)

def joinMarkdownBlocks (blocks : List String) : String :=
  let nonEmpty := (blocks.map (fun b => trimRightNewlines (trimLeftNewlines (normalizeNewlines b)))).filter (fun b => !b.isEmpty)
  String.intercalate "\n\n" nonEmpty

structure PRRenderInput where
  policy : VandVCore.TrustedPolicySnapshot
  runId : VandVCore.RunId
  headSha : VandVCore.CommitSha
  repoSlug : String
  summary : String
  intentText : Option String := none
  callerPublishIntent : Bool := false
  trustedTemplate : Option String := none
  authorNarrative : Option String := none
  closingRefs : List String := []
  verificationSummary : String := ""
  riskSummary : String := ""
  deriving DecidableEq

def extractTemplateH1Sections (md : String) : List (String × String) :=
  let flush (cur? : Option String) (bodyRev : List String) (acc : List (String × String)) :
      List (String × String) :=
    match cur? with
    | none => acc
    | some h => (h, trimRightNewlines (trimLeftNewlines (String.intercalate "\n" bodyRev.reverse))) :: acc
  let step (acc : FenceState × Option String × List String × List (String × String)) (line : String) :
      FenceState × Option String × List String × List (String × String) :=
    let (fence, cur?, bodyRev, doneRev) := acc
    let wasOpen := fence.isOpen
    let nextFence := updateFenceState fence line
    if wasOpen || nextFence.isOpen then
      (nextFence, cur?, (match cur? with | some _ => line :: bodyRev | none => bodyRev), doneRev)
    else if isTopLevelH1Line line then
      (nextFence, some (VandVCore.trimStr line), [], flush cur? bodyRev doneRev)
    else
      (nextFence, cur?, (match cur? with | some _ => line :: bodyRev | none => bodyRev), doneRev)
  let (_, lastCur?, lastBodyRev, doneRev) := (splitLines md).foldl step ({}, none, [], [])
  (flush lastCur? lastBodyRev doneRev).reverse

def stripTrailingPeriods (s : String) : String :=
  let rev := s.toList.reverse.dropWhile (· == '.')
  String.ofList rev.reverse

def isHorizWs (c : Char) : Bool :=
  c == ' ' || c == '\t'

def stripBlockquoteAndIndent : List Char → List Char
  | [] => []
  | c :: rest =>
    if isHorizWs c || c == '>' then stripBlockquoteAndIndent rest
    else c :: rest

def stripListMarkerAfterWs? (cs : List Char) : Option (List Char) :=
  match cs with
  | m :: ws :: rest =>
    if (m == '-' || m == '*' || m == '+') && isHorizWs ws then
      some (rest.dropWhile isHorizWs)
    else
      let digits := cs.takeWhile VandVCore.isAsciiDigit
      if digits.isEmpty then none
      else
        match cs.drop digits.length with
        | punct :: ws2 :: rest2 =>
          if (punct == '.' || punct == ')') && isHorizWs ws2 then
            some (rest2.dropWhile isHorizWs)
          else none
        | _ => none
  | _ => none

def isEmptySectionBody (rawBody : String) : Bool :=
  (VandVCore.trimStr (stripTemplateHtmlComments rawBody)).isEmpty

def isStubPhrase (norm : String) : Bool :=
  let exactStubs : List String :=
    [ "none", "none known", "n/a", "na", "not applicable", "tbd", "todo", "nil", "-" ]
  if norm.isEmpty || exactStubs.contains norm then
    true
  else
    let disclaimerPrefixes : List String :=
      [ "none known", "none", "not applicable", "n/a", "na" ]
    disclaimerPrefixes.any fun pref =>
      match stripPrefixOpt norm pref with
      | none => false
      | some rest =>
        let trimmedRest := VandVCore.trimStr rest
        match trimmedRest.toList with
        | [] => true
        | c :: _ =>
          c == ';' || c == ':' || c == ',' || c == '-' || c == '(' ||
          c == Char.ofNat 0x2014 || c == Char.ofNat 0x2013

def isStubSectionLine (rawLine : String) : Bool :=
  let collapsed := collapseInlineSpaces rawLine
  let unquoted := stripBlockquoteAndIndent collapsed.toList
  let strippedChars :=
    match stripListMarkerAfterWs? unquoted with
    | some rest => rest
    | none => unquoted
  let norm := stripTrailingPeriods (VandVCore.asciiLower (VandVCore.trimStr (String.ofList strippedChars)))
  if isStubPhrase norm then
    true
  else
    match norm.splitOn ":" with
    | keyPart :: restParts =>
      if restParts.isEmpty || containsSubstr keyPart ";" then
        false
      else
        let valNorm := stripTrailingPeriods (VandVCore.trimStr (String.intercalate ":" restParts))
        isStubPhrase valNorm
    | [] => true

def isStubSectionBody (rawBody : String) : Bool :=
  let cleaned := VandVCore.trimStr (stripTemplateHtmlComments rawBody)
  let nonEmptyLines := (splitLines cleaned).filter (fun l => !(VandVCore.trimStr l).isEmpty)
  nonEmptyLines.isEmpty || nonEmptyLines.all isStubSectionLine

def matchRequiredSectionsInOrder :
    List String → List (String × String) → Option (List (String × String))
  | [], _ => some []
  | _ :: _, [] => none
  | req :: reqRest, (h, body) :: secRest =>
    if req == h then
      match matchRequiredSectionsInOrder reqRest secRest with
      | some matchedRest => some ((req, body) :: matchedRest)
      | none => none
    else
      matchRequiredSectionsInOrder (req :: reqRest) secRest

def validatePopulatedTemplateSections
    (requiredHeadings : List String)
    (narrative : String) : Except HostError Unit :=
  if requiredHeadings.isEmpty then
    .ok ()
  else
    let sections := extractTemplateH1Sections narrative
    match matchRequiredSectionsInOrder requiredHeadings sections with
    | none =>
      .error (.hygieneViolation
        ["author narrative is missing or reordered required trusted pr.template headings"])
    | some matched =>
      let emptyErrs := matched.filterMap fun (h, body) =>
        if isEmptySectionBody body then
          some s!"trusted pr.template section '{h}' must not be empty"
        else
          none
      if !emptyErrs.isEmpty then
        .error (.hygieneViolation emptyErrs)
      else if matched.all (fun (_, body) => isStubSectionBody body) then
        .error (.hygieneViolation
          ["trusted pr.template narrative contains only placeholder/None stubs; populate sections from validated gate artifacts"])
      else
        .ok ()

def isRawHtmlOpenerLine (trimmed : String) : Bool :=
  match trimmed.toList with
  | '<' :: '/' :: c :: _ => VandVCore.isAsciiLetter c
  | '<' :: '!' :: _ => true
  | '<' :: '?' :: _ => true
  | '<' :: c :: rest =>
    if !VandVCore.isAsciiLetter c then false
    else
      let afterName := rest.dropWhile (fun ch => VandVCore.isAsciiLetter ch || VandVCore.isAsciiDigit ch || ch == '-')
      match afterName with
      | [] => true
      | '>' :: _ => true
      | '/' :: _ => true
      | ' ' :: _ => true
      | '\t' :: _ => true
      | _ => false
  | _ => false

def isCheckedTaskBoxLine (trimmed : String) : Bool :=
  match stripListMarkerAfterWs? (stripBlockquoteAndIndent trimmed.toList) with
  | some ('[' :: x :: ']' :: rest) =>
    (x == 'x' || x == 'X') &&
    (match rest with | [] => true | c :: _ => isHorizWs c)
  | _ => false

def isMarkdownAtxHeadingLine (rawLine : String) : Bool :=
  let chars := rawLine.toList
  let leadSpaces := countLeadingChar ' ' chars
  if leadSpaces > 3 then false
  else
    let rest := chars.drop leadSpaces
    let hashes := countLeadingChar '#' rest
    if hashes < 1 || hashes > 6 then false
    else
      match rest.drop hashes with
      | [] => true
      | ' ' :: _ => true
      | '\t' :: _ => true
      | _ => false

def isMarkdownThematicBreakLine (trimmed : String) : Bool :=
  match trimmed.toList with
  | c :: _ =>
    if c != '-' && c != '*' && c != '_' then false
    else
      let nonSpace := trimmed.toList.filter (fun ch => ch != ' ' && ch != '\t')
      nonSpace.length >= 3 && nonSpace.all (· == c)
  | [] => false

def isMarkdownListStartLine (trimmed : String) : Bool :=
  (stripListMarkerAfterWs? trimmed.toList).isSome

def validateNarrativeMarkdownHygiene (label text : String) : Except HostError Unit :=
  let step
      (acc : FenceState × Bool × List String)
      (line : String) : FenceState × Bool × List String :=
    let (fence, prevProseOrList, errsRev) := acc
    let wasOpen := fence.isOpen
    let nextFence := updateFenceState fence line
    if wasOpen || nextFence.isOpen then
      (nextFence, false, errsRev)
    else
      let trimmed := VandVCore.trimStr line
      if trimmed.isEmpty then
        (nextFence, false, errsRev)
      else
        let commentErr :=
          if containsSubstr line "<!--" || containsSubstr line "-->" then
            [s!"{label} must not contain raw HTML comments outside fenced code blocks"]
          else []
        let htmlErr :=
          if commentErr.isEmpty && isRawHtmlOpenerLine trimmed then
            [s!"{label} must not contain raw HTML tags outside fenced code blocks"]
          else []
        let taskErr :=
          if isCheckedTaskBoxLine trimmed then
            [s!"{label} must not contain checked self-review task boxes"]
          else []
        let isBlockBreak :=
          isMarkdownAtxHeadingLine line ||
          isMarkdownThematicBreakLine trimmed ||
          trimmed.startsWith ">" ||
          trimmed.startsWith "|"
        let isListStart := isMarkdownListStartLine trimmed
        let (nextPrev, wrapErr) :=
          if isBlockBreak then
            (false, [])
          else if isListStart then
            (true, [])
          else if prevProseOrList then
            (true, [s!"{label} contains hard-wrapped prose or list item lines; write each paragraph and list item on a single line"])
          else
            (true, [])
        let added := commentErr ++ htmlErr ++ taskErr ++ wrapErr
        (nextFence, nextPrev, added.reverse ++ errsRev)
  let (endFence, _, errsRev) := (splitLines text).foldl step ({}, false, [])
  let fenceErr :=
    if endFence.isOpen then
      [s!"{label} contains an unclosed Markdown code fence"]
    else []
  let allErrs := (errsRev.reverse ++ fenceErr).eraseDups
  if allErrs.isEmpty then .ok ()
  else .error (.hygieneViolation allErrs)

def renderNarrativeSection (input : PRRenderInput) : Except HostError String :=
  let summaryClean := VandVCore.trimStr (normalizeNewlines input.summary)
  let baseRes : Except HostError String :=
    match input.trustedTemplate with
    | none =>
      match input.policy.prTemplatePath with
      | some tplPath =>
        .error (.hygieneViolation
          [s!"trusted pr.template '{tplPath}' is configured by policy but template content was not supplied"])
      | none =>
        match input.authorNarrative with
        | some auth =>
          let authClean := VandVCore.trimStr (normalizeNewlines auth)
          if authClean.isEmpty then
            if summaryClean.isEmpty then
              .error (.hygieneViolation ["PR narrative summary must not be empty"])
            else
              .ok summaryClean
          else .ok authClean
        | none =>
          if summaryClean.isEmpty then
            .error (.hygieneViolation ["PR narrative summary must not be empty"])
          else
            .ok summaryClean
    | some tpl =>
      match validateTrustedTemplate tpl with
      | .error err => .error err
      | .ok () =>
        let requiredHeadings := extractTemplateH1Headings tpl
        let strippedTpl := stripTemplateHtmlComments tpl
        if requiredHeadings.isEmpty then
          match input.authorNarrative with
          | some auth =>
            let authClean := VandVCore.trimStr (normalizeNewlines auth)
            if !authClean.isEmpty then .ok authClean
            else
              let fallback := joinMarkdownBlocks [summaryClean, strippedTpl]
              if fallback.isEmpty then .error (.hygieneViolation ["PR narrative summary must not be empty"])
              else .ok fallback
          | none =>
            let fallback := joinMarkdownBlocks [summaryClean, strippedTpl]
            if fallback.isEmpty then .error (.hygieneViolation ["PR narrative summary must not be empty"])
            else .ok fallback
        else
          let skeleton := fillEmptyTemplateSections strippedTpl
          match input.authorNarrative with
          | none =>
            let fallback := joinMarkdownBlocks [summaryClean, skeleton]
            if fallback.isEmpty then
              .error (.hygieneViolation ["PR narrative summary must not be empty"])
            else
              match validatePopulatedTemplateSections requiredHeadings fallback with
              | .error err => .error err
              | .ok () => .ok fallback
          | some auth =>
            let authClean := VandVCore.trimStr (normalizeNewlines auth)
            if authClean.isEmpty then
              let fallback := joinMarkdownBlocks [summaryClean, skeleton]
              if fallback.isEmpty then
                .error (.hygieneViolation ["PR narrative summary must not be empty"])
              else
                match validatePopulatedTemplateSections requiredHeadings fallback with
                | .error err => .error err
                | .ok () => .ok fallback
            else
              let authHeadings := extractTemplateH1Headings authClean
              if headingsPresentInOrder requiredHeadings authHeadings then
                match validatePopulatedTemplateSections requiredHeadings authClean with
                | .error err => .error err
                | .ok () => .ok authClean
              else
                .error (.hygieneViolation
                  ["author narrative is missing or reordered required trusted pr.template headings"])
  match baseRes with
  | .error err => .error err
  | .ok narrative =>
    if hasReservedAppendixToken narrative || hasReservedAttestationToken narrative then
      .error (.hygieneViolation ["PR narrative must not contain reserved vandv appendix/attestation markers"])
    else
      match validateNarrativeMarkdownHygiene "PR narrative" narrative with
      | .error err => .error err
      | .ok () => .ok narrative

def renderAppendixBlock (input : PRRenderInput) : String :=
  let marker := renderAttestationMarker input.headSha input.policy.digest
  let riskClean := VandVCore.trimStr (normalizeNewlines input.riskSummary)
  let verClean := VandVCore.trimStr (normalizeNewlines input.verificationSummary)
  let inner :=
    if input.policy.prMinimalAppendix then
      let riskLine :=
        if riskClean.isEmpty then ""
        else "Risk: " ++ collapseInlineSpaces riskClean
      joinMarkdownBlocks [riskLine, marker]
    else
      let riskSec :=
        if riskClean.isEmpty then ""
        else "## Risk Assessment\n\n" ++ riskClean
      let verSec :=
        if verClean.isEmpty then ""
        else "## Verification\n\n" ++ verClean
      joinMarkdownBlocks [riskSec, verSec, marker]
  appendixStartMarker ++ "\n" ++ inner ++ "\n" ++ appendixEndMarker

def hasReservedMarkers (s : String) : Bool :=
  hasReservedAppendixToken s || hasReservedAttestationToken s

def renderPullRequestBody (input : PRRenderInput) : Except HostError String :=
  let intentHasReserved :=
    match input.intentText with
    | some rawIntent => hasReservedMarkers rawIntent
    | none => false
  if intentHasReserved then
    .error (.hygieneViolation ["PR intentText must not contain reserved vandv appendix/attestation markers"])
  else if hasReservedMarkers input.riskSummary then
    .error (.hygieneViolation ["PR riskSummary must not contain reserved vandv appendix/attestation markers"])
  else if hasReservedMarkers input.verificationSummary then
    .error (.hygieneViolation ["PR verificationSummary must not contain reserved vandv appendix/attestation markers"])
  else
    match normalizeClosingRefs input.repoSlug input.closingRefs with
    | .error err => .error err
    | .ok normClosing =>
      match renderNarrativeSection input with
      | .error err => .error err
      | .ok narrative =>
        let riskClean := VandVCore.trimStr (normalizeNewlines input.riskSummary)
        let verClean := VandVCore.trimStr (normalizeNewlines input.verificationSummary)
        let summaryCheck : Except HostError Unit := do
          if !riskClean.isEmpty then
            validateNarrativeMarkdownHygiene "PR riskSummary" riskClean
          if !verClean.isEmpty then
            validateNarrativeMarkdownHygiene "PR verificationSummary" verClean
        match summaryCheck with
        | .error err => .error err
        | .ok () =>
          let shouldPublishIntent := input.policy.prPublishIntent && input.callerPublishIntent
          let intentBlock :=
            if shouldPublishIntent then
              match input.intentText with
              | some rawIntent =>
                let cleanIntent := VandVCore.trimStr (normalizeNewlines rawIntent)
                if cleanIntent.isEmpty then ""
                else "## Intent\n\n" ++ cleanIntent
              | none => ""
            else ""
          let appendixBlock := renderAppendixBlock input
          let alreadyClosed := extractStandaloneClosingTargets input.repoSlug narrative
          let remainingCloses := normClosing.filter (fun r => !alreadyClosed.contains r)
          let issuesBlock :=
            if remainingCloses.isEmpty then ""
            else "## Issues\n\n" ++ String.intercalate "\n\n" (remainingCloses.map renderClosingLine)
          let body := joinMarkdownBlocks [narrative, intentBlock, appendixBlock, issuesBlock]
          match checkOutboundLeakHygiene "" body (some input.runId.value) with
          | .error err => .error err
          | .ok () =>
            if body.length > githubMaxPRBodyCodePoints then
              .error (.hygieneViolation
                [s!"rendered PR body exceeds GitHub limit of {githubMaxPRBodyCodePoints} code points ({body.length})"])
            else
              match extractLiveAttestation body with
              | .error err =>
                .error (.hygieneViolation
                  [s!"rendered PR body failed attestation round-trip: {err.describe}"])
              | .ok none =>
                .error (.hygieneViolation
                  ["rendered PR body missing parseable vandv attestation marker"])
              | .ok (some parsed) =>
                if parsed.headSha != input.headSha || parsed.policyDigest != input.policy.digest then
                  .error (.hygieneViolation
                    ["rendered PR body attestation round-trip mismatch"])
                else
                  .ok body

def renderPullRequest (title : String) (input : PRRenderInput) : Except HostError PRContent :=
  match checkPRTitleOutboundHygiene title (some input.runId.value) with
  | .error err => .error err
  | .ok cleanTitle =>
    match renderPullRequestBody input with
    | .error err => .error err
    | .ok body =>
      match checkOutboundLeakHygiene cleanTitle body (some input.runId.value) with
      | .error err => .error err
      | .ok () => .ok { title := cleanTitle, body := body }

def splitOwnerRepo (slug : String) : Except HostError (String × String) :=
  let clean := VandVCore.trimStr slug
  match clean.splitOn "/" with
  | [owner, repo] =>
    if isValidOwnerRepo clean then .ok (owner, repo)
    else .error (.permanent none s!"invalid GitHub repository slug: {slug}")
  | _ => .error (.permanent none s!"expected owner/repo slug, got: {slug}")

def normalizedHost (cfg : GitHubConfig) : String :=
  VandVCore.asciiLower (VandVCore.trimStr cfg.host)

def repoFlagValue (cfg : GitHubConfig) : String :=
  let h := normalizedHost cfg
  let s := VandVCore.trimStr cfg.repoSlug
  if h.isEmpty then s
  else h ++ "/" ++ s

def headRefValue (cfg : GitHubConfig) (branch : VandVCore.BranchRef) : String :=
  match cfg.forkOwner with
  | some owner =>
    let o := VandVCore.trimStr owner
    if o.isEmpty then branch.branch else o ++ ":" ++ branch.branch
  | none => branch.branch

def parsePrUrlNumber (expectedHost expectedRepoSlug rawUrl : String) : Except HostError Nat :=
  let trimmed := VandVCore.trimStr rawUrl
  if trimmed.isEmpty || trimmed.toList.contains '?' || trimmed.toList.contains '#' then
    .error (.permanent none s!"invalid GitHub PR URL: {rawUrl}")
  else
    let afterScheme? :=
      match stripPrefixOpt trimmed "https://" with
      | some r => some r
      | none => stripPrefixOpt trimmed "http://"
    match afterScheme? with
    | none => .error (.permanent none s!"expected http(s) GitHub PR URL: {rawUrl}")
    | some afterScheme =>
      match splitOnce afterScheme "/" with
      | none => .error (.permanent none s!"missing path in GitHub PR URL: {rawUrl}")
      | some (hostPart, pathPart) =>
        let hostOnly :=
          match splitOnce hostPart ":" with
          | some (h, _) => h
          | none => hostPart
        let expHost := VandVCore.asciiLower (VandVCore.trimStr expectedHost)
        if !expHost.isEmpty && VandVCore.asciiLower hostOnly != expHost then
          .error (.permanent none s!"PR URL host '{hostOnly}' does not match expected host '{expHost}'")
        else
          let cleanPath :=
            match stripSuffixOpt pathPart "/" with
            | some p => p
            | none => pathPart
          match cleanPath.splitOn "/" with
          | [owner, repo, "pull", numStr] =>
            let actualSlug := owner ++ "/" ++ repo
            let expSlug := VandVCore.asciiLower (VandVCore.trimStr expectedRepoSlug)
            if !isValidOwnerRepo actualSlug then
              .error (.permanent none s!"invalid repository path in PR URL: {rawUrl}")
            else if !expSlug.isEmpty && VandVCore.asciiLower actualSlug != expSlug then
              .error (.permanent none s!"PR URL repository '{actualSlug}' does not match expected '{expSlug}'")
            else if !isPositiveDecimal numStr then
              .error (.permanent none s!"invalid PR number in URL: {rawUrl}")
            else
              match numStr.toNat? with
              | some n => .ok n
              | none => .error (.permanent none s!"invalid PR number in URL: {rawUrl}")
          | _ => .error (.permanent none s!"expected /owner/repo/pull/N URL, got: {rawUrl}")

def extractPrNumberFromRef (cfg : GitHubConfig) (prRef : VandVCore.PullRequestRef) : Except HostError Nat :=
  let raw := VandVCore.trimStr prRef.value
  if raw.startsWith "https://" || raw.startsWith "http://" then
    parsePrUrlNumber cfg.host cfg.repoSlug raw
  else
    let numStr :=
      match stripPrefixOpt raw "#" with
      | some s => s
      | none => raw
    if isPositiveDecimal numStr then
      match numStr.toNat? with
      | some n => .ok n
      | none => .error (.permanent none s!"invalid PR ref: {raw}")
    else
      .error (.permanent none s!"invalid PR ref: {raw}")

def jsonReqPosNat (entries : List (String × VandVCore.JsonValue)) (key field : String) :
    Except HostError Nat :=
  match VandVCore.jsonFindEntry entries key with
  | some (.num n) =>
    match n.toNat? with
    | some k =>
      if k > 0 then .ok k
      else .error (.decodeError (.schemaViolation field s!"expected positive integer for '{field}'"))
    | none => .error (.decodeError (.schemaViolation field s!"expected positive integer for '{field}'"))
  | some _ => .error (.decodeError (.schemaViolation field s!"expected JSON integer for '{field}'"))
  | none => .error (.decodeError (.schemaViolation field s!"missing required JSON field '{field}'"))

def jsonReqStrHost (entries : List (String × VandVCore.JsonValue)) (key field : String) :
    Except HostError String :=
  match VandVCore.jsonReqString entries key field with
  | .ok s => .ok s
  | .error err => .error (.decodeError err)

def jsonOptStrHost (entries : List (String × VandVCore.JsonValue)) (key field : String) :
    Except HostError (Option String) :=
  match VandVCore.jsonOptString entries key field with
  | .ok s => .ok s
  | .error err => .error (.decodeError err)

def decodeGitHubPrEntry (cfg : GitHubConfig) (v : VandVCore.JsonValue) :
    Except HostError (Option VandVCore.RawForgePR) :=
  match v.asObject? with
  | none => .error (.decodeError (.schemaViolation "gh_pr_list" "expected JSON object for PR entry"))
  | some entries =>
    match jsonReqPosNat entries "number" "gh_pr_list.number" with
    | .error err => .error err
    | .ok num =>
      match jsonReqStrHost entries "url" "gh_pr_list.url" with
      | .error err => .error err
      | .ok rawUrl =>
        match parsePrUrlNumber cfg.host cfg.repoSlug rawUrl with
        | .error err => .error err
        | .ok urlNum =>
          if urlNum != num then
            .error (.decodeError (.schemaViolation "gh_pr_list"
              s!"PR number {num} does not match URL number {urlNum}"))
          else
            match jsonReqStrHost entries "baseRefName" "gh_pr_list.baseRefName" with
            | .error err => .error err
            | .ok baseRef =>
              match jsonReqStrHost entries "headRefName" "gh_pr_list.headRefName" with
              | .error err => .error err
              | .ok headRef =>
                let expectedOwnerRes : Except HostError String :=
                  match cfg.forkOwner with
                  | some rawForkOwner =>
                    let fo := VandVCore.trimStr rawForkOwner
                    if !fo.isEmpty then .ok fo
                    else
                      match splitOwnerRepo cfg.repoSlug with
                      | .ok (repoOwner, _) => .ok repoOwner
                      | .error err => .error err
                  | none =>
                    match splitOwnerRepo cfg.repoSlug with
                    | .ok (repoOwner, _) => .ok repoOwner
                    | .error err => .error err
                let ownerMatchesRes : Except HostError Bool :=
                  match expectedOwnerRes with
                  | .error err => .error err
                  | .ok wantOwner =>
                    match VandVCore.jsonFindEntry entries "headRepositoryOwner" with
                    | some (.obj ownerEntries) =>
                      match jsonReqStrHost ownerEntries "login" "gh_pr_list.headRepositoryOwner.login" with
                      | .error err => .error err
                      | .ok login =>
                        let trimmedLogin := VandVCore.trimStr login
                        if trimmedLogin.isEmpty then
                          .error (.decodeError (.schemaViolation "gh_pr_list.headRepositoryOwner.login"
                            "empty headRepositoryOwner.login in PR list entry"))
                        else
                          .ok (VandVCore.asciiLower trimmedLogin ==
                            VandVCore.asciiLower (VandVCore.trimStr wantOwner))
                    | _ =>
                      .error (.decodeError (.schemaViolation "gh_pr_list.headRepositoryOwner"
                        "missing headRepositoryOwner.login for PR ownership verification"))
                match ownerMatchesRes with
                | .error err => .error err
                | .ok false => .ok none
                | .ok true =>
                  .ok (some
                    { prRef := VandVCore.trimStr rawUrl
                      branch := headRef
                      baseBranch := baseRef })

def decodeGitHubPrListJson
    (cfg : GitHubConfig)
    (branch : VandVCore.BranchRef)
    (rawJson : String) : Except HostError (Option VandVCore.ForgePRInfo) :=
  match VandVCore.parseJson rawJson with
  | .error err => .error (.decodeError (.schemaViolation "gh_pr_list" err.format))
  | .ok (.arr items) =>
    let rec go (xs : List VandVCore.JsonValue) (accRev : List VandVCore.RawForgePR) :
        Except HostError (List VandVCore.RawForgePR) :=
      match xs with
      | [] => .ok accRev.reverse
      | x :: rest =>
        match decodeGitHubPrEntry cfg x with
        | .error err => .error err
        | .ok none => go rest accRev
        | .ok (some entry) => go rest (entry :: accRev)
    match go items [] with
    | .error err => .error err
    | .ok rawPrs =>
      match VandVCore.decodeForgePRLookup branch rawPrs with
      | .ok pr? => .ok pr?
      | .error err => .error (.decodeError err)
  | .ok _ => .error (.decodeError (.schemaViolation "gh_pr_list" "expected JSON array from gh pr list"))

def decodeGitHubLivePrJson
    (cfg : GitHubConfig)
    (expectedNumber : Option Nat)
    (rawJson : String) : Except HostError LivePullRequest :=
  match VandVCore.parseJson rawJson with
  | .error err => .error (.decodeError (.schemaViolation "gh_pr_view" err.format))
  | .ok val =>
    match val.asObject? with
    | none => .error (.decodeError (.schemaViolation "gh_pr_view" "expected JSON object from gh pr view"))
    | some entries =>
      match jsonReqPosNat entries "number" "gh_pr_view.number" with
      | .error err => .error err
      | .ok num =>
        let numMatchOk :=
          match expectedNumber with
          | none => true
          | some exp => exp == num
        if !numMatchOk then
          .error (.decodeError (.schemaViolation "gh_pr_view.number"
            s!"PR number mismatch: got {num}"))
        else
          match jsonReqStrHost entries "url" "gh_pr_view.url" with
          | .error err => .error err
          | .ok rawUrl =>
            match parsePrUrlNumber cfg.host cfg.repoSlug rawUrl with
            | .error err => .error err
            | .ok urlNum =>
              if urlNum != num then
                .error (.decodeError (.schemaViolation "gh_pr_view.url"
                  s!"PR number {num} does not match URL number {urlNum}"))
              else
                match jsonReqStrHost entries "state" "gh_pr_view.state" with
                | .error err => .error err
                | .ok stateRaw =>
                  match jsonReqStrHost entries "headRefName" "gh_pr_view.headRefName" with
                  | .error err => .error err
                  | .ok headBranchRaw =>
                    match jsonReqStrHost entries "baseRefName" "gh_pr_view.baseRefName" with
                    | .error err => .error err
                    | .ok baseBranchRaw =>
                      match jsonReqStrHost entries "headRefOid" "gh_pr_view.headRefOid" with
                      | .error err => .error err
                      | .ok headOidRaw =>
                        match jsonReqStrHost entries "title" "gh_pr_view.title" with
                        | .error err => .error err
                        | .ok title =>
                          match jsonReqStrHost entries "body" "gh_pr_view.body" with
                          | .error err => .error err
                          | .ok body =>
                            match VandVCore.PullRequestRef.parse (VandVCore.trimStr rawUrl) with
                            | .error err => .error (.decodeError err)
                            | .ok prRef =>
                              match VandVCore.CommitSha.parse headOidRaw with
                              | .error err => .error (.decodeError err)
                              | .ok headSha =>
                                let headBranch := VandVCore.BranchRef.stripHeadsPrefix (VandVCore.trimStr headBranchRaw)
                                let baseBranch := VandVCore.BranchRef.stripHeadsPrefix (VandVCore.trimStr baseBranchRaw)
                                if !VandVCore.isStrictToken headBranch VandVCore.maxIdentifierBytes then
                                  .error (.decodeError (.invalidIdentifier "gh_pr_view.headRefName" "invalid head branch"))
                                else if !VandVCore.isStrictToken baseBranch VandVCore.maxIdentifierBytes then
                                  .error (.decodeError (.invalidIdentifier "gh_pr_view.baseRefName" "invalid base branch"))
                                else
                                  .ok
                                    { info :=
                                        { prRef := prRef
                                          branch := headBranch
                                          liveBaseBranch := baseBranch }
                                      url := VandVCore.trimStr rawUrl
                                      headSha := headSha
                                      title := title
                                      body := body
                                      state := (VandVCore.trimStr stateRaw).toUpper }

def normalizeGitHubCheckRunPendingStatus (statusRaw : String) : String :=
  match VandVCore.asciiLower (VandVCore.trimStr statusRaw) with
  | "queued" | "waiting" | "requested" | "pending" => "queued"
  | "in_progress" => "in_progress"
  | "completed" => "completed_without_conclusion"
  | other => other

def normalizeGitHubCheckRunStatus (statusRaw : String) (conclusion? : Option String) : String :=
  match conclusion? with
  | some rawConc =>
    let conc := VandVCore.asciiLower (VandVCore.trimStr rawConc)
    if conc.isEmpty then
      normalizeGitHubCheckRunPendingStatus statusRaw
    else
      match conc with
      | "success" => "success"
      | "neutral" => "neutral"
      | "skipped" => "skipped"
      | "failure" => "failure"
      | "timed_out" => "timed_out"
      | "action_required" => "action_required"
      | "cancelled" | "startup_failure" | "stale" => "failure"
      | other => other
  | none =>
    normalizeGitHubCheckRunPendingStatus statusRaw

def normalizeGitHubStatusContextState (stateRaw : String) : String :=
  match VandVCore.asciiLower (VandVCore.trimStr stateRaw) with
  | "success" => "success"
  | "pending" | "expected" => "pending"
  | "failure" => "failure"
  | "error" => "error"
  | other => other

def decodeGitHubCheckNode (v : VandVCore.JsonValue) : Except HostError VandVCore.RawForgeCheck :=
  match v.asObject? with
  | none => .error (.decodeError (.schemaViolation "gh_checks" "expected JSON object for check node"))
  | some entries =>
    match jsonReqStrHost entries "__typename" "gh_checks.__typename" with
    | .error err => .error err
    | .ok typename =>
      match typename with
      | "CheckRun" =>
        match jsonReqStrHost entries "name" "gh_checks.CheckRun.name" with
        | .error err => .error err
        | .ok name =>
          match jsonReqStrHost entries "status" "gh_checks.CheckRun.status" with
          | .error err => .error err
          | .ok status =>
            match jsonOptStrHost entries "conclusion" "gh_checks.CheckRun.conclusion" with
            | .error err => .error err
            | .ok conc? =>
              let appSlugRes : Except HostError String :=
                match VandVCore.jsonFindEntry entries "checkSuite" with
                | none | some .null => .ok ""
                | some (.obj suiteEntries) =>
                  match VandVCore.jsonFindEntry suiteEntries "app" with
                  | none | some .null => .ok ""
                  | some (.obj appEntries) =>
                    match jsonOptStrHost appEntries "slug" "gh_checks.CheckRun.checkSuite.app.slug" with
                    | .error err => .error err
                    | .ok slug? => .ok (VandVCore.trimStr (slug?.getD ""))
                  | some _ =>
                    .error (.decodeError (.schemaViolation "gh_checks.CheckRun.checkSuite.app" "expected object or null"))
                | some _ =>
                  .error (.decodeError (.schemaViolation "gh_checks.CheckRun.checkSuite" "expected object or null"))
              match appSlugRes with
              | .error err => .error err
              | .ok appSlug =>
                .ok
                  { name := name
                    appName := appSlug
                    status := normalizeGitHubCheckRunStatus status conc?
                    isReviewBotApp := isKnownReviewBotApp appSlug }
      | "StatusContext" =>
        match jsonReqStrHost entries "context" "gh_checks.StatusContext.context" with
        | .error err => .error err
        | .ok ctxName =>
          match jsonReqStrHost entries "state" "gh_checks.StatusContext.state" with
          | .error err => .error err
          | .ok state =>
            .ok
              { name := ctxName
                appName := ""
                status := normalizeGitHubStatusContextState state
                isReviewBotApp := false }
      | other =>
        .error (.decodeError (.schemaViolation "gh_checks.__typename"
          s!"unsupported GitHub status context type: {other}"))

def decodeGitHubChecksPageJson
    (rawJson : String)
    (prevCursor : String) : Except HostError (List VandVCore.RawForgeCheck × Option String) :=
  match VandVCore.parseJson rawJson with
  | .error err => .error (.decodeError (.schemaViolation "gh_checks" err.format))
  | .ok val =>
    match val.asObject? with
    | none => .error (.decodeError (.schemaViolation "gh_checks" "expected JSON object from gh api graphql"))
    | some rootEntries =>
      let hasGraphQLErrors :=
        match VandVCore.jsonFindEntry rootEntries "errors" with
        | some (.arr items) => !items.isEmpty
        | some .null | none => false
        | some _ => true
      if hasGraphQLErrors then
        .error (.permanent none "gh api graphql returned GraphQL errors")
      else
        match VandVCore.jsonFindEntry rootEntries "data" with
        | some (.obj dataEntries) =>
          match VandVCore.jsonFindEntry dataEntries "repository" with
          | some (.obj repoEntries) =>
            match VandVCore.jsonFindEntry repoEntries "object" with
            | some (.obj objEntries) =>
              match VandVCore.jsonFindEntry objEntries "statusCheckRollup" with
              | none | some .null => .ok ([], none)
              | some (.obj rollupEntries) =>
                match VandVCore.jsonFindEntry rollupEntries "contexts" with
                | some (.obj ctxEntries) =>
                  match VandVCore.jsonFindEntry ctxEntries "nodes" with
                  | some (.arr nodeVals) =>
                    let rec decodeNodes (xs : List VandVCore.JsonValue) (accRev : List VandVCore.RawForgeCheck) :
                        Except HostError (List VandVCore.RawForgeCheck) :=
                      match xs with
                      | [] => .ok accRev.reverse
                      | x :: rest =>
                        match decodeGitHubCheckNode x with
                        | .error err => .error err
                        | .ok chk => decodeNodes rest (chk :: accRev)
                    match decodeNodes nodeVals [] with
                    | .error err => .error err
                    | .ok checks =>
                      match VandVCore.jsonFindEntry ctxEntries "pageInfo" with
                      | none | some .null => .ok (checks, none)
                      | some (.obj pageEntries) =>
                        match VandVCore.jsonOptBool pageEntries "hasNextPage" "gh_checks.pageInfo.hasNextPage" false with
                        | .error err => .error (.decodeError err)
                        | .ok false => .ok (checks, none)
                        | .ok true =>
                          match jsonOptStrHost pageEntries "endCursor" "gh_checks.pageInfo.endCursor" with
                          | .error err => .error err
                          | .ok cursor? =>
                            let nextCursor := VandVCore.trimStr (cursor?.getD "")
                            if nextCursor.isEmpty || nextCursor == prevCursor then
                              .error (.decodeError (.schemaViolation "gh_checks.pageInfo"
                                "invalid or non-advancing GraphQL pagination cursor"))
                            else
                              .ok (checks, some nextCursor)
                      | some _ =>
                        .error (.decodeError (.schemaViolation "gh_checks.pageInfo" "expected object"))
                  | _ => .error (.decodeError (.schemaViolation "gh_checks.nodes" "expected JSON array"))
                | _ => .error (.decodeError (.schemaViolation "gh_checks.contexts" "expected JSON object"))
              | some _ => .error (.decodeError (.schemaViolation "gh_checks.statusCheckRollup" "expected object or null"))
            | _ => .error (.decodeError (.schemaViolation "gh_checks.object" "commit object not found in GraphQL response"))
          | _ => .error (.decodeError (.schemaViolation "gh_checks.repository" "repository not found in GraphQL response"))
        | _ => .error (.decodeError (.schemaViolation "gh_checks.data" "missing data object in GraphQL response"))

def decodeGitHubCIStatusFromChecks
    (policy : VandVCore.TrustedPolicySnapshot)
    (headSha : VandVCore.CommitSha)
    (checks : List VandVCore.RawForgeCheck) : Except HostError VandVCore.ForgeCIOutcome :=
  match VandVCore.decodeForgeCIStatus policy headSha.value checks with
  | .ok out => .ok out
  | .error err => .error (.decodeError err)

def containsBoundedCodePhrase (lower needle : String) : Bool :=
  match lower.splitOn needle with
  | [] | [_] => false
  | _ :: tails =>
    tails.any fun tail =>
      match tail.toList with
      | [] => true
      | c :: _ => !VandVCore.isAsciiDigit c

def detectHttpStatusCode (lowerDetail : String) (codes : List Nat) : Option Nat :=
  codes.find? fun code =>
    let s := toString code
    containsBoundedCodePhrase lowerDetail ("http " ++ s) ||
    containsBoundedCodePhrase lowerDetail ("http: " ++ s) ||
    containsBoundedCodePhrase lowerDetail ("http/1.1 " ++ s) ||
    containsBoundedCodePhrase lowerDetail ("http/2 " ++ s) ||
    containsBoundedCodePhrase lowerDetail ("status " ++ s) ||
    containsBoundedCodePhrase lowerDetail ("status code " ++ s) ||
    containsBoundedCodePhrase lowerDetail ("status code: " ++ s) ||
    containsBoundedCodePhrase lowerDetail ("status: " ++ s) ||
    containsBoundedCodePhrase lowerDetail ("status:" ++ s) ||
    containsBoundedCodePhrase lowerDetail ("status=" ++ s) ||
    containsSubstr lowerDetail (s ++ " bad ") ||
    containsSubstr lowerDetail (s ++ " unauthorized") ||
    containsSubstr lowerDetail (s ++ " forbidden") ||
    containsSubstr lowerDetail (s ++ " not found") ||
    containsSubstr lowerDetail (s ++ " unprocessable") ||
    containsSubstr lowerDetail (s ++ " internal server error") ||
    containsSubstr lowerDetail (s ++ " service unavailable") ||
    containsSubstr lowerDetail (s ++ " gateway timeout")

def permanentErrorPhrases : List String :=
  [ "unauthorized",
    "forbidden",
    "permission denied",
    "bad credentials",
    "resource not accessible",
    "not logged in",
    "authentication failed",
    "unprocessable entity",
    "validation failed",
    "unknown flag",
    "flag needs an argument",
    "executable file not found",
    "command not found",
    "no such file",
    "already exists",
    "not found" ]

def transientErrorPhrases : List String :=
  [ "internal server error",
    "bad gateway",
    "service unavailable",
    "gateway timeout",
    "unexpected end of json input",
    "unexpected eof",
    "something went wrong while executing your query",
    "we had issues producing the response",
    "connection reset",
    "connection refused",
    "broken pipe",
    "i/o timeout",
    "tls handshake timeout",
    "client.timeout exceeded",
    "server closed idle connection",
    "http2: client connection lost",
    "http2: server sent goaway",
    "stream error:",
    "temporary failure in name resolution",
    "no such host",
    "use of closed network connection",
    "remote error: tls",
    "dial tcp",
    "read tcp",
    "write tcp" ]

def classifyGhFailure (res : VandVShell.Posix.ProcResult) (stderr : String) : HostError :=
  let detail := VandVCore.trimStr stderr
  if res.timedOut then
    .timedOut (if detail.isEmpty then "gh subprocess timed out" else detail)
  else
    let lower := VandVCore.asciiLower detail
    if lower.isEmpty then
      .permanent none s!"gh exited with code {res.exitCode}"
    else
      match detectHttpStatusCode lower [400, 401, 403, 404, 405, 409, 410, 413, 422] with
      | some code => .permanent (some code) detail
      | none =>
        if permanentErrorPhrases.any (fun p => containsSubstr lower p) then
          .permanent none detail
        else
          match detectHttpStatusCode lower [500, 502, 503, 504] with
          | some _ => .transient detail
          | none =>
            let words := splitByPred isAlnumAscii lower
            if transientErrorPhrases.any (fun p => containsSubstr lower p) || words.contains "eof" then
              .transient detail
            else
              .permanent none detail

def isExecutableFile (path : String) : IO Bool := do
  if path.isEmpty || path.toList.contains (Char.ofNat 0) then
    return false
  try
    let resolved ← IO.FS.realPath (System.FilePath.mk path)
    match ← VandVShell.Posix.lstatPath resolved.toString with
    | .ok st => return st.kind == .file && (st.mode &&& 0o111) != 0
    | .error _ => return false
  catch _ =>
    return false

def searchPathForExe (exeName : String) (pathEnv : String) : IO (Option String) := do
  for rawDir in pathEnv.splitOn ":" do
    let dir := VandVCore.trimStr rawDir
    if !dir.isEmpty && dir.startsWith "/" then
      let cleanDir :=
        match stripSuffixOpt dir "/" with
        | some d => d
        | none => dir
      let cand := cleanDir ++ "/" ++ exeName
      if ← isExecutableFile cand then
        return some cand
  return none

def resolveGhExecutable (configured : Option String) : IO (Except HostError String) := do
  match configured with
  | some raw =>
    let p := VandVCore.trimStr raw
    if p.isEmpty || p.toList.contains (Char.ofNat 0) then
      return .error (.unavailable "configured gh executable path is empty or invalid")
    else if p.startsWith "/" then
      if ← isExecutableFile p then
        return .ok p
      else
        return .error (.unavailable s!"configured gh executable not found or not executable: {p}")
    else if p.toList.contains '/' then
      let cwdRes : Except HostError System.FilePath ←
        try
          pure (.ok (← IO.currentDir))
        catch e =>
          pure (.error (.unavailable s!"could not determine current directory: {e}"))
      match cwdRes with
      | .error err => return .error err
      | .ok cwd =>
        let absPath := (cwd / (System.FilePath.mk p)).normalize.toString
        if ← isExecutableFile absPath then
          return .ok absPath
        else
          return .error (.unavailable s!"configured relative gh executable not found or not executable: {p}")
    else
      let pathEnv := (← IO.getEnv "PATH").getD ""
      match ← searchPathForExe p pathEnv with
      | some resolved => return .ok resolved
      | none => return .error (.unavailable s!"gh executable '{p}' not found on PATH")
  | none =>
    let pathEnv := (← IO.getEnv "PATH").getD ""
    match ← searchPathForExe "gh" pathEnv with
    | some resolved => return .ok resolved
    | none => return .error (.unavailable "gh executable not found on PATH")

def trimTrailingSlashes (s : String) : String :=
  let cs := s.toList.reverse.dropWhile (· == '/')
  if cs.isEmpty then
    if s.startsWith "/" then "/" else ""
  else
    String.ofList cs.reverse

def resolveScratchBase (tempDirOpt : Option String) (ambientTmpDir : Option String) :
    Except HostError String :=
  match tempDirOpt with
  | some raw =>
    if raw.toList.contains (Char.ofNat 0) || VandVCore.hasForbiddenControl raw false then
      .error (.unavailable "invalid tempDir for gh scratch directory")
    else
      let base := trimTrailingSlashes (VandVCore.trimStr raw)
      if base.isEmpty || !base.startsWith "/" || base == "/" then
        .error (.unavailable "invalid tempDir for gh scratch directory")
      else
        .ok base
  | none =>
    match ambientTmpDir with
    | some raw =>
      if raw.toList.contains (Char.ofNat 0) || VandVCore.hasForbiddenControl raw false then
        .ok "/tmp"
      else
        let base := trimTrailingSlashes (VandVCore.trimStr raw)
        if base.isEmpty || !base.startsWith "/" || base == "/" then
          .ok "/tmp"
        else
          .ok base
    | none => .ok "/tmp"

def createScratchDirLoop (base : String) (pid : UInt32) (stamp : Nat) : Nat → IO (Except HostError String)
  | 0 => pure (.error (.unavailable "could not allocate unique private temp directory for gh"))
  | n + 1 => do
    let cand := s!"{base}/vandv-gh-{pid}-{stamp}-{n}"
    match ← VandVShell.Posix.mkdir0700 cand false with
    | .ok () => return .ok cand
    | .error (.osError _) => createScratchDirLoop base pid stamp n
    | .error err => return .error (.processError err)

def createPrivateScratchDir (tempDirOpt : Option String) : IO (Except HostError String) := do
  let ambient ← IO.getEnv "TMPDIR"
  let base ← match resolveScratchBase tempDirOpt ambient with
    | .ok b => pure b
    | .error err => return .error err
  let pid ← VandVShell.Posix.getPid
  let stamp ← IO.monoNanosNow
  createScratchDirLoop base pid stamp 32

def removeFileQuiet (path : String) : IO Unit := do
  try
    IO.FS.removeFile (System.FilePath.mk path)
  catch _ =>
    pure ()

def removeDirQuiet (path : String) : IO Unit := do
  try
    IO.FS.removeDir (System.FilePath.mk path)
  catch _ =>
    pure ()

def writePrivateFile0600 (path content : String) : IO (Except HostError Unit) := do
  match ← VandVShell.Posix.openFile0600 path true false with
  | .error err => return .error (.processError err)
  | .ok fd =>
    match ← VandVShell.Posix.closeFd fd with
    | .error err =>
      removeFileQuiet path
      return .error (.processError err)
    | .ok () =>
      try
        IO.FS.writeFile (System.FilePath.mk path) content
        return .ok ()
      catch e =>
        removeFileQuiet path
        return .error (.unavailable s!"failed to write private gh temp file: {e}")

def readBoundedOutputFile (label path : String) : IO (Except HostError String) := do
  match ← VandVShell.Posix.lstatPath path with
  | .error err => return .error (.processError err)
  | .ok st =>
    if st.kind != .file then
      return .error (.unavailable s!"gh {label} capture path is not a regular file")
    else if st.size > maxGhOutputBytes then
      return .error (.permanent none s!"gh {label} exceeded {maxGhOutputBytes} byte cap ({st.size} bytes)")
    else
      try
        let data ← IO.FS.readFile (System.FilePath.mk path)
        if data.utf8ByteSize.toUInt64 > maxGhOutputBytes then
          return .error (.permanent none s!"gh {label} exceeded {maxGhOutputBytes} byte cap")
        return .ok data
      catch e =>
        return .error (.unavailable s!"failed to read gh {label}: {e}")

def runGhOnce
    (cfg : GitHubConfig)
    (ghExe : String)
    (args : Array String)
    (payloadFile? : Option (String × String) := none) : IO (Except HostError (String × String)) := do
  let scratchDir ← match ← createPrivateScratchDir cfg.tempDir with
    | .ok d => pure d
    | .error err => return .error err
  let outPath := scratchDir ++ "/stdout.tmp"
  let errPath := scratchDir ++ "/stderr.tmp"
  let payloadPath? := payloadFile?.map (fun (name, _) => scratchDir ++ "/" ++ name)
  try
    let finalArgs ← match payloadFile?, payloadPath? with
      | some (_, content), some pPath =>
        match ← writePrivateFile0600 pPath content with
        | .error err => return .error err
        | .ok () => pure (args.push pPath)
      | _, _ => pure args
    let outFd ← match ← VandVShell.Posix.openFile0600 outPath true false with
      | .ok fd => pure fd
      | .error err => return .error (.processError err)
    let errFd ← match ← VandVShell.Posix.openFile0600 errPath true false with
      | .ok fd => pure fd
      | .error err =>
        let _ ← VandVShell.Posix.closeFd outFd
        return .error (.processError err)
    let env ← buildGhEnv cfg.extraEnv
    let runRes ←
      try
        VandVShell.Posix.runPgid
          ghExe
          finalArgs
          false
          env
          cfg.workDir
          (some outFd)
          (some errFd)
          cfg.commandTimeoutMs
          cfg.killGraceMs
      finally
        let _ ← VandVShell.Posix.closeFd outFd
        let _ ← VandVShell.Posix.closeFd errFd
    match runRes with
    | .error err => return .error (.processError err)
    | .ok procRes =>
      let stdout ← match ← readBoundedOutputFile "stdout" outPath with
        | .ok s => pure s
        | .error err => return .error err
      let stderr ← match ← readBoundedOutputFile "stderr" errPath with
        | .ok s => pure s
        | .error err => return .error err
      if procRes.timedOut || procRes.exitCode != 0 then
        return .error (classifyGhFailure procRes stderr)
      else
        return .ok (stdout, stderr)
  finally
    removeFileQuiet outPath
    removeFileQuiet errPath
    match payloadPath? with
    | some pPath => removeFileQuiet pPath
    | none => pure ()
    removeDirQuiet scratchDir

def runGhWithRetryLoop
    (cfg : GitHubConfig)
    (ghExe : String)
    (args : Array String)
    (payloadFile? : Option (String × String))
    (sleepMs : Nat → IO Unit)
    (retriesLeft : Nat) : IO (Except HostError String) := do
  match ← runGhOnce cfg ghExe args payloadFile? with
  | .ok (stdout, _) => return .ok stdout
  | .error err =>
    if err.isTransient then
      match retriesLeft with
      | 0 => return .error err
      | nextLeft + 1 =>
        sleepMs cfg.retryDelayMs
        runGhWithRetryLoop cfg ghExe args payloadFile? sleepMs nextLeft
    else
      return .error err
termination_by retriesLeft

def runGhWithRetry
    (cfg : GitHubConfig)
    (args : Array String)
    (sleepMs : Nat → IO Unit)
    (payloadFile? : Option (String × String) := none) : IO (Except HostError String) := do
  let ghExe ← match ← resolveGhExecutable cfg.ghExecutable with
    | .ok p => pure p
    | .error err => return .error err
  runGhWithRetryLoop cfg ghExe args payloadFile? sleepMs cfg.maxTransientRetries

def checkAvailableImpl (cfg : GitHubConfig) : IO (Except HostError Unit) := do
  let ghExe ← match ← resolveGhExecutable cfg.ghExecutable with
    | .ok p => pure p
    | .error err => return .error err
  let h := normalizedHost cfg
  let args : Array String :=
    if h.isEmpty then #["auth", "status"]
    else #["auth", "status", "--hostname", h]
  match ← runGhOnce cfg ghExe args with
  | .ok _ => return .ok ()
  | .error err => return .error (.unavailable err.describe)

def findPullRequestByBranchImpl
    (cfg : GitHubConfig)
    (sleepMs : Nat → IO Unit)
    (branch : VandVCore.BranchRef) : IO (Except HostError (Option VandVCore.ForgePRInfo)) := do
  let _ ← match splitOwnerRepo cfg.repoSlug with
    | .ok pair => pure pair
    | .error err => return .error err
  let args : Array String :=
    #[ "pr", "list",
       "--repo", repoFlagValue cfg,
       "--head", branch.branch,
       "--state", "open",
       "--json", "number,url,baseRefName,headRefName,headRepositoryOwner" ]
  match ← runGhWithRetry cfg args sleepMs with
  | .error err => return .error err
  | .ok stdout => return decodeGitHubPrListJson cfg branch stdout

def getLivePullRequestImpl
    (cfg : GitHubConfig)
    (sleepMs : Nat → IO Unit)
    (prRef : VandVCore.PullRequestRef) : IO (Except HostError LivePullRequest) := do
  let _ ← match splitOwnerRepo cfg.repoSlug with
    | .ok pair => pure pair
    | .error err => return .error err
  let prNum ← match extractPrNumberFromRef cfg prRef with
    | .ok n => pure n
    | .error err => return .error err
  let args : Array String :=
    #[ "pr", "view", toString prNum,
       "--repo", repoFlagValue cfg,
       "--json", "number,url,state,headRefName,baseRefName,headRefOid,title,body" ]
  match ← runGhWithRetry cfg args sleepMs with
  | .error err => return .error err
  | .ok stdout => return decodeGitHubLivePrJson cfg (some prNum) stdout

def createPullRequestLoop
    (cfg : GitHubConfig)
    (ghExe : String)
    (sleepMs : Nat → IO Unit)
    (branch : VandVCore.BranchRef)
    (baseBranch : String)
    (content : PRContent)
    (retriesLeft : Nat) : IO (Except HostError VandVCore.ForgePRInfo) := do
  let mut args : Array String :=
    #[ "pr", "create",
       "--repo", repoFlagValue cfg,
       "--head", headRefValue cfg branch,
       "--base", baseBranch ]
  if cfg.draft then
    args := args.push "--draft"
  args := args ++ #["--title", content.title, "--body-file"]
  match ← runGhOnce cfg ghExe args (some ("pr-body.md", content.body)) with
  | .ok (stdout, _) =>
    let rawUrl := VandVCore.trimStr stdout
    match parsePrUrlNumber cfg.host cfg.repoSlug rawUrl with
    | .error err => return .error err
    | .ok _ =>
      match VandVCore.PullRequestRef.parse rawUrl with
      | .error err => return .error (.decodeError err)
      | .ok prRef =>
        return .ok
          { prRef := prRef
            branch := branch.branch
            liveBaseBranch := baseBranch }
  | .error err =>
    if !err.isRetryableForCreate then
      return .error err
    else
      match retriesLeft with
      | 0 => return .error err
      | nextLeft + 1 =>
        sleepMs cfg.retryDelayMs
        match ← findPullRequestByBranchImpl cfg sleepMs branch with
        | .error findErr =>
          return .error (.transient
            s!"{err.describe} (pre-replay branch PR lookup failed: {findErr.describe})")
        | .ok none =>
          createPullRequestLoop cfg ghExe sleepMs branch baseBranch content nextLeft
        | .ok (some found) =>
          if found.liveBaseBranch != baseBranch then
            return .error (.permanent none
              s!"pre-replay lookup found open PR {found.prRef.value} targeting '{found.liveBaseBranch}', expected '{baseBranch}'; refusing to adopt")
          else
            match ← getLivePullRequestImpl cfg sleepMs found.prRef with
            | .error readErr =>
              return .error (.transient
                s!"{err.describe} (pre-replay PR verification failed: {readErr.describe})")
            | .ok live =>
              if live.state != "OPEN" then
                return .error (.permanent none
                  s!"pre-replay lookup found non-open PR {found.prRef.value} (state={live.state}); refusing to adopt")
              else if normalizeNewlines live.body != normalizeNewlines content.body ||
                 VandVCore.trimStr live.title != VandVCore.trimStr content.title then
                return .error (.permanent none
                  s!"pre-replay lookup found open PR {found.prRef.value} with non-matching title or body; refusing to adopt")
              else
                return .ok found
termination_by retriesLeft

def createPullRequestImpl
    (cfg : GitHubConfig)
    (sleepMs : Nat → IO Unit)
    (branch : VandVCore.BranchRef)
    (baseBranch : String)
    (content : PRContent) : IO (Except HostError VandVCore.ForgePRInfo) := do
  let _ ← match splitOwnerRepo cfg.repoSlug with
    | .ok pair => pure pair
    | .error err => return .error err
  let cleanTitle ← match checkPRTitleOutboundHygiene content.title none with
    | .ok t => pure t
    | .error err => return .error err
  match checkOutboundLeakHygiene cleanTitle content.body none with
  | .error err => return .error err
  | .ok () => pure ()
  let normBase := VandVCore.BranchRef.stripHeadsPrefix (VandVCore.trimStr baseBranch)
  if !VandVCore.isStrictToken normBase VandVCore.maxIdentifierBytes then
    return .error (.decodeError (.invalidIdentifier "base_branch" "invalid PR base branch"))
  let ghExe ← match ← resolveGhExecutable cfg.ghExecutable with
    | .ok p => pure p
    | .error err => return .error err
  createPullRequestLoop cfg ghExe sleepMs branch normBase { content with title := cleanTitle } cfg.maxTransientRetries

def updatePullRequestImpl
    (cfg : GitHubConfig)
    (sleepMs : Nat → IO Unit)
    (prRef : VandVCore.PullRequestRef)
    (content : PRContent) : IO (Except HostError VandVCore.PullRequestRef) := do
  let titleOpt? ←
    if content.title.isEmpty then
      match checkOutboundLeakHygiene "" content.body none with
      | .error err => return .error err
      | .ok () => pure none
    else
      let cleanTitle ← match checkPRTitleOutboundHygiene content.title none with
        | .ok t => pure t
        | .error err => return .error err
      match checkOutboundLeakHygiene cleanTitle content.body none with
      | .error err => return .error err
      | .ok () => pure (some cleanTitle)
  let prNum ← match extractPrNumberFromRef cfg prRef with
    | .ok n => pure n
    | .error err => return .error err
  let (owner, repo) ← match splitOwnerRepo cfg.repoSlug with
    | .ok pair => pure pair
    | .error err => return .error err
  let fields : List (String × VandVCore.JsonValue) :=
    match titleOpt? with
    | none => [("body", .str content.body)]
    | some cleanTitle => [("title", .str cleanTitle), ("body", .str content.body)]
  let payloadJson := VandVCore.renderJson (.obj fields)
  let mut args : Array String := #["api"]
  let h := normalizedHost cfg
  if !h.isEmpty then
    args := args ++ #["--hostname", h]
  args := args ++ #["--method", "PATCH", s!"repos/{owner}/{repo}/pulls/{prNum}", "--input"]
  match ← runGhWithRetry cfg args sleepMs (some ("pr-patch.json", payloadJson)) with
  | .error err => return .error err
  | .ok _ => return .ok prRef

def fetchCommitChecksLoop
    (cfg : GitHubConfig)
    (sleepMs : Nat → IO Unit)
    (owner repo headSha : String)
    (cursor : String)
    (acc : List VandVCore.RawForgeCheck) : Nat → IO (Except HostError (List VandVCore.RawForgeCheck))
  | 0 => pure (.error (.permanent none "GitHub GraphQL check-run pagination exceeded bounded page cap"))
  | remaining + 1 => do
    let mut args : Array String := #["api"]
    let h := normalizedHost cfg
    if !h.isEmpty then
      args := args ++ #["--hostname", h]
    args := args ++ #[
      "graphql",
      "-f", "query=" ++ commitChecksQuery,
      "-f", "owner=" ++ owner,
      "-f", "name=" ++ repo,
      "-f", "oid=" ++ headSha
    ]
    if !cursor.isEmpty then
      args := args ++ #["-f", "cursor=" ++ cursor]
    match ← runGhWithRetry cfg args sleepMs with
    | .error err => return .error err
    | .ok stdout =>
      match decodeGitHubChecksPageJson stdout cursor with
      | .error err => return .error err
      | .ok (pageChecks, none) => return .ok (acc ++ pageChecks)
      | .ok (pageChecks, some nextCursor) =>
        fetchCommitChecksLoop cfg sleepMs owner repo headSha nextCursor (acc ++ pageChecks) remaining

def pollCheckRunsImpl
    (cfg : GitHubConfig)
    (sleepMs : Nat → IO Unit)
    (policy : VandVCore.TrustedPolicySnapshot)
    (prRef : VandVCore.PullRequestRef)
    (expectedHead : VandVCore.CommitSha) : IO (Except HostError VandVCore.ForgeCIOutcome) := do
  let liveBefore ← match ← getLivePullRequestImpl cfg sleepMs prRef with
    | .ok pr => pure pr
    | .error err => return .error err
  if liveBefore.state != "OPEN" then
    return .error (.permanent none s!"refusing CI check poll on non-open PR (state={liveBefore.state})")
  if liveBefore.headSha != expectedHead then
    return .error (.headChanged expectedHead liveBefore.headSha)
  let (owner, repo) ← match splitOwnerRepo cfg.repoSlug with
    | .ok pair => pure pair
    | .error err => return .error err
  let checks ← match ← fetchCommitChecksLoop cfg sleepMs owner repo expectedHead.value "" [] maxGraphQLCheckPages with
    | .ok chks => pure chks
    | .error err => return .error err
  let liveAfter ← match ← getLivePullRequestImpl cfg sleepMs prRef with
    | .ok pr => pure pr
    | .error err => return .error err
  if liveAfter.state != "OPEN" then
    return .error (.permanent none s!"PR transitioned to non-open state during CI check poll (state={liveAfter.state})")
  if liveAfter.headSha != expectedHead then
    return .error (.headChanged expectedHead liveAfter.headSha)
  return decodeGitHubCIStatusFromChecks policy expectedHead checks

def mkHost
    (cfg : GitHubConfig)
    (sleepMs : Nat → IO Unit := fun ms => IO.sleep ms.toUInt32) : VandVShell.Host :=
  { forge := .github
    checkAvailable := checkAvailableImpl cfg
    findPullRequestByBranch := findPullRequestByBranchImpl cfg sleepMs
    getLivePullRequest := getLivePullRequestImpl cfg sleepMs
    createPullRequest := createPullRequestImpl cfg sleepMs
    updatePullRequest := updatePullRequestImpl cfg sleepMs
    pollCheckRuns := pollCheckRunsImpl cfg sleepMs }

end VandVShell.GitHub
