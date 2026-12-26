module

public import VandVCore
public import VandVShell.Posix

public section

namespace VandVShell.Host

inductive ForgeKind where
  | github
  | custom (name : String)
  deriving @[expose] DecidableEq, @[expose] Repr

structure PRContent where
  title : String
  body : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure LivePullRequest where
  info : VandVCore.ForgePRInfo
  url : String
  headSha : VandVCore.CommitSha
  title : String
  body : String
  state : String
  deriving DecidableEq

namespace LivePullRequest

instance : Repr LivePullRequest where
  reprPrec p _ :=
    s!"LivePullRequest(info={repr p.info}, url={repr p.url}, head={repr p.headSha}, state={repr p.state})"

end LivePullRequest

structure PrePushAttestation where
  runId : VandVCore.RunId
  prRef : VandVCore.PullRequestRef
  proposedHead : VandVCore.CommitSha
  policyDigest : VandVCore.PolicyDigest
  deriving DecidableEq

namespace PrePushAttestation

instance : Repr PrePushAttestation where
  reprPrec a _ :=
    s!"PrePushAttestation(run={repr a.runId}, pr={repr a.prRef}, head={repr a.proposedHead}, digest={repr a.policyDigest})"

end PrePushAttestation

structure ParsedAttestationMarker where
  headSha : VandVCore.CommitSha
  policyDigest : VandVCore.PolicyDigest
  deriving DecidableEq

namespace ParsedAttestationMarker

instance : Repr ParsedAttestationMarker where
  reprPrec m _ :=
    s!"ParsedAttestationMarker(head={repr m.headSha}, digest={repr m.policyDigest})"

end ParsedAttestationMarker

structure ReconcileExpectation where
  prRef : VandVCore.PullRequestRef
  expectedHeadSha : VandVCore.CommitSha
  expectedPolicyDigest : Option VandVCore.PolicyDigest := none
  requiredClosingRefs : List String := []
  repoSlug : String := ""
  deriving DecidableEq

structure ReconciliationReport where
  livePr : LivePullRequest
  headShaMatches : Bool
  attestationMatchesHead : Bool
  closingRefsVerified : Bool
  missingClosingRefs : List String
  failureReasons : List String
  deriving DecidableEq

namespace ReconciliationReport

instance : Repr ReconciliationReport where
  reprPrec r _ :=
    s!"ReconciliationReport(pr={repr r.livePr.info.prRef}, headOk={r.headShaMatches}, attestOk={r.attestationMatchesHead}, closesOk={r.closingRefsVerified}, failures={repr r.failureReasons})"

def isMatch (r : ReconciliationReport) : Bool :=
  r.headShaMatches && r.attestationMatchesHead && r.closingRefsVerified && r.failureReasons.isEmpty

def toObservedExternalFact (r : ReconciliationReport) : VandVCore.ObservedExternalFact :=
  let isOpen := r.livePr.state == "OPEN"
  .pullRequestObserved
    r.livePr.info.prRef
    r.livePr.info.liveBaseBranch
    r.livePr.headSha
    (r.attestationMatchesHead && isOpen)
    (r.closingRefsVerified && isOpen)

def toPullRequestPublishedOutcome (r : ReconciliationReport) : VandVCore.EffectOutcome :=
  let isOpen := r.livePr.state == "OPEN"
  .pullRequestPublished
    r.livePr.info.prRef
    r.livePr.info.liveBaseBranch
    r.livePr.headSha
    (r.attestationMatchesHead && isOpen)
    (r.closingRefsVerified && isOpen)

end ReconciliationReport

structure CIPollConfig where
  maxAttempts : Nat := VandVCore.defaultMaxCIPollAttempts
  pollIntervalMs : Nat := 5000
  timeoutMs : Nat := 600000
  deriving @[expose] DecidableEq, @[expose] Repr

structure CIPollReport where
  outcome : VandVCore.ForgeCIOutcome
  attempts : Nat
  deriving DecidableEq

namespace CIPollReport

instance : Repr CIPollReport where
  reprPrec r _ := s!"CIPollReport(outcome={repr r.outcome}, attempts={r.attempts})"

end CIPollReport

inductive HostError where
  | unavailable (detail : String)
  | transient (detail : String)
  | permanent (statusCode : Option Nat) (detail : String)
  | timedOut (detail : String)
  | decodeError (err : VandVCore.DecodeError)
  | hygieneViolation (reasons : List String)
  | attestationFailed (detail : String)
  | reconciliationMismatch (report : ReconciliationReport)
  | headChanged (expected : VandVCore.CommitSha) (observed : VandVCore.CommitSha)
  | ciEmptyChecksRefused (headSha : VandVCore.CommitSha)
  | ciChecksFailed (headSha : VandVCore.CommitSha) (failedNames : VandVCore.NonEmptyList String)
  | ciReviewBotParked (headSha : VandVCore.CommitSha) (botAppName : String)
  | ciTimedOut (headSha : VandVCore.CommitSha) (attempts : Nat) (detail : String)
  | pushFailed (detail : String)
  | processError (err : VandVShell.Posix.PosixError)
  deriving DecidableEq

namespace HostError

def isTransient : HostError → Bool
  | .transient _ => true
  | _ => false

def isRetryableForCreate : HostError → Bool
  | .transient _ => true
  | .timedOut _ => true
  | _ => false

def describe : HostError → String
  | .unavailable detail => s!"forge unavailable: {detail}"
  | .transient detail => s!"transient forge error: {detail}"
  | .permanent none detail => s!"permanent forge error: {detail}"
  | .permanent (some code) detail => s!"permanent forge error (HTTP {code}): {detail}"
  | .timedOut detail => s!"forge command timed out: {detail}"
  | .decodeError err => s!"core decode error: {reprStr err}"
  | .hygieneViolation reasons => s!"outbound PR hygiene violation: {String.intercalate "; " reasons}"
  | .attestationFailed detail => s!"pre-push attestation failed: {detail}"
  | .reconciliationMismatch report =>
    s!"live PR reconciliation failed: {String.intercalate "; " report.failureReasons}"
  | .headChanged expected observed =>
    s!"PR head changed: expected {expected.value}, observed {observed.value}"
  | .ciEmptyChecksRefused sha =>
    s!"empty CI check list refused fail-closed for {sha.value} (no_ci is false)"
  | .ciChecksFailed sha names =>
    s!"CI checks failed for {sha.value}: {String.intercalate ", " names.toList}"
  | .ciReviewBotParked sha app =>
    s!"CI review bot parked for {sha.value}: {app}"
  | .ciTimedOut sha attempts detail =>
    s!"CI polling timed out for {sha.value} after {attempts} attempt(s): {detail}"
  | .pushFailed detail => s!"push failed: {detail}"
  | .processError err => s!"POSIX process error: {reprStr err}"

instance : Repr HostError where
  reprPrec e _ := s!"HostError({repr e.describe})"

end HostError

@[expose] def appendixStartMarker : String := "<!-- vandv-appendix:v1 -->"
@[expose] def appendixEndMarker : String := "<!-- /vandv-appendix:v1 -->"
@[expose] def attestationPrefix : String := "<!-- vandv-attestation:v1 "
@[expose] def attestationSuffix : String := " -->"

def containsSubstr (haystack needle : String) : Bool :=
  if needle.isEmpty then true
  else (haystack.splitOn needle).length > 1

def splitOnce (s sep : String) : Option (String × String) :=
  if sep.isEmpty then none
  else
    match s.splitOn sep with
    | first :: second :: rest => some (first, String.intercalate sep (second :: rest))
    | _ => none

def normalizeNewlines (s : String) : String :=
  let noCrLf := String.intercalate "\n" (s.splitOn "\r\n")
  String.intercalate "\n" (noCrLf.splitOn "\r")

def splitLines (s : String) : List String :=
  (normalizeNewlines s).splitOn "\n"

def stripPrefixOpt (s pre : String) : Option String :=
  if s.startsWith pre then
    some (s.dropPrefix pre).toString
  else
    none

def stripSuffixOpt (s suf : String) : Option String :=
  if s.endsWith suf then
    let chars := s.toList
    let sufLen := suf.toList.length
    some (String.ofList (chars.take (chars.length - sufLen)))
  else
    none

def trimRightNewlines (s : String) : String :=
  let cs := s.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')
  String.ofList cs.reverse

def trimLeftNewlines (s : String) : String :=
  let cs := s.toList.dropWhile (fun c => c == '\n' || c == '\r')
  String.ofList cs

structure FenceState where
  marker : Option Char := none
  width : Nat := 0
  deriving @[expose] DecidableEq, @[expose] Repr

def FenceState.isOpen (f : FenceState) : Bool :=
  f.marker.isSome

def countLeadingChar (c : Char) : List Char → Nat
  | [] => 0
  | x :: xs => if x == c then 1 + countLeadingChar c xs else 0

def updateFenceState (f : FenceState) (rawLine : String) : FenceState :=
  let chars := rawLine.toList
  let leadSpaces := countLeadingChar ' ' chars
  if leadSpaces > 3 then
    f
  else
    let rest := chars.drop leadSpaces
    match rest with
    | c :: _ =>
      if c != '`' && c != '~' then
        f
      else
        let n := countLeadingChar c rest
        if n < 3 then
          f
        else
          let tail := rest.drop n
          match f.marker with
          | none =>
            if c == '`' && tail.contains '`' then f
            else { marker := some c, width := n }
          | some openChar =>
            if c == openChar && n >= f.width && tail.all (fun ch => ch == ' ' || ch == '\t') then
              { marker := none, width := 0 }
            else
              f
    | [] => f

def renderAttestationMarker (headSha : VandVCore.CommitSha) (policyDigest : VandVCore.PolicyDigest) : String :=
  let payload : VandVCore.JsonValue :=
    .obj [("head_sha", .str headSha.value), ("policy_digest", .str policyDigest.value)]
  attestationPrefix ++ VandVCore.renderJson payload ++ attestationSuffix

def parseAttestationMarkerLine (rawLine : String) : Except HostError ParsedAttestationMarker :=
  let trimmed := VandVCore.trimStr rawLine
  match stripPrefixOpt trimmed attestationPrefix with
  | none => .error (.attestationFailed "attestation marker missing required prefix")
  | some afterPrefix =>
    match stripSuffixOpt afterPrefix attestationSuffix with
    | none => .error (.attestationFailed "attestation marker missing required closing delimiter")
    | some jsonRaw =>
      if containsSubstr jsonRaw "-->" then
        .error (.attestationFailed "attestation marker contains embedded comment terminator")
      else
        match VandVCore.parseJson jsonRaw with
        | .error err => .error (.attestationFailed s!"invalid attestation JSON: {err.format}")
        | .ok val =>
          match VandVCore.jsonObjectStrict "attestation_marker" val ["head_sha", "policy_digest"] with
          | .error err => .error (.decodeError err)
          | .ok entries =>
            match VandVCore.jsonReqString entries "head_sha" "attestation_marker.head_sha" with
            | .error err => .error (.decodeError err)
            | .ok rawSha =>
              match VandVCore.jsonReqString entries "policy_digest" "attestation_marker.policy_digest" with
              | .error err => .error (.decodeError err)
              | .ok rawDigest =>
                match VandVCore.CommitSha.parse rawSha with
                | .error err => .error (.decodeError err)
                | .ok sha =>
                  match VandVCore.PolicyDigest.parse rawDigest with
                  | .error err => .error (.decodeError err)
                  | .ok digest => .ok { headSha := sha, policyDigest := digest }

def hasReservedAppendixToken (line : String) : Bool :=
  containsSubstr (VandVCore.asciiLower line) "vandv-appendix:"

def hasReservedAttestationToken (line : String) : Bool :=
  containsSubstr (VandVCore.asciiLower line) "vandv-attestation:"

structure AppendixScan where
  fence : FenceState := {}
  state : Nat := 0
  beforeRev : List String := []
  innerRev : List String := []
  afterRev : List String := []
  error? : Option String := none
  deriving DecidableEq

def scanAppendixLine (acc : AppendixScan) (line : String) : AppendixScan :=
  if acc.error?.isSome then
    acc
  else
    let wasOpen := acc.fence.isOpen
    let nextFence := updateFenceState acc.fence line
    let inFence := wasOpen || nextFence.isOpen
    let trimmed := VandVCore.trimStr line
    if inFence then
      match acc.state with
      | 0 => { acc with fence := nextFence, beforeRev := line :: acc.beforeRev }
      | 1 => { acc with fence := nextFence, innerRev := line :: acc.innerRev }
      | _ => { acc with fence := nextFence, afterRev := line :: acc.afterRev }
    else if trimmed == appendixStartMarker then
      if acc.state == 0 then
        { acc with fence := nextFence, state := 1 }
      else
        { acc with error? := some "duplicate or nested vandv-appendix start marker" }
    else if trimmed == appendixEndMarker then
      if acc.state == 1 then
        { acc with fence := nextFence, state := 2 }
      else
        { acc with error? := some "unmatched vandv-appendix end marker" }
    else if hasReservedAppendixToken line then
      { acc with error? := some "malformed vandv-appendix marker line" }
    else if hasReservedAttestationToken line && acc.state != 1 then
      { acc with error? := some "attestation marker found outside managed vandv appendix" }
    else
      match acc.state with
      | 0 => { acc with fence := nextFence, beforeRev := line :: acc.beforeRev }
      | 1 => { acc with fence := nextFence, innerRev := line :: acc.innerRev }
      | _ => { acc with fence := nextFence, afterRev := line :: acc.afterRev }

def extractManagedAppendix (body : String) : Except HostError (Option (String × String × String)) :=
  let lines := splitLines body
  let res := lines.foldl scanAppendixLine {}
  match res.error? with
  | some msg => .error (.attestationFailed msg)
  | none =>
    match res.state with
    | 0 => .ok none
    | 1 => .error (.attestationFailed "unclosed vandv-appendix marker")
    | _ =>
      let before := String.intercalate "\n" res.beforeRev.reverse
      let inner := String.intercalate "\n" res.innerRev.reverse
      let after := String.intercalate "\n" res.afterRev.reverse
      .ok (some (before, inner, after))

def collectAttestationLines (inner : String) : List String :=
  let step (acc : FenceState × List String) (line : String) : FenceState × List String :=
    let wasOpen := acc.1.isOpen
    let nextFence := updateFenceState acc.1 line
    if wasOpen || nextFence.isOpen then
      (nextFence, acc.2)
    else if hasReservedAttestationToken line then
      (nextFence, line :: acc.2)
    else
      (nextFence, acc.2)
  (splitLines inner).foldl step ({}, []) |>.2 |>.reverse

def extractLiveAttestation (body : String) : Except HostError (Option ParsedAttestationMarker) :=
  match extractManagedAppendix body with
  | .error err => .error err
  | .ok none => .ok none
  | .ok (some (_, inner, _)) =>
    match collectAttestationLines inner with
    | [] => .ok none
    | [line] =>
      match parseAttestationMarkerLine line with
      | .error err => .error err
      | .ok parsed => .ok (some parsed)
    | _ => .error (.attestationFailed "duplicate attestation markers in vandv appendix")

def stripAttestationLinesFromAppendix (inner : String) : String :=
  let step (acc : FenceState × List String) (line : String) : FenceState × List String :=
    let wasOpen := acc.1.isOpen
    let nextFence := updateFenceState acc.1 line
    if !wasOpen && !nextFence.isOpen && hasReservedAttestationToken line then
      (nextFence, acc.2)
    else
      (nextFence, line :: acc.2)
  let kept := ((splitLines inner).foldl step ({}, [])).2.reverse
  trimRightNewlines (String.intercalate "\n" kept)

def hasUnclosedCodeFence (body : String) : Bool :=
  ((splitLines body).foldl updateFenceState {}).isOpen

def stampPrePushAttestationBody
    (existingBody : String)
    (headSha : VandVCore.CommitSha)
    (policyDigest : VandVCore.PolicyDigest) : Except HostError String :=
  if hasUnclosedCodeFence existingBody then
    .error (.attestationFailed "existing PR body contains an unclosed Markdown code fence")
  else
    let marker := renderAttestationMarker headSha policyDigest
    let candidateRes : Except HostError String :=
      match extractManagedAppendix existingBody with
      | .error err => .error err
      | .ok none =>
        let cleanExisting := trimRightNewlines (normalizeNewlines existingBody)
        let block := appendixStartMarker ++ "\n" ++ marker ++ "\n" ++ appendixEndMarker
        if cleanExisting.isEmpty then .ok block
        else .ok (cleanExisting ++ "\n\n" ++ block)
      | .ok (some (before, inner, after)) =>
        let existingMarkers := collectAttestationLines inner
        if existingMarkers.length > 1 then
          .error (.attestationFailed "duplicate attestation markers in existing vandv appendix")
        else
          let keptInner := stripAttestationLinesFromAppendix inner
          let updatedInner :=
            if keptInner.isEmpty then marker
            else keptInner ++ "\n" ++ marker
          let block := appendixStartMarker ++ "\n" ++ updatedInner ++ "\n" ++ appendixEndMarker
          let beforeClean := trimRightNewlines before
          let afterClean := trimLeftNewlines after
          let withBefore :=
            if beforeClean.isEmpty then block
            else beforeClean ++ "\n\n" ++ block
          if afterClean.isEmpty then .ok withBefore
          else .ok (withBefore ++ "\n\n" ++ afterClean)
    match candidateRes with
    | .error err => .error err
    | .ok updatedBody =>
      if hasUnclosedCodeFence updatedBody then
        .error (.attestationFailed "updated PR body contains an unclosed Markdown code fence")
      else
        match extractLiveAttestation updatedBody with
        | .error err => .error err
        | .ok none =>
          .error (.attestationFailed "stamped PR body failed attestation round-trip: marker not parseable")
        | .ok (some parsed) =>
          if parsed != { headSha := headSha, policyDigest := policyDigest } then
            .error (.attestationFailed "stamped PR body failed attestation round-trip: marker mismatch")
          else
            .ok updatedBody

def isPositiveDecimal (s : String) : Bool :=
  match s.toList with
  | [] => false
  | d :: rest =>
    ('1' <= d && d <= '9') && rest.all VandVCore.isAsciiDigit

def isValidRepoPathSegment (seg : String) : Bool :=
  !seg.isEmpty &&
  seg != "." &&
  seg != ".." &&
  seg.toList.all fun c =>
    VandVCore.isAsciiLetter c || VandVCore.isAsciiDigit c || c == '-' || c == '_' || c == '.'

def isValidOwnerRepo (prefixStr : String) : Bool :=
  match prefixStr.splitOn "/" with
  | [owner, repo] =>
    !owner.startsWith "-" &&
    !owner.endsWith "-" &&
    isValidRepoPathSegment owner &&
    isValidRepoPathSegment repo
  | _ => false

def normalizeClosingRef (repoSlug raw : String) : Except HostError String :=
  let t := VandVCore.trimStr raw
  if t.isEmpty || VandVCore.hasForbiddenControl t false || t.toList.any VandVCore.isUnicodeWhitespace ||
     t.toList.contains ',' then
    .error (.permanent none s!"invalid closing reference: {raw}")
  else
    match stripPrefixOpt t "#" with
    | some numStr =>
      if isPositiveDecimal numStr then .ok ("#" ++ numStr)
      else .error (.permanent none s!"invalid issue number in closing reference: {raw}")
    | none =>
      match splitOnce t "#" with
      | some (prefixStr, numStr) =>
        if !isValidOwnerRepo prefixStr || !isPositiveDecimal numStr then
          .error (.permanent none s!"invalid cross-repo closing reference: {raw}")
        else
          let normPrefix := VandVCore.asciiLower prefixStr
          let normRepo := VandVCore.asciiLower (VandVCore.trimStr repoSlug)
          if !normRepo.isEmpty && normPrefix == normRepo then
            .ok ("#" ++ numStr)
          else
            .ok (normPrefix ++ "#" ++ numStr)
      | none =>
        if isPositiveDecimal t then .ok ("#" ++ t)
        else .error (.permanent none s!"invalid closing reference: {raw}")

def normalizeClosingRefs (repoSlug : String) (refs : List String) : Except HostError (List String) :=
  let rec go (xs : List String) (accRev : List String) : Except HostError (List String) :=
    match xs with
    | [] => .ok accRev.reverse
    | x :: rest =>
      match normalizeClosingRef repoSlug x with
      | .error err => .error err
      | .ok norm =>
        if accRev.contains norm then go rest accRev
        else go rest (norm :: accRev)
  go refs []

def renderClosingLine (normalizedTarget : String) : String :=
  "Closes " ++ normalizedTarget ++ "."

def stripHtmlCommentsFromLine (inComment : Bool) (line : String) : Bool × String :=
  let rec go (fuel : Nat) (openComment : Bool) (rem : String) (acc : String) : Bool × String :=
    match fuel with
    | 0 => (openComment, acc)
    | fuel' + 1 =>
      if openComment then
        match splitOnce rem "-->" with
        | none => (true, acc)
        | some (_, after) => go fuel' false after acc
      else
        match splitOnce rem "<!--" with
        | none => (false, acc ++ rem)
        | some (before, after) => go fuel' true after (acc ++ before)
  go (line.length + 2) inComment line ""

def parseStandaloneClosingLine (repoSlug rawLine : String) : Option String :=
  let trimmed := VandVCore.trimStr rawLine
  let lowered := VandVCore.asciiLower trimmed
  if !lowered.startsWith "closes " then
    none
  else
    let afterKw := VandVCore.trimStr (String.ofList (trimmed.toList.drop 7))
    let candidate :=
      match stripSuffixOpt afterKw "." with
      | some s => s
      | none => afterKw
    if candidate.isEmpty || !candidate.toList.contains '#' || candidate.toList.contains ',' ||
       candidate.toList.any VandVCore.isUnicodeWhitespace then
      none
    else
      match normalizeClosingRef repoSlug candidate with
      | .ok norm => some norm
      | .error _ => none

def extractStandaloneClosingTargets (repoSlug body : String) : List String :=
  let step (acc : FenceState × Bool × List String) (line : String) : FenceState × Bool × List String :=
    let (fence, inComment, foundRev) := acc
    let wasOpen := fence.isOpen
    let nextFence := updateFenceState fence line
    if wasOpen || nextFence.isOpen then
      (nextFence, inComment, foundRev)
    else
      let (nextComment, visible) := stripHtmlCommentsFromLine inComment line
      match parseStandaloneClosingLine repoSlug visible with
      | none => (nextFence, nextComment, foundRev)
      | some target =>
        if foundRev.contains target then (nextFence, nextComment, foundRev)
        else (nextFence, nextComment, target :: foundRev)
  let (_, _, foundRev) := (splitLines body).foldl step ({}, false, [])
  foundRev.reverse

def verifyRequiredClosingRefs
    (repoSlug body : String)
    (requiredRefs : List String) : Except HostError (Bool × List String) :=
  match normalizeClosingRefs repoSlug requiredRefs with
  | .error err => .error err
  | .ok normRequired =>
    let present := extractStandaloneClosingTargets repoSlug body
    let missing := normRequired.filter (fun r => !present.contains r)
    .ok (missing.isEmpty, missing)

def verifyLivePullRequest
    (exp : ReconcileExpectation)
    (live : LivePullRequest) : Except HostError ReconciliationReport :=
  match verifyRequiredClosingRefs exp.repoSlug live.body exp.requiredClosingRefs with
  | .error err => .error err
  | .ok (closesOk, missingCloses) =>
    let stateReasons :=
      if live.state == "OPEN" then []
      else [s!"PR is not OPEN: observed state {live.state}"]
    let headOk := live.headSha == exp.expectedHeadSha
    let headReasons :=
      if headOk then []
      else [s!"stale PR head_sha: expected {exp.expectedHeadSha.value}, observed {live.headSha.value}"]
    let (attestOk, attestReasons) :=
      match extractLiveAttestation live.body with
      | .error err => (false, [err.describe])
      | .ok none => (false, ["missing vandv attestation appendix"])
      | .ok (some parsed) =>
        let shaMatch := parsed.headSha == exp.expectedHeadSha
        let digestMatch :=
          match exp.expectedPolicyDigest with
          | none => true
          | some d => parsed.policyDigest == d
        let r1 :=
          if shaMatch then []
          else [s!"attestation head_sha mismatch: expected {exp.expectedHeadSha.value}, found {parsed.headSha.value}"]
        let r2 :=
          if digestMatch then []
          else
            match exp.expectedPolicyDigest with
            | some d => [s!"attestation policy_digest mismatch: expected {d.value}, found {parsed.policyDigest.value}"]
            | none => []
        (shaMatch && digestMatch, r1 ++ r2)
    let closesReasons :=
      if closesOk then []
      else [s!"missing required closing line(s): {String.intercalate ", " (missingCloses.map renderClosingLine)}"]
    .ok
      { livePr := live
        headShaMatches := headOk
        attestationMatchesHead := attestOk
        closingRefsVerified := closesOk
        missingClosingRefs := missingCloses
        failureReasons := stateReasons ++ headReasons ++ attestReasons ++ closesReasons }

end VandVShell.Host

namespace VandVShell

structure Host where
  forge : Host.ForgeKind
  checkAvailable : IO (Except Host.HostError Unit)
  findPullRequestByBranch : VandVCore.BranchRef → IO (Except Host.HostError (Option VandVCore.ForgePRInfo))
  getLivePullRequest : VandVCore.PullRequestRef → IO (Except Host.HostError Host.LivePullRequest)
  createPullRequest : VandVCore.BranchRef → String → Host.PRContent → IO (Except Host.HostError VandVCore.ForgePRInfo)
  updatePullRequest : VandVCore.PullRequestRef → Host.PRContent → IO (Except Host.HostError VandVCore.PullRequestRef)
  pollCheckRuns : VandVCore.TrustedPolicySnapshot → VandVCore.PullRequestRef → VandVCore.CommitSha → IO (Except Host.HostError VandVCore.ForgeCIOutcome)

end VandVShell

namespace VandVShell.Host

def resolveEffectiveBaseBranch
    (policy : VandVCore.TrustedPolicySnapshot)
    (livePr : Option VandVCore.ForgePRInfo) : String :=
  VandVCore.resolveEffectiveBaseBranch policy livePr

def writePrePushAttestation
    (host : Host)
    (runId : VandVCore.RunId)
    (prRef : VandVCore.PullRequestRef)
    (proposedHead : VandVCore.CommitSha)
    (policyDigest : VandVCore.PolicyDigest) : IO (Except HostError PrePushAttestation) := do
  let live ← match ← host.getLivePullRequest prRef with
    | .ok pr => pure pr
    | .error err => return .error (.attestationFailed s!"read existing PR before attestation failed: {err.describe}")
  if live.state != "OPEN" then
    return .error (.attestationFailed s!"refusing pre-push attestation on non-open PR (state={live.state})")
  let updatedBody ← match stampPrePushAttestationBody live.body proposedHead policyDigest with
    | .ok b => pure b
    | .error err => return .error err
  match ← host.updatePullRequest prRef { title := live.title, body := updatedBody } with
  | .error err => return .error (.attestationFailed s!"update PR with pre-push attestation failed: {err.describe}")
  | .ok _ =>
    return .ok
      { runId := runId
        prRef := prRef
        proposedHead := proposedHead
        policyDigest := policyDigest }

def verifyPrePushAttestation
    (host : Host)
    (prRef : VandVCore.PullRequestRef)
    (expectedHead : VandVCore.CommitSha)
    (expectedPolicyDigest : Option VandVCore.PolicyDigest := none) :
    IO (Except HostError ParsedAttestationMarker) := do
  let live ← match ← host.getLivePullRequest prRef with
    | .ok pr => pure pr
    | .error err => return .error (.attestationFailed s!"read PR to verify pre-push attestation failed: {err.describe}")
  if live.state != "OPEN" then
    return .error (.attestationFailed s!"PR is not OPEN during pre-push attestation verification (state={live.state})")
  match extractLiveAttestation live.body with
  | .error err => return .error err
  | .ok none => return .error (.attestationFailed "pre-push attestation marker missing after write")
  | .ok (some parsed) =>
    if parsed.headSha != expectedHead then
      return .error (.attestationFailed
        s!"pre-push attestation head_sha mismatch: expected {expectedHead.value}, observed {parsed.headSha.value}")
    else
      match expectedPolicyDigest with
      | some d =>
        if parsed.policyDigest != d then
          return .error (.attestationFailed
            s!"pre-push attestation policy_digest mismatch: expected {d.value}, observed {parsed.policyDigest.value}")
        else
          return .ok parsed
      | none => return .ok parsed

def publishWithPrePushAttestation {α : Type}
    (host : Host)
    (existingPr : Option VandVCore.ForgePRInfo)
    (runId : VandVCore.RunId)
    (proposedHead : VandVCore.CommitSha)
    (policyDigest : VandVCore.PolicyDigest)
    (executePush : VandVCore.CommitSha → IO (Except HostError α))
    (persistAttestation : VandVCore.PullRequestRef → VandVCore.CommitSha → IO (Except HostError Unit) :=
      fun _ _ => pure (.ok ())) :
    IO (Except HostError (Option PrePushAttestation × α)) := do
  match existingPr with
  | none =>
    match ← executePush proposedHead with
    | .error err => return .error err
    | .ok pushed => return .ok (none, pushed)
  | some pr =>
    let att ← match ← writePrePushAttestation host runId pr.prRef proposedHead policyDigest with
      | .ok a => pure a
      | .error err => return .error err
    match ← verifyPrePushAttestation host pr.prRef proposedHead (some policyDigest) with
    | .error err => return .error err
    | .ok _ => pure ()
    match ← persistAttestation pr.prRef proposedHead with
    | .error err => return .error err
    | .ok () => pure ()
    match ← executePush proposedHead with
    | .error err => return .error err
    | .ok pushed => return .ok (some att, pushed)

def observePullRequest
    (host : Host)
    (exp : ReconcileExpectation) : IO (Except HostError ReconciliationReport) := do
  match ← host.getLivePullRequest exp.prRef with
  | .error err => return .error err
  | .ok live => return verifyLivePullRequest exp live

def reconcilePullRequest
    (host : Host)
    (exp : ReconcileExpectation) : IO (Except HostError ReconciliationReport) := do
  match ← observePullRequest host exp with
  | .error err => return .error err
  | .ok report =>
    if report.isMatch then return .ok report
    else return .error (.reconciliationMismatch report)

def awaitChecksPassedLoop
    (host : VandVShell.Host)
    (policy : VandVCore.TrustedPolicySnapshot)
    (prRef : VandVCore.PullRequestRef)
    (headSha : VandVCore.CommitSha)
    (cfg : CIPollConfig)
    (sleepMs : Nat → IO Unit)
    (nowMs : IO Nat)
    (startMs : Nat)
    (attempt : Nat)
    (remaining : Nat) : IO (Except HostError CIPollReport) := do
  match ← host.pollCheckRuns policy prRef headSha with
  | .error err => return .error err
  | .ok outcome =>
    if outcome.headSha != headSha then
      return .error (.headChanged headSha outcome.headSha)
    else
      match outcome with
      | .checksPassed sha =>
        return .ok { outcome := .checksPassed sha, attempts := attempt }
      | .noCiConfigured sha =>
        if policy.noCi then
          return .ok { outcome := .noCiConfigured sha, attempts := attempt }
        else
          return .error (.ciEmptyChecksRefused sha)
      | .emptyChecksRefused sha =>
        return .error (.ciEmptyChecksRefused sha)
      | .checksFailed sha names =>
        return .error (.ciChecksFailed sha names)
      | .reviewBotParked sha bot =>
        return .error (.ciReviewBotParked sha bot)
      | .checksPending sha =>
        match remaining with
        | 0 =>
          return .error (.ciTimedOut sha attempt
            s!"CI checks still pending after bounded {attempt} poll attempt(s)")
        | nextRem + 1 =>
          let elapsed := (← nowMs) - startMs
          if elapsed >= cfg.timeoutMs then
            return .error (.ciTimedOut sha attempt
              s!"CI checks still pending after {elapsed} ms timeout")
          else
            sleepMs cfg.pollIntervalMs
            awaitChecksPassedLoop host policy prRef headSha cfg sleepMs nowMs startMs (attempt + 1) nextRem
termination_by remaining

def awaitChecksPassed
    (host : Host)
    (policy : VandVCore.TrustedPolicySnapshot)
    (prRef : VandVCore.PullRequestRef)
    (headSha : VandVCore.CommitSha)
    (cfg : CIPollConfig := {})
    (sleepMs : Nat → IO Unit := fun ms => IO.sleep ms.toUInt32)
    (nowMs : IO Nat := IO.monoMsNow) : IO (Except HostError CIPollReport) := do
  match cfg.maxAttempts with
  | 0 => return .error (.ciTimedOut headSha 0 "bounded CI polling requires maxAttempts >= 1")
  | rem + 1 =>
    let startMs ← nowMs
    awaitChecksPassedLoop host policy prRef headSha cfg sleepMs nowMs startMs 1 rem

end VandVShell.Host
