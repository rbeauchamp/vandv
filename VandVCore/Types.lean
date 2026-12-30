module

namespace VandVCore

@[expose] public section

inductive DecodeError where
  | emptyValue (field : String)
  | tooLong (field : String) (actual : Nat) (limit : Nat)
  | controlCharacters (field : String)
  | invalidIdentifier (field : String) (detail : String)
  | defaultBranchForbidden (branch : String)
  | vacuousIntent (detail : String)
  | vacuousRationale (detail : String)
  | invalidTrackingRef (detail : String)
  | invalidCommitSha (raw : String)
  | invalidBlobPath (detail : String)
  | invalidGlobPattern (pattern : String) (detail : String)
  | forbiddenSyntheticScope (scope : String)
  | unscopedUnclassifiedSource
  | invalidDefectClass (raw : String)
  | invalidScope (detail : String)
  | emptyCollection (field : String)
  | duplicateIdentifier (field : String) (id : String)
  | noRepoOwners
  | unattendedOwnerForbidden
  | humanOnlyGovernanceRequired
  | authorFixerConflict (actor : String)
  | unauthorizedPrincipal (principal : String)
  | crossRepoAuthority (expected : String) (actual : String)
  | untrustedPolicySource
  | invalidThreshold (actual : Nat)
  | unreadablePayload (boundary : String) (detail : String)
  | nestedGateContextForbidden
  | worktreeNotClean (reason : String)
  | missingContainmentEvidence
  | schemaViolation (boundary : String) (detail : String)
  | unknownConfigKey (key : String) (detail : String)
  | verifyNoGoMissingConcreteDefect
  | verifyVerdictClaimMismatch (detail : String)
  | neutralizationRefused (detail : String)
  | rehydrationError (detail : String)
  deriving @[expose] Repr, @[expose] DecidableEq

structure NonEmptyList (α : Type) where
  head : α
  tail : List α
  deriving @[expose] Repr, @[expose] DecidableEq

namespace NonEmptyList

def singleton {α : Type} (x : α) : NonEmptyList α := ⟨x, []⟩

def toList {α : Type} (xs : NonEmptyList α) : List α := xs.head :: xs.tail

def length {α : Type} (xs : NonEmptyList α) : Nat := 1 + xs.tail.length

def map {α β : Type} (f : α → β) (xs : NonEmptyList α) : NonEmptyList β :=
  ⟨f xs.head, xs.tail.map f⟩

def all {α : Type} (p : α → Bool) (xs : NonEmptyList α) : Bool :=
  p xs.head && xs.tail.all p

def any {α : Type} (p : α → Bool) (xs : NonEmptyList α) : Bool :=
  p xs.head || xs.tail.any p

def contains {α : Type} [BEq α] (xs : NonEmptyList α) (a : α) : Bool :=
  xs.head == a || xs.tail.contains a

def ofList? {α : Type} : List α → Option (NonEmptyList α)
  | [] => none
  | x :: xs => some ⟨x, xs⟩

def appendList {α : Type} (xs : NonEmptyList α) (ys : List α) : NonEmptyList α :=
  ⟨xs.head, xs.tail ++ ys⟩

end NonEmptyList

def repoConfigFileName : String := ".vandv.yaml"
def archiveRefPrefix : String := "refs/vandv/archive/"
def recoverRefPrefix : String := "refs/vandv/recover/"
def pendingArchiveRef : String := archiveRefPrefix ++ "pending"

def maxIdentifierBytes : Nat := 256
def maxDefectScopeBytes : Nat := 128
def maxTrackingRefBytes : Nat := 512
def maxHeavyStepLimitBytes : Nat := 512
def maxDurationMs : Nat := 31536000000
def maxOwnerIntentBytes : Nat := 65536
def maxRationaleBytes : Nat := 16384
def defaultChronicChurnThreshold : Nat := 3
def defaultMaxReconcileAttempts : Nat := 3
def defaultMaxStepResumeAttempts : Nat := 3
def defaultMaxEmptyCIPollAttempts : Nat := 4
def defaultMaxCIPollAttempts : Nat := 240

def isAsciiWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.val == 0x0b || c.val == 0x0c

def isUnicodeWhitespace (c : Char) : Bool :=
  isAsciiWhitespace c ||
  c.val == 0x00A0 ||
  c.val == 0x1680 ||
  (c.val >= 0x2000 && c.val <= 0x200A) ||
  c.val == 0x2028 || c.val == 0x2029 ||
  c.val == 0x202F || c.val == 0x205F ||
  c.val == 0x3000

def trimStr (s : String) : String :=
  let cs := s.toList.dropWhile isUnicodeWhitespace
  let cs' := (cs.reverse.dropWhile isUnicodeWhitespace).reverse
  String.ofList cs'

def isControlChar (c : Char) : Bool :=
  c.val < 0x20 || c.val == 0x7f || (c.val >= 0x80 && c.val <= 0x9f)

def hasForbiddenControl (s : String) (allowNewlineTab : Bool) : Bool :=
  s.toList.any fun c =>
    if allowNewlineTab && (c == '\n' || c == '\r' || c == '\t') then false
    else isControlChar c

def isStrictToken (s : String) (maxBytes : Nat) : Bool :=
  !s.isEmpty &&
  trimStr s == s &&
  s.utf8ByteSize <= maxBytes &&
  s.toList.all fun c => !isControlChar c && !isUnicodeWhitespace c

theorem isStrictToken_nonEmpty (s : String) (maxBytes : Nat)
    (h : isStrictToken s maxBytes = true) : s.isEmpty = false := by
  unfold isStrictToken at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1

def isHexLowerDigit (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'f')

def nullCommitShaStr : String :=
  "0000000000000000000000000000000000000000"

def isValidSha40 (s : String) : Bool :=
  s.length == 40 && s != nullCommitShaStr && s.toList.all isHexLowerDigit

def isAsciiLetter (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

def isAsciiDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

def isIdeographicOrKana (c : Char) : Bool :=
  let v := c.val
  (v >= 0x3040 && v <= 0x30FF) ||
  (v >= 0x31F0 && v <= 0x31FF) ||
  (v >= 0x3400 && v <= 0x4DBF) ||
  (v >= 0x4E00 && v <= 0x9FFF) ||
  (v >= 0xAC00 && v <= 0xD7AF) ||
  (v >= 0xF900 && v <= 0xFAFF) ||
  (v >= 0x20000 && v <= 0x2EBEF)

def isUnicodeLetter (c : Char) : Bool :=
  let v := c.val
  isAsciiLetter c ||
  (v >= 0x00C0 && v <= 0x00D6) ||
  (v >= 0x00D8 && v <= 0x00F6) ||
  (v >= 0x00F8 && v <= 0x024F) ||
  (v >= 0x0370 && v <= 0x052F) ||
  (v >= 0x0531 && v <= 0x0587) ||
  (v >= 0x05D0 && v <= 0x05EA) ||
  (v >= 0x0620 && v <= 0x064A) ||
  (v >= 0x066E && v <= 0x06D3) ||
  (v >= 0x0904 && v <= 0x0DFF) ||
  (v >= 0x0E01 && v <= 0x0E3A) ||
  (v >= 0x10A0 && v <= 0x10FF) ||
  (v >= 0x1100 && v <= 0x11FF) ||
  (v >= 0x1E00 && v <= 0x1EFF) ||
  isIdeographicOrKana c

def isWordTokenChar (c : Char) : Bool :=
  isUnicodeLetter c || isAsciiDigit c || c == '/' || c == '_' || c == '-' || c == '.'

def genericFillerTokens : List String :=
  [ "a", "an", "and", "auto", "bug", "bugfix", "bugs", "change", "changes",
    "cleanup", "code", "do", "draft", "etc", "file", "files", "fix", "fixed",
    "fixes", "fixing", "for", "idk", "in", "issue", "issues", "it", "just",
    "later", "lgtm", "minor", "misc", "n/a", "na", "none", "nothing", "of",
    "ok", "okay", "on", "patch", "placeholder", "pr", "quick", "refactor",
    "small", "some", "stuff", "tbd", "temp", "test", "testing", "that", "the",
    "thing", "things", "this", "tmp", "to", "todo", "update", "updated",
    "updates", "updating", "wip", "work", "yes" ]

def trackingRefPlaceholders : List String :=
  [ "tbd", "todo", "none", "n/a", "na", "pending", "placeholder", "later",
    "unknown", "-", "..." ]

def splitWhitespaceFields (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc'.reverse
    | c :: rest =>
      if isUnicodeWhitespace c then
        let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] acc'
      else
        go rest (c :: cur) acc
  go s.toList [] []

def trimNonWordChars (s : String) : String :=
  let cs := s.toList.dropWhile (fun c => !isWordTokenChar c)
  let cs' := (cs.reverse.dropWhile (fun c => !isWordTokenChar c)).reverse
  (String.ofList cs').toLower

def isNonVacuousProse (s : String) (maxBytes : Nat) : Bool :=
  let trimmed := trimStr s
  if trimmed.isEmpty || trimmed != s || trimmed.utf8ByteSize > maxBytes || hasForbiddenControl trimmed true then
    false
  else
    let fields := splitWhitespaceFields trimmed
    let normTokens := (fields.map trimNonWordChars).filter (fun t => !t.isEmpty)
    let distinctTokens := normTokens.eraseDups
    let alphaNumCount : Nat := normTokens.foldl (fun acc tok =>
      acc + (tok.toList.filter (fun c => isUnicodeLetter c || isAsciiDigit c)).length) 0
    let ideoCount : Nat := normTokens.foldl (fun acc tok =>
      acc + (tok.toList.filter isIdeographicOrKana).length) 0
    let substantiveTokens := distinctTokens.filter fun tok =>
      let letters := (tok.toList.filter isUnicodeLetter).length
      let ideos := (tok.toList.filter isIdeographicOrKana).length
      ((ideos >= 2) || (letters >= 3)) && !genericFillerTokens.contains tok
    let tokenFloor :=
      distinctTokens.length >= 2 || ideoCount >= 6
    let lengthFloor :=
      alphaNumCount >= 8 || ideoCount >= 6
    let substanceFloor :=
      if ideoCount >= 6 then !substantiveTokens.isEmpty
      else
        substantiveTokens.length >= 2 ||
        (substantiveTokens.length >= 1 && alphaNumCount >= 10)
    tokenFloor && lengthFloor && substanceFloor

def isValidTrackingRef (s : String) : Bool :=
  isStrictToken s maxTrackingRefBytes &&
  !trackingRefPlaceholders.contains s.toLower &&
  s.toList.any (fun c => isUnicodeLetter c || isAsciiDigit c)

def isValidArchiveRef (s : String) : Bool :=
  isStrictToken s maxTrackingRefBytes &&
  s.startsWith archiveRefPrefix &&
  s.length > archiveRefPrefix.length &&
  !s.toList.contains '\\' &&
  let segs := (s.split '/').toList.map String.Slice.copy
  !segs.isEmpty && segs.all (fun seg => !seg.isEmpty && seg != "." && seg != "..")

namespace Glob

def parseCharClass (cs : List Char) : Option (Bool × List (Char × Char) × List Char) :=
  match cs with
  | [] => none
  | c0 :: rest0 =>
    let (neg, body) :=
      if c0 == '^' || c0 == '!' then (true, rest0)
      else (false, cs)
    let rec go (xs : List Char) (ranges : List (Char × Char)) (first : Bool) :
        Option (List (Char × Char) × List Char) :=
      match xs with
      | [] => none
      | ']' :: tail =>
        if first then
          go tail ((']', ']') :: ranges) false
        else
          some (ranges.reverse, tail)
      | a :: '-' :: b :: tail =>
        if b == ']' then
          some (((a, a) :: ('-', '-') :: ranges).reverse, tail)
        else if a.val <= b.val then
          go tail ((a, b) :: ranges) false
        else
          none
      | a :: tail =>
        go tail ((a, a) :: ranges) false
    match go body [] true with
    | some (ranges, after) =>
      if ranges.isEmpty then none
      else some (neg, ranges, after)
    | none => none

def charInRanges (c : Char) (ranges : List (Char × Char)) : Bool :=
  ranges.any fun (lo, hi) => lo.val <= c.val && c.val <= hi.val

def validateSegmentGlob (pat : List Char) : Bool :=
  let rec go : Nat → List Char → Bool
    | 0, _ => false
    | _ + 1, [] => true
    | _ + 1, '\\' :: _ => false
    | _ + 1, '{' :: _ => false
    | _ + 1, '}' :: _ => false
    | fuel + 1, '[' :: rest =>
      match parseCharClass rest with
      | some (_, _, tail) => go fuel tail
      | none => false
    | _ + 1, ']' :: _ => false
    | fuel + 1, c :: rest => !isControlChar c && go fuel rest
  go (pat.length + 1) pat

def validateGlobSegments (pattern : String) : List String → Except DecodeError Unit
  | [] => .ok ()
  | seg :: rest =>
    if seg == "." || seg == ".." then
      .error (.invalidGlobPattern pattern s!"relative '.' or '..' path segment is forbidden in glob pattern: {seg}")
    else if seg == "**" then
      validateGlobSegments pattern rest
    else if (seg.splitOn "**").length > 1 then
      .error (.invalidGlobPattern pattern "'**' must occupy an entire path segment")
    else if !validateSegmentGlob seg.toList then
      .error (.invalidGlobPattern pattern s!"malformed or unsupported glob segment: {seg}")
    else
      validateGlobSegments pattern rest

inductive SegToken where
  | star
  | anyChar
  | lit (c : Char)
  | charClass (neg : Bool) (ranges : List (Char × Char))

def tokenizeSegmentGlob (pat : List Char) : Option (List SegToken) :=
  let rec go : Nat → List Char → List SegToken → Option (List SegToken)
    | 0, _, _ => none
    | _ + 1, [], acc => some acc.reverse
    | fuel + 1, '*' :: rest, acc =>
      match acc with
      | .star :: _ => go fuel rest acc
      | _ => go fuel rest (.star :: acc)
    | fuel + 1, '?' :: rest, acc => go fuel rest (.anyChar :: acc)
    | fuel + 1, '[' :: rest, acc =>
      match parseCharClass rest with
      | some (neg, ranges, after) => go fuel after (.charClass neg ranges :: acc)
      | none => none
    | fuel + 1, c :: rest, acc => go fuel rest (.lit c :: acc)
  go (pat.length + 1) pat []

def matchSegToken (tok : SegToken) (c : Char) : Bool :=
  match tok with
  | .star => false
  | .anyChar => true
  | .lit pc => pc == c
  | .charClass neg ranges =>
    let hit := charInRanges c ranges
    if neg then !hit else hit

def matchWildcard {α β : Type}
    (isStar : α → Bool)
    (matchesOne : α → β → Bool)
    (pat : List α) (text : List β) : Bool :=
  let rec go (fuel : Nat) (p : List α) (t : List β)
      (saved : Option (List α × List β)) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match p, t with
      | [], [] => true
      | tok :: ps, x :: xs =>
        if isStar tok then
          go fuel' ps t (some (ps, t))
        else if matchesOne tok x then
          go fuel' ps xs saved
        else
          match saved with
          | some (sp, _ :: sts) => go fuel' sp sts (some (sp, sts))
          | _ => false
      | tok :: ps, [] =>
        if isStar tok then go fuel' ps [] saved else false
      | [], _ :: _ =>
        match saved with
        | some (sp, _ :: sts) => go fuel' sp sts (some (sp, sts))
        | _ => false
  go ((pat.length + 1) * (text.length + 1) + 1) pat text none

def matchSegmentChars (pat text : List Char) : Bool :=
  match tokenizeSegmentGlob pat with
  | none => false
  | some toks =>
    matchWildcard (fun | .star => true | _ => false) matchSegToken toks text

def collapseDoubleStars : List String → List String
  | [] => []
  | "**" :: "**" :: rest => collapseDoubleStars ("**" :: rest)
  | s :: rest => s :: collapseDoubleStars rest

def matchPathSegments (patSegs pathSegs : List String) : Bool :=
  matchWildcard
    (fun s => s == "**")
    (fun p t => matchSegmentChars p.toList t.toList)
    (collapseDoubleStars patSegs)
    pathSegs

end Glob

def validateGlobPattern (pattern : String) : Except DecodeError Unit :=
  if pattern.isEmpty || hasForbiddenControl pattern false then
    .error (.invalidGlobPattern pattern "glob pattern must be non-empty without control characters")
  else if pattern.toList.contains '\\' then
    .error (.invalidGlobPattern pattern "backslash escapes are unsupported in portable POSIX path globs")
  else
    let segs := pattern.splitOn "/"
    if segs.any String.isEmpty then
      .error (.invalidGlobPattern pattern "empty path segment in glob pattern")
    else
      Glob.validateGlobSegments pattern segs

def validateAllGlobs : List String → Except DecodeError Unit
  | [] => .ok ()
  | pat :: rest =>
    match validateGlobPattern pat with
    | .ok () => validateAllGlobs rest
    | .error err => .error err

def pathMatchesGlob (pattern path : String) : Bool :=
  match validateGlobPattern pattern with
  | .error _ => false
  | .ok () =>
    let normPath := (path.splitOn "/").filter (fun s => !s.isEmpty && s != ".")
    match normPath.reverse with
    | [] => false
    | base :: _ =>
      if !pattern.toList.contains '/' then
        if pattern == "**" then true
        else Glob.matchSegmentChars pattern.toList base.toList
      else
        Glob.matchPathSegments (pattern.splitOn "/") normPath

def isValidRepoBlobPath (s : String) : Bool :=
  isStrictToken s maxTrackingRefBytes &&
  !s.startsWith "/" &&
  !s.startsWith "http://" &&
  !s.startsWith "https://" &&
  !s.toList.contains '#' &&
  !s.toList.contains '\\' &&
  !s.toList.contains ':' &&
  let segs := s.splitOn "/"
  !segs.isEmpty && segs.all (fun seg => !seg.isEmpty && seg != "." && seg != "..")

structure RepoId where
  private mk ::
  value : String
  valid : isStrictToken value maxIdentifierBytes = true

structure ChangeSetId where
  private mk ::
  value : String
  valid : isStrictToken value maxIdentifierBytes = true

structure ChangeId where
  private mk ::
  value : String
  valid : isStrictToken value maxIdentifierBytes = true

structure RunId where
  private mk ::
  value : String
  valid : isStrictToken value maxIdentifierBytes = true

structure ActorId where
  private mk ::
  value : String
  valid : isStrictToken value maxIdentifierBytes = true

structure FindingId where
  private mk ::
  value : String
  valid : isStrictToken value maxIdentifierBytes = true

structure DefectId where
  private mk ::
  value : String
  valid : isStrictToken value maxIdentifierBytes = true

structure CommitSha where
  private mk ::
  value : String
  valid : isValidSha40 value = true

structure PullRequestRef where
  private mk ::
  value : String
  valid : isStrictToken value maxTrackingRefBytes = true

structure PolicyDigest where
  private mk ::
  value : String
  valid : isStrictToken value maxIdentifierBytes = true

structure VerifiedBlobPath where
  private mk ::
  value : String
  valid : isValidRepoBlobPath value = true

structure BranchRef where
  private mk ::
  branch : String
  defaultBranch : String
  branchValid : isStrictToken branch maxIdentifierBytes = true
  defaultValid : isStrictToken defaultBranch maxIdentifierBytes = true
  notDefault : branch ≠ defaultBranch

structure NonVacuousIntent where
  private mk ::
  text : String
  valid : isNonVacuousProse text maxOwnerIntentBytes = true

structure NonVacuousRationale where
  private mk ::
  text : String
  valid : isNonVacuousProse text maxRationaleBytes = true

structure TrackingRef where
  private mk ::
  value : String
  valid : isValidTrackingRef value = true

theorem RepoId.ext {a b : RepoId} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem ChangeSetId.ext {a b : ChangeSetId} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem ChangeId.ext {a b : ChangeId} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem RunId.ext {a b : RunId} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem ActorId.ext {a b : ActorId} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem FindingId.ext {a b : FindingId} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem DefectId.ext {a b : DefectId} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem CommitSha.ext {a b : CommitSha} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem PullRequestRef.ext {a b : PullRequestRef} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem PolicyDigest.ext {a b : PolicyDigest} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem VerifiedBlobPath.ext {a b : VerifiedBlobPath} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

theorem BranchRef.ext {a b : BranchRef} (hB : a.branch = b.branch) (hD : a.defaultBranch = b.defaultBranch) :
    a = b := by
  cases a; cases b; cases hB; cases hD; rfl

theorem NonVacuousIntent.ext {a b : NonVacuousIntent} (h : a.text = b.text) : a = b := by
  cases a; cases b; cases h; rfl

theorem NonVacuousRationale.ext {a b : NonVacuousRationale} (h : a.text = b.text) : a = b := by
  cases a; cases b; cases h; rfl

theorem TrackingRef.ext {a b : TrackingRef} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq RepoId := fun a b =>
  if h : a.value = b.value then isTrue (RepoId.ext h)
  else isFalse (fun hab => h (congrArg RepoId.value hab))

instance : DecidableEq ChangeSetId := fun a b =>
  if h : a.value = b.value then isTrue (ChangeSetId.ext h)
  else isFalse (fun hab => h (congrArg ChangeSetId.value hab))

instance : DecidableEq ChangeId := fun a b =>
  if h : a.value = b.value then isTrue (ChangeId.ext h)
  else isFalse (fun hab => h (congrArg ChangeId.value hab))

instance : DecidableEq RunId := fun a b =>
  if h : a.value = b.value then isTrue (RunId.ext h)
  else isFalse (fun hab => h (congrArg RunId.value hab))

instance : DecidableEq ActorId := fun a b =>
  if h : a.value = b.value then isTrue (ActorId.ext h)
  else isFalse (fun hab => h (congrArg ActorId.value hab))

instance : DecidableEq FindingId := fun a b =>
  if h : a.value = b.value then isTrue (FindingId.ext h)
  else isFalse (fun hab => h (congrArg FindingId.value hab))

instance : DecidableEq DefectId := fun a b =>
  if h : a.value = b.value then isTrue (DefectId.ext h)
  else isFalse (fun hab => h (congrArg DefectId.value hab))

instance : DecidableEq CommitSha := fun a b =>
  if h : a.value = b.value then isTrue (CommitSha.ext h)
  else isFalse (fun hab => h (congrArg CommitSha.value hab))

instance : DecidableEq PullRequestRef := fun a b =>
  if h : a.value = b.value then isTrue (PullRequestRef.ext h)
  else isFalse (fun hab => h (congrArg PullRequestRef.value hab))

instance : DecidableEq PolicyDigest := fun a b =>
  if h : a.value = b.value then isTrue (PolicyDigest.ext h)
  else isFalse (fun hab => h (congrArg PolicyDigest.value hab))

instance : DecidableEq VerifiedBlobPath := fun a b =>
  if h : a.value = b.value then isTrue (VerifiedBlobPath.ext h)
  else isFalse (fun hab => h (congrArg VerifiedBlobPath.value hab))

instance : DecidableEq BranchRef := fun a b =>
  if hB : a.branch = b.branch then
    if hD : a.defaultBranch = b.defaultBranch then
      isTrue (BranchRef.ext hB hD)
    else
      isFalse (fun hab => hD (congrArg BranchRef.defaultBranch hab))
  else
    isFalse (fun hab => hB (congrArg BranchRef.branch hab))

instance : DecidableEq NonVacuousIntent := fun a b =>
  if h : a.text = b.text then isTrue (NonVacuousIntent.ext h)
  else isFalse (fun hab => h (congrArg NonVacuousIntent.text hab))

instance : DecidableEq NonVacuousRationale := fun a b =>
  if h : a.text = b.text then isTrue (NonVacuousRationale.ext h)
  else isFalse (fun hab => h (congrArg NonVacuousRationale.text hab))

instance : DecidableEq TrackingRef := fun a b =>
  if h : a.value = b.value then isTrue (TrackingRef.ext h)
  else isFalse (fun hab => h (congrArg TrackingRef.value hab))

inductive EffectTag where
  | loadPolicy
  | prepareWorktree
  | prepareResweep
  | sweepRebase
  | repairCommit
  | verifyUpstreamCommit
  | preparePublishFacts
  | prePushAttest
  | pushSafety
  | publishPr
  | cleanupWorktree
  deriving @[expose] Repr, @[expose] DecidableEq

namespace EffectTag

def wireName : EffectTag → String
  | .loadPolicy => "load-policy"
  | .prepareWorktree => "prepare-worktree"
  | .prepareResweep => "prepare-resweep"
  | .sweepRebase => "sweep-rebase"
  | .repairCommit => "repair-commit"
  | .verifyUpstreamCommit => "verify-upstream-commit"
  | .preparePublishFacts => "prepare-publish-facts"
  | .prePushAttest => "pre-push-attest"
  | .pushSafety => "push-safety"
  | .publishPr => "publish-pr"
  | .cleanupWorktree => "cleanup-worktree"

def parse : String → Except DecodeError EffectTag
  | "load-policy" => .ok .loadPolicy
  | "prepare-worktree" => .ok .prepareWorktree
  | "prepare-resweep" => .ok .prepareResweep
  | "sweep-rebase" => .ok .sweepRebase
  | "repair-commit" => .ok .repairCommit
  | "verify-upstream-commit" => .ok .verifyUpstreamCommit
  | "prepare-publish-facts" => .ok .preparePublishFacts
  | "pre-push-attest" => .ok .prePushAttest
  | "push-safety" => .ok .pushSafety
  | "publish-pr" => .ok .publishPr
  | "cleanup-worktree" => .ok .cleanupWorktree
  | other => .error (.schemaViolation "effect_tag" s!"unknown effect tag: {other}")

theorem parse_wireName (tag : EffectTag) : parse tag.wireName = .ok tag := by
  cases tag <;> rfl

end EffectTag

structure IdempotencyKey where
  repo : RepoId
  runId : RunId
  seqNo : Nat
  tag : EffectTag
  deriving DecidableEq

namespace IdempotencyKey

def render (k : IdempotencyKey) : String :=
  s!"{k.repo.value}:{k.runId.value}:{k.seqNo}:{k.tag.wireName}"

instance : Repr IdempotencyKey where reprPrec k _ := s!"IdempotencyKey({repr k.render})"
instance : ToString IdempotencyKey where toString k := k.render

def derive (repo : RepoId) (runId : RunId) (seqNo : Nat) (tag : EffectTag) : IdempotencyKey :=
  ⟨repo, runId, seqNo, tag⟩

end IdempotencyKey

inductive Principal where
  | humanOwner
  | authorizedOwnerCoordinator
  | independentChecker
  | authorOrFixer
  deriving @[expose] Repr, @[expose] DecidableEq

namespace Principal

def wireName : Principal → String
  | .humanOwner => "human-owner"
  | .authorizedOwnerCoordinator => "authorized-owner-coordinator"
  | .independentChecker => "independent-checker"
  | .authorOrFixer => "author-or-fixer"

def parse : String → Except DecodeError Principal
  | "human-owner" => .ok .humanOwner
  | "authorized-owner-coordinator" => .ok .authorizedOwnerCoordinator
  | "independent-checker" => .ok .independentChecker
  | "author-or-fixer" => .ok .authorOrFixer
  | other => .error (.unauthorizedPrincipal other)

theorem parse_wireName (p : Principal) : parse p.wireName = .ok p := by
  cases p <;> rfl

end Principal

inductive ResponseOrigin where
  | explicitInteractive
  | unattendedAutomation
  deriving @[expose] Repr, @[expose] DecidableEq

structure RepoOwnership where
  repo : RepoId
  owners : NonEmptyList ActorId
  humanOnlyGovernance : Bool
  deriving DecidableEq

namespace RepoOwnership

instance : Repr RepoOwnership where
  reprPrec o _ := s!"RepoOwnership(repo={repr o.repo.value}, owners={repr (o.owners.toList.map (·.value))}, humanOnly={o.humanOnlyGovernance})"

def hasOwner (o : RepoOwnership) (actor : ActorId) : Bool :=
  o.owners.contains actor

end RepoOwnership

structure PersistedAuthorityRecord where
  repo : RepoId
  actor : ActorId
  principal : Principal
  origin : ResponseOrigin
  wasOwnerAuthority : Bool
  deriving DecidableEq

namespace PersistedAuthorityRecord

instance : Repr PersistedAuthorityRecord where
  reprPrec r _ :=
    s!"PersistedAuthorityRecord(repo={repr r.repo.value}, actor={repr r.actor.value}, principal={repr r.principal}, wasOwner={r.wasOwnerAuthority})"

end PersistedAuthorityRecord

structure OwnerAuthorityProof where
  private mk ::
  repo : RepoId
  actor : ActorId
  isHuman : Bool
  checkedAuthorsAndFixers : List ActorId
  coordinatorDistinct : isHuman = false → (checkedAuthorsAndFixers.contains actor = false)

theorem OwnerAuthorityProof.ext {a b : OwnerAuthorityProof}
    (h1 : a.repo = b.repo) (h2 : a.actor = b.actor) (h3 : a.isHuman = b.isHuman)
    (h4 : a.checkedAuthorsAndFixers = b.checkedAuthorsAndFixers) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

instance : DecidableEq OwnerAuthorityProof := fun a b =>
  if h1 : a.repo = b.repo then
    if h2 : a.actor = b.actor then
      if h3 : a.isHuman = b.isHuman then
        if h4 : a.checkedAuthorsAndFixers = b.checkedAuthorsAndFixers then
          isTrue (OwnerAuthorityProof.ext h1 h2 h3 h4)
        else isFalse (fun hab => h4 (congrArg OwnerAuthorityProof.checkedAuthorsAndFixers hab))
      else isFalse (fun hab => h3 (congrArg OwnerAuthorityProof.isHuman hab))
    else isFalse (fun hab => h2 (congrArg OwnerAuthorityProof.actor hab))
  else isFalse (fun hab => h1 (congrArg OwnerAuthorityProof.repo hab))

namespace OwnerAuthorityProof

instance : Repr OwnerAuthorityProof where
  reprPrec p _ := s!"OwnerAuthorityProof(repo={repr p.repo.value}, actor={repr p.actor.value}, isHuman={p.isHuman})"

def principal (p : OwnerAuthorityProof) : Principal :=
  if p.isHuman then .humanOwner else .authorizedOwnerCoordinator

def toAuditRecord (p : OwnerAuthorityProof) : PersistedAuthorityRecord :=
  { repo := p.repo
    actor := p.actor
    principal := p.principal
    origin := .explicitInteractive
    wasOwnerAuthority := true }

def validateForChangeAuthors (p : OwnerAuthorityProof) (repo : RepoId)
    (changeAuthorsAndFixers : List ActorId) : Except DecodeError Unit :=
  if p.repo != repo then
    .error (.crossRepoAuthority repo.value p.repo.value)
  else if !p.isHuman && changeAuthorsAndFixers.contains p.actor then
    .error (.authorFixerConflict p.actor.value)
  else
    .ok ()

def validateForEliminationCertification (p : OwnerAuthorityProof) (repo : RepoId)
    (changeAuthorsAndFixers : List ActorId) : Except DecodeError Unit :=
  if p.repo != repo then
    .error (.crossRepoAuthority repo.value p.repo.value)
  else if changeAuthorsAndFixers.contains p.actor then
    .error (.authorFixerConflict p.actor.value)
  else
    .ok ()

theorem validateForEliminationCertification_rejects_author
    (p : OwnerAuthorityProof) (repo : RepoId) (authors : List ActorId)
    (hRepo : p.repo = repo) (hAuthor : authors.contains p.actor = true) :
    p.validateForEliminationCertification repo authors = .error (.authorFixerConflict p.actor.value) := by
  unfold validateForEliminationCertification
  rw [hRepo, hAuthor]
  simp

end OwnerAuthorityProof

structure IndependentCheckerProof where
  private mk ::
  repo : RepoId
  actor : ActorId
  origin : ResponseOrigin
  checkedAuthorsAndFixers : List ActorId
  checkerDistinct : checkedAuthorsAndFixers.contains actor = false

theorem IndependentCheckerProof.ext {a b : IndependentCheckerProof}
    (h1 : a.repo = b.repo) (h2 : a.actor = b.actor) (h3 : a.origin = b.origin)
    (h4 : a.checkedAuthorsAndFixers = b.checkedAuthorsAndFixers) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

instance : DecidableEq IndependentCheckerProof := fun a b =>
  if h1 : a.repo = b.repo then
    if h2 : a.actor = b.actor then
      if h3 : a.origin = b.origin then
        if h4 : a.checkedAuthorsAndFixers = b.checkedAuthorsAndFixers then
          isTrue (IndependentCheckerProof.ext h1 h2 h3 h4)
        else isFalse (fun hab => h4 (congrArg IndependentCheckerProof.checkedAuthorsAndFixers hab))
      else isFalse (fun hab => h3 (congrArg IndependentCheckerProof.origin hab))
    else isFalse (fun hab => h2 (congrArg IndependentCheckerProof.actor hab))
  else isFalse (fun hab => h1 (congrArg IndependentCheckerProof.repo hab))

namespace IndependentCheckerProof

instance : Repr IndependentCheckerProof where
  reprPrec p _ := s!"IndependentCheckerProof(repo={repr p.repo.value}, actor={repr p.actor.value}, origin={repr p.origin})"

def toAuditRecord (p : IndependentCheckerProof) : PersistedAuthorityRecord :=
  { repo := p.repo
    actor := p.actor
    principal := .independentChecker
    origin := p.origin
    wasOwnerAuthority := false }

def validateForChangeAuthors (p : IndependentCheckerProof) (repo : RepoId)
    (changeAuthorsAndFixers : List ActorId) : Except DecodeError Unit :=
  if p.repo != repo then
    .error (.crossRepoAuthority repo.value p.repo.value)
  else if changeAuthorsAndFixers.contains p.actor then
    .error (.authorFixerConflict p.actor.value)
  else
    .ok ()

end IndependentCheckerProof

inductive AuthorityProof where
  | owner (proof : OwnerAuthorityProof)
  | independentChecker (proof : IndependentCheckerProof)
  deriving DecidableEq

namespace AuthorityProof

instance : Repr AuthorityProof where
  reprPrec
    | .owner p, _ => s!"AuthorityProof.owner({repr p})"
    | .independentChecker p, _ => s!"AuthorityProof.independentChecker({repr p})"

def asOwner? : AuthorityProof → Option OwnerAuthorityProof
  | .owner p => some p
  | .independentChecker _ => none

def repo : AuthorityProof → RepoId
  | .owner p => p.repo
  | .independentChecker p => p.repo

def actor : AuthorityProof → ActorId
  | .owner p => p.actor
  | .independentChecker p => p.actor

def toAuditRecord : AuthorityProof → PersistedAuthorityRecord
  | .owner p => p.toAuditRecord
  | .independentChecker p => p.toAuditRecord

def validateForChangeAuthors (a : AuthorityProof) (repo : RepoId)
    (changeAuthorsAndFixers : List ActorId) : Except DecodeError Unit :=
  match a with
  | .owner p => p.validateForChangeAuthors repo changeAuthorsAndFixers
  | .independentChecker p => p.validateForChangeAuthors repo changeAuthorsAndFixers

def validateForEliminationCertification (a : AuthorityProof) (repo : RepoId)
    (changeAuthorsAndFixers : List ActorId) : Except DecodeError Unit :=
  match a with
  | .owner p => p.validateForEliminationCertification repo changeAuthorsAndFixers
  | .independentChecker p => p.validateForChangeAuthors repo changeAuthorsAndFixers

end AuthorityProof

inductive DefectClass where
  | overloadedBooleanState
  | missingExhaustiveness
  | vacuousAssertion
  | unvalidatedBoundaryInput
  | adhocMultipassScanner
  | mirrorOracleTest
  | missingWriteBoundaryClear
  | uninhabitedFixture
  | concurrencyRace
  | proofHoleOrVacuousSpec
  | unsafeOrTypeEscape
  | shellOrCommandInjection
  | unpinnedOrTrustBoundaryDrift
  deriving @[expose] Repr, @[expose] DecidableEq

namespace DefectClass

def wireName : DefectClass → String
  | .overloadedBooleanState => "overloaded-boolean-state"
  | .missingExhaustiveness => "missing-exhaustiveness"
  | .vacuousAssertion => "vacuous-assertion"
  | .unvalidatedBoundaryInput => "unvalidated-boundary-input"
  | .adhocMultipassScanner => "adhoc-multipass-scanner"
  | .mirrorOracleTest => "mirror-oracle-test"
  | .missingWriteBoundaryClear => "missing-write-boundary-clear"
  | .uninhabitedFixture => "uninhabited-fixture"
  | .concurrencyRace => "concurrency-race"
  | .proofHoleOrVacuousSpec => "proof-hole-or-vacuous-spec"
  | .unsafeOrTypeEscape => "unsafe-or-type-escape"
  | .shellOrCommandInjection => "shell-or-command-injection"
  | .unpinnedOrTrustBoundaryDrift => "unpinned-or-trust-boundary-drift"

def parse : String → Except DecodeError DefectClass
  | "overloaded-boolean-state" => .ok .overloadedBooleanState
  | "missing-exhaustiveness" => .ok .missingExhaustiveness
  | "vacuous-assertion" => .ok .vacuousAssertion
  | "unvalidated-boundary-input" => .ok .unvalidatedBoundaryInput
  | "adhoc-multipass-scanner" => .ok .adhocMultipassScanner
  | "mirror-oracle-test" => .ok .mirrorOracleTest
  | "missing-write-boundary-clear" => .ok .missingWriteBoundaryClear
  | "uninhabited-fixture" => .ok .uninhabitedFixture
  | "concurrency-race" => .ok .concurrencyRace
  | "proof-hole-or-vacuous-spec" => .ok .proofHoleOrVacuousSpec
  | "unsafe-or-type-escape" => .ok .unsafeOrTypeEscape
  | "shell-or-command-injection" => .ok .shellOrCommandInjection
  | "unpinned-or-trust-boundary-drift" => .ok .unpinnedOrTrustBoundaryDrift
  | other => .error (.invalidDefectClass other)

theorem parse_wireName (cls : DefectClass) : parse cls.wireName = .ok cls := by
  cases cls <;> rfl

end DefectClass

def forbiddenSyntheticScopes : List String :=
  [ "verify/test-verdict",
    "verify/test-command",
    "verify/verify-verdict",
    "verify/verify-command",
    "verify/general",
    "verify/verdict",
    "review/general",
    "test/verdict",
    "test/command",
    "general",
    "unclassified" ]

inductive KnownRuleId where
  | goVet
  | staticcheck
  | exhaustive
  | leanNoSorry
  | leanAuditPurity
  | leanNoComments
  | regulaStandardLogical
  | shellcheck
  | hygieneBoundary
  | trustedConfigBoundary
  | protectedPathBoundary
  | neutralizationBoundary
  | pushSafetyBoundary
  | verifyClaimContract
  | reviewCoverageContract
  | docFactualAccuracy
  deriving @[expose] Repr, @[expose] DecidableEq

namespace KnownRuleId

def wireName : KnownRuleId → String
  | .goVet => "rule:go-vet"
  | .staticcheck => "rule:staticcheck"
  | .exhaustive => "rule:exhaustive"
  | .leanNoSorry => "rule:lean-no-sorry"
  | .leanAuditPurity => "rule:lean-audit-purity"
  | .leanNoComments => "rule:lean-no-comments"
  | .regulaStandardLogical => "rule:regula-standard-logical"
  | .shellcheck => "rule:shellcheck"
  | .hygieneBoundary => "rule:hygiene-boundary"
  | .trustedConfigBoundary => "rule:trusted-config-boundary"
  | .protectedPathBoundary => "rule:protected-path-boundary"
  | .neutralizationBoundary => "rule:neutralization-boundary"
  | .pushSafetyBoundary => "rule:push-safety-boundary"
  | .verifyClaimContract => "rule:verify-claim-contract"
  | .reviewCoverageContract => "rule:review-coverage-contract"
  | .docFactualAccuracy => "rule:doc-factual-accuracy"

def parse : String → Except DecodeError KnownRuleId
  | "rule:go-vet" => .ok .goVet
  | "rule:staticcheck" => .ok .staticcheck
  | "rule:exhaustive" => .ok .exhaustive
  | "rule:lean-no-sorry" => .ok .leanNoSorry
  | "rule:lean-audit-purity" => .ok .leanAuditPurity
  | "rule:lean-no-comments" => .ok .leanNoComments
  | "rule:regula-standard-logical" => .ok .regulaStandardLogical
  | "rule:shellcheck" => .ok .shellcheck
  | "rule:hygiene-boundary" => .ok .hygieneBoundary
  | "rule:trusted-config-boundary" => .ok .trustedConfigBoundary
  | "rule:protected-path-boundary" => .ok .protectedPathBoundary
  | "rule:neutralization-boundary" => .ok .neutralizationBoundary
  | "rule:push-safety-boundary" => .ok .pushSafetyBoundary
  | "rule:verify-claim-contract" => .ok .verifyClaimContract
  | "rule:review-coverage-contract" => .ok .reviewCoverageContract
  | "rule:doc-factual-accuracy" => .ok .docFactualAccuracy
  | other => .error (.invalidScope s!"unknown closed rule id: {other}")

theorem parse_wireName (r : KnownRuleId) : parse r.wireName = .ok r := by
  cases r <;> rfl

end KnownRuleId

def isValidRepoScopeSegment (seg : String) : Bool :=
  !seg.isEmpty &&
  seg != "." &&
  seg != ".." &&
  seg.toList.all fun c =>
    ('a' <= c && c <= 'z') || ('0' <= c && c <= '9') ||
    c == '-' || c == '_' || c == '.'

def canonicalizeRepoScopePath (raw : String) : Except DecodeError String :=
  let t := (trimStr raw).toLower
  if t.isEmpty then
    .error (.emptyValue "defect_scope")
  else if t.utf8ByteSize > maxDefectScopeBytes then
    .error (.tooLong "defect_scope" t.utf8ByteSize maxDefectScopeBytes)
  else if hasForbiddenControl t false then
    .error (.controlCharacters "defect_scope")
  else if t.toList.contains '\\' || t.toList.contains ':' || t.toList.contains '#' then
    .error (.invalidScope s!"forbidden character in repository scope path: {raw}")
  else
    let rec stripPrefix (s : String) (fuel : Nat) : String :=
      match fuel with
      | 0 => s
      | n + 1 =>
        if s.startsWith "./" then stripPrefix (s.dropPrefix "./").toString n
        else if s.startsWith "/" then stripPrefix (s.dropPrefix "/").toString n
        else s
    let stripped := stripPrefix t t.length
    let rawSegs := (stripped.splitOn "/").filter (fun seg => !seg.isEmpty)
    if rawSegs.isEmpty then
      .error (.invalidScope "scope contains no segments")
    else if rawSegs.any (fun seg => !isValidRepoScopeSegment seg) then
      .error (.invalidScope s!"invalid repository path segment in {raw}")
    else
      let canon := String.intercalate "/" rawSegs
      if canon.utf8ByteSize > maxDefectScopeBytes then
        .error (.tooLong "defect_scope" canon.utf8ByteSize maxDefectScopeBytes)
      else if forbiddenSyntheticScopes.contains canon then
        .error (.forbiddenSyntheticScope canon)
      else
        .ok canon

def isCanonicalRepoPathScope (s : String) : Bool :=
  !s.isEmpty &&
  s.utf8ByteSize <= maxDefectScopeBytes &&
  !hasForbiddenControl s false &&
  !s.toList.contains ':' &&
  !s.toList.contains '#' &&
  !s.toList.contains '\\' &&
  !forbiddenSyntheticScopes.contains s &&
  let segs := s.splitOn "/"
  !segs.isEmpty && segs.all isValidRepoScopeSegment

structure RepoPathScope where
  private mk ::
  value : String
  valid : isCanonicalRepoPathScope value = true

theorem RepoPathScope.ext {a b : RepoPathScope} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq RepoPathScope := fun a b =>
  if h : a.value = b.value then isTrue (RepoPathScope.ext h)
  else isFalse (fun hab => h (congrArg RepoPathScope.value hab))

inductive SpecificScope where
  | repoFile (path : RepoPathScope)
  | packageDir (dir : RepoPathScope)
  | knownRule (rule : KnownRuleId)
  deriving DecidableEq

namespace SpecificScope

instance : Repr SpecificScope where
  reprPrec
    | .repoFile p, _ => s!"SpecificScope.repoFile({repr p.value})"
    | .packageDir d, _ => s!"SpecificScope.packageDir({repr d.value})"
    | .knownRule r, _ => s!"SpecificScope.knownRule({repr r})"

def render : SpecificScope → String
  | .repoFile p => s!"file:{p.value}"
  | .packageDir d => s!"dir:{d.value}"
  | .knownRule r => r.wireName

def parseKnownRule (raw : String) : Except DecodeError SpecificScope :=
  match KnownRuleId.parse (trimStr raw).toLower with
  | .ok r => .ok (.knownRule r)
  | .error err => .error err

end SpecificScope

inductive CanonicalScope where
  | repoWide
  | specific (scope : SpecificScope)
  deriving DecidableEq

namespace CanonicalScope

instance : Repr CanonicalScope where
  reprPrec
    | .repoWide, _ => "CanonicalScope.repoWide"
    | .specific s, _ => s!"CanonicalScope.specific({repr s})"

def render : CanonicalScope → String
  | .repoWide => ""
  | .specific s => s.render

end CanonicalScope

inductive DefectSourceKey where
  | classified (defectClass : DefectClass) (scope : CanonicalScope)
  | unclassified (scope : SpecificScope)
  deriving DecidableEq

namespace DefectSourceKey

instance : Repr DefectSourceKey where
  reprPrec
    | .classified cls sc, _ => s!"DefectSourceKey.classified({repr cls}, {repr sc})"
    | .unclassified sc, _ => s!"DefectSourceKey.unclassified({repr sc})"

def defectClass? : DefectSourceKey → Option DefectClass
  | .classified cls _ => some cls
  | .unclassified _ => none

def render : DefectSourceKey → String
  | .classified cls .repoWide => cls.wireName
  | .classified cls (.specific s) => s!"{cls.wireName}@{s.render}"
  | .unclassified s => s!"unclassified@{s.render}"

end DefectSourceKey

structure DefectSource where
  repo : RepoId
  key : DefectSourceKey
  deriving DecidableEq

namespace DefectSource

instance : Repr DefectSource where
  reprPrec s _ := s!"DefectSource({repr s.repo.value}/{s.key.render})"

def render (s : DefectSource) : String :=
  s!"{s.repo.value}/{s.key.render}"

def construct (repo : RepoId) (defectClass? : Option DefectClass) (scope? : Option SpecificScope) :
    Except DecodeError DefectSource :=
  match defectClass?, scope? with
  | some cls, none => .ok ⟨repo, .classified cls .repoWide⟩
  | some cls, some sc => .ok ⟨repo, .classified cls (.specific sc)⟩
  | none, none => .error .unscopedUnclassifiedSource
  | none, some sc => .ok ⟨repo, .unclassified sc⟩

theorem construct_unscoped_unclassified_rejected (repo : RepoId) :
    construct repo none none = .error .unscopedUnclassifiedSource := rfl

end DefectSource

inductive TestsAsEvidencePolicy where
  | allow
  | forbid (listCommand : Option String) (listTimeoutSec : Option Nat)
  deriving @[expose] Repr, @[expose] DecidableEq

inductive NoSurfacePolicy where
  | park
  | proceed
  deriving @[expose] Repr, @[expose] DecidableEq

inductive OpenClaimsPolicy where
  | allow
  | park
  deriving @[expose] Repr, @[expose] DecidableEq

inductive RebaseStrategy where
  | rebase
  | merge
  deriving @[expose] Repr, @[expose] DecidableEq

structure TrustedCommands where
  prepare : Option String
  verify : Option String
  lint : Option String
  format : Option String
  deriving @[expose] Repr, @[expose] DecidableEq

structure PathInstructionRule where
  glob : String
  instructions : String
  deriving @[expose] Repr, @[expose] DecidableEq

structure NoSurfaceFastPathSpec where
  enabled : Bool
  allowPaths : List String
  requireReason : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

structure AutoFixBudgets where
  review : Nat
  verify : Nat
  lint : Nat
  document : Nat
  deriving @[expose] Repr, @[expose] DecidableEq

structure HeavyStepSpec where
  stepName : String
  estimatedMemMiB : Nat
  limit : Option String := none
  timeoutMs : Option Nat := none
  deriving @[expose] Repr, @[expose] DecidableEq

structure ShellResourceHints where
  heavySteps : List HeavyStepSpec
  deriving @[expose] Repr, @[expose] DecidableEq

structure TrustedPolicySnapshot where
  private mk ::
  repo : RepoId
  trustedDefaultBranch : String
  trustedCommitSha : CommitSha
  digest : PolicyDigest
  allowRepoCommands : Bool
  commands : TrustedCommands
  testsAsEvidence : TestsAsEvidencePolicy
  noSurface : NoSurfacePolicy
  noSurfaceFastPath : NoSurfaceFastPathSpec
  openClaims : OpenClaimsPolicy
  allowApproveOverFailure : Bool
  reviewMaxFixRounds : Nat
  reviewMaxFixRoundsValid : reviewMaxFixRounds >= 1
  verifyMaxFixRounds : Nat
  verifyMaxFixRoundsValid : verifyMaxFixRounds >= 1
  ignorePatterns : List String
  pathInstructions : List PathInstructionRule
  lintCoveredByVerify : Bool
  prTemplatePath : Option String
  prBaseBranchOverride : Option String
  prPublishIntent : Bool
  prMinimalAppendix : Bool
  protectedPaths : List String
  noCi : Bool
  disableProjectSettings : Bool
  rebaseStrategy : RebaseStrategy
  autoFixBudgets : AutoFixBudgets
  chronicChurnThreshold : Nat
  thresholdValid : chronicChurnThreshold >= 2

inductive WorktreeCleanliness where
  | clean
  | inProgressGitOp
  | dirtyUncommitted
  | untrackedFiles
  | assumeUnchangedOrSkipWorktree
  | dirtySubmodule
  | unreadableStatus
  deriving @[expose] Repr, @[expose] DecidableEq

inductive BranchRelation where
  | equal
  | behind
  | ahead
  | diverged
  | unknown
  deriving @[expose] Repr, @[expose] DecidableEq

inductive WorktreeCustodyState where
  | userOwned (localHead : CommitSha)
  | pipelineOwned (worktreeId : String) (submittedHead : CommitSha) (currentHead : CommitSha)
      (cleanliness : WorktreeCleanliness)
  | pushInProgress (worktreeId : String) (proposedHead : CommitSha) (archiveRef : String)
      (prePushAttested : Bool)
  | custodyReturned (returnedHead : CommitSha) (archiveRef : Option String)
  | strandedRecoverable (worktreeId : String) (pipelineHead : CommitSha) (archiveRef : String) (relation : BranchRelation)
  deriving DecidableEq

inductive ContainmentEvidence where
  | ancestorOfTarget
  | identicalTreePreserved
  | exactSubmittedOrLastPushedHead
  deriving @[expose] Repr, @[expose] DecidableEq

inductive PreEntryContainmentReason where
  | noRemoteBranch
  | exactMatch
  | remoteAncestorOfSubmitted
  | remoteAncestorOfDefaultBase
  | identicalTree
  deriving @[expose] Repr, @[expose] DecidableEq

inductive PreEntryContainmentVerdict where
  | contained (reason : PreEntryContainmentReason)
  | diverged (submittedHead : CommitSha) (remoteHead : CommitSha)
  deriving DecidableEq

structure PrePushSafetyPlan where
  private mk ::
  proposedHead : CommitSha
  expectedRemoteHead : Option CommitSha
  containment : ContainmentEvidence
  archiveRef : String
  archiveValid : isValidArchiveRef archiveRef = true
  cleanliness : WorktreeCleanliness
  isClean : cleanliness = .clean

theorem PrePushSafetyPlan.ext {a b : PrePushSafetyPlan}
    (h1 : a.proposedHead = b.proposedHead)
    (h2 : a.expectedRemoteHead = b.expectedRemoteHead)
    (h3 : a.containment = b.containment)
    (h4 : a.archiveRef = b.archiveRef)
    (h5 : a.cleanliness = b.cleanliness) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; rfl

instance : DecidableEq PrePushSafetyPlan := fun a b =>
  if h1 : a.proposedHead = b.proposedHead then
    if h2 : a.expectedRemoteHead = b.expectedRemoteHead then
      if h3 : a.containment = b.containment then
        if h4 : a.archiveRef = b.archiveRef then
          if h5 : a.cleanliness = b.cleanliness then
            isTrue (PrePushSafetyPlan.ext h1 h2 h3 h4 h5)
          else isFalse (fun hab => h5 (congrArg PrePushSafetyPlan.cleanliness hab))
        else isFalse (fun hab => h4 (congrArg PrePushSafetyPlan.archiveRef hab))
      else isFalse (fun hab => h3 (congrArg PrePushSafetyPlan.containment hab))
    else isFalse (fun hab => h2 (congrArg PrePushSafetyPlan.expectedRemoteHead hab))
  else isFalse (fun hab => h1 (congrArg PrePushSafetyPlan.proposedHead hab))

structure PushSafetyWitness where
  private mk ::
  plan : PrePushSafetyPlan
  existingPr : Option PullRequestRef
  prePushAttested : Bool
  attestationOk : existingPr.isSome = true → prePushAttested = true

theorem PushSafetyWitness.ext {a b : PushSafetyWitness}
    (h1 : a.plan = b.plan)
    (h2 : a.existingPr = b.existingPr)
    (h3 : a.prePushAttested = b.prePushAttested) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

instance : DecidableEq PushSafetyWitness := fun a b =>
  if h1 : a.plan = b.plan then
    if h2 : a.existingPr = b.existingPr then
      if h3 : a.prePushAttested = b.prePushAttested then
        isTrue (PushSafetyWitness.ext h1 h2 h3)
      else isFalse (fun hab => h3 (congrArg PushSafetyWitness.prePushAttested hab))
    else isFalse (fun hab => h2 (congrArg PushSafetyWitness.existingPr hab))
  else isFalse (fun hab => h1 (congrArg PushSafetyWitness.plan hab))

namespace RepoId
instance : Repr RepoId where reprPrec r _ := s!"RepoId({repr r.value})"
instance : ToString RepoId where toString r := r.value
instance : Ord RepoId where compare a b := compare a.value b.value
end RepoId

namespace ChangeSetId
instance : Repr ChangeSetId where reprPrec c _ := s!"ChangeSetId({repr c.value})"
instance : ToString ChangeSetId where toString c := c.value
instance : Ord ChangeSetId where compare a b := compare a.value b.value
end ChangeSetId

namespace ChangeId
instance : Repr ChangeId where reprPrec c _ := s!"ChangeId({repr c.value})"
instance : ToString ChangeId where toString c := c.value
instance : Ord ChangeId where compare a b := compare a.value b.value
end ChangeId

namespace RunId
instance : Repr RunId where reprPrec r _ := s!"RunId({repr r.value})"
instance : ToString RunId where toString r := r.value
instance : Ord RunId where compare a b := compare a.value b.value
end RunId

namespace ActorId
instance : Repr ActorId where reprPrec a _ := s!"ActorId({repr a.value})"
instance : ToString ActorId where toString a := a.value
instance : Ord ActorId where compare a b := compare a.value b.value
end ActorId

namespace FindingId
instance : Repr FindingId where reprPrec f _ := s!"FindingId({repr f.value})"
instance : ToString FindingId where toString f := f.value
end FindingId

namespace DefectId
instance : Repr DefectId where reprPrec d _ := s!"DefectId({repr d.value})"
instance : ToString DefectId where toString d := d.value
instance : Ord DefectId where compare a b := compare a.value b.value
end DefectId

namespace CommitSha
instance : Repr CommitSha where reprPrec s _ := s!"CommitSha({repr s.value})"
instance : ToString CommitSha where toString s := s.value
end CommitSha

namespace PullRequestRef
instance : Repr PullRequestRef where reprPrec p _ := s!"PullRequestRef({repr p.value})"
instance : ToString PullRequestRef where toString p := p.value
end PullRequestRef

namespace PolicyDigest
instance : Repr PolicyDigest where reprPrec d _ := s!"PolicyDigest({repr d.value})"
instance : ToString PolicyDigest where toString d := d.value
end PolicyDigest

namespace VerifiedBlobPath
instance : Repr VerifiedBlobPath where reprPrec p _ := s!"VerifiedBlobPath({repr p.value})"
instance : ToString VerifiedBlobPath where toString p := p.value
end VerifiedBlobPath

namespace BranchRef
instance : Repr BranchRef where
  reprPrec b _ := s!"BranchRef(branch={repr b.branch}, default={repr b.defaultBranch})"

def stripHeadsPrefix (s : String) : String :=
  let pfx := "refs/heads/".toList
  if s.toList.take pfx.length == pfx then
    String.ofList (s.toList.drop pfx.length)
  else
    s
end BranchRef

namespace NonVacuousIntent
instance : Repr NonVacuousIntent where reprPrec i _ := s!"NonVacuousIntent({repr i.text})"
instance : ToString NonVacuousIntent where toString i := i.text
end NonVacuousIntent

namespace NonVacuousRationale
instance : Repr NonVacuousRationale where reprPrec r _ := s!"NonVacuousRationale({repr r.text})"
instance : ToString NonVacuousRationale where toString r := r.text
end NonVacuousRationale

namespace TrackingRef
instance : Repr TrackingRef where reprPrec t _ := s!"TrackingRef({repr t.value})"
instance : ToString TrackingRef where toString t := t.value
end TrackingRef

namespace RepoPathScope
instance : Repr RepoPathScope where reprPrec s _ := s!"RepoPathScope({repr s.value})"
instance : ToString RepoPathScope where toString s := s.value
end RepoPathScope

namespace TrustedPolicySnapshot
instance : Repr TrustedPolicySnapshot where
  reprPrec p _ :=
    s!"TrustedPolicySnapshot(repo={repr p.repo}, sha={repr p.trustedCommitSha}, digest={repr p.digest}, noCi={p.noCi})"
end TrustedPolicySnapshot

namespace WorktreeCustodyState
instance : Repr WorktreeCustodyState where
  reprPrec
    | .userOwned h, _ => s!"WorktreeCustodyState.userOwned({repr h})"
    | .pipelineOwned id sub cur cl, _ =>
      s!"WorktreeCustodyState.pipelineOwned({repr id}, {repr sub}, {repr cur}, {repr cl})"
    | .pushInProgress id head arch att, _ =>
      s!"WorktreeCustodyState.pushInProgress({repr id}, {repr head}, {repr arch}, {att})"
    | .custodyReturned h arch, _ =>
      s!"WorktreeCustodyState.custodyReturned({repr h}, {repr arch})"
    | .strandedRecoverable id h arch rel, _ =>
      s!"WorktreeCustodyState.strandedRecoverable({repr id}, {repr h}, {repr arch}, {repr rel})"
end WorktreeCustodyState

namespace PrePushSafetyPlan
instance : Repr PrePushSafetyPlan where
  reprPrec p _ :=
    s!"PrePushSafetyPlan(head={repr p.proposedHead}, containment={repr p.containment}, archive={repr p.archiveRef})"
end PrePushSafetyPlan

namespace PreEntryContainmentVerdict
instance : Repr PreEntryContainmentVerdict where
  reprPrec
    | .contained reason, _ => s!"PreEntryContainmentVerdict.contained({repr reason})"
    | .diverged sub rem, _ => s!"PreEntryContainmentVerdict.diverged(submitted={repr sub}, remote={repr rem})"
end PreEntryContainmentVerdict

namespace PushSafetyWitness
instance : Repr PushSafetyWitness where
  reprPrec w _ :=
    s!"PushSafetyWitness(head={repr w.plan.proposedHead}, containment={repr w.plan.containment}, archive={repr w.plan.archiveRef})"

def proposedHead (w : PushSafetyWitness) : CommitSha := w.plan.proposedHead
def expectedRemoteHead (w : PushSafetyWitness) : Option CommitSha := w.plan.expectedRemoteHead
def containment (w : PushSafetyWitness) : ContainmentEvidence := w.plan.containment
def archiveRef (w : PushSafetyWitness) : String := w.plan.archiveRef
end PushSafetyWitness

end

public section

deriving instance DecidableEq for TrustedPolicySnapshot

namespace RepoId

def parse (raw : String) : Except DecodeError RepoId :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "repo_id")
  else if h : isStrictToken t maxIdentifierBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "repo_id" "contains control/whitespace or exceeds byte cap")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxIdentifierBytes = true) :
    ∃ r, parse raw = .ok r ∧ r.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

theorem parse_ok_value (raw : String) (r : RepoId) (hOk : parse raw = .ok r) :
    r.value = trimStr raw := by
  unfold parse at hOk
  dsimp only at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk; rfl
    · cases hOk

end RepoId

namespace ChangeSetId

def parse (raw : String) : Except DecodeError ChangeSetId :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "changeset_id")
  else if h : isStrictToken t maxIdentifierBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "changeset_id" "contains control/whitespace or exceeds byte cap")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxIdentifierBytes = true) :
    ∃ c, parse raw = .ok c ∧ c.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end ChangeSetId

namespace ChangeId

def parse (raw : String) : Except DecodeError ChangeId :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "change_id")
  else if h : isStrictToken t maxIdentifierBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "change_id" "contains control/whitespace or exceeds byte cap")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxIdentifierBytes = true) :
    ∃ c, parse raw = .ok c ∧ c.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end ChangeId

namespace RunId

def parse (raw : String) : Except DecodeError RunId :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "run_id")
  else if h : isStrictToken t maxIdentifierBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "run_id" "contains control/whitespace or exceeds byte cap")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxIdentifierBytes = true) :
    ∃ r, parse raw = .ok r ∧ r.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end RunId

namespace ActorId

def parse (raw : String) : Except DecodeError ActorId :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "actor_id")
  else if h : isStrictToken t maxIdentifierBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "actor_id" "contains control/whitespace or exceeds byte cap")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxIdentifierBytes = true) :
    ∃ a, parse raw = .ok a ∧ a.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end ActorId

namespace FindingId

def parse (raw : String) : Except DecodeError FindingId :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "finding_id")
  else if h : isStrictToken t maxIdentifierBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "finding_id" "contains control/whitespace or exceeds byte cap")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxIdentifierBytes = true) :
    ∃ f, parse raw = .ok f ∧ f.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end FindingId

namespace DefectId

def parse (raw : String) : Except DecodeError DefectId :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "defect_id")
  else if h : isStrictToken t maxIdentifierBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "defect_id" "contains control/whitespace or exceeds byte cap")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxIdentifierBytes = true) :
    ∃ d, parse raw = .ok d ∧ d.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end DefectId

namespace CommitSha

def parse (raw : String) : Except DecodeError CommitSha :=
  let t := (trimStr raw).toLower
  if h : isValidSha40 t = true then .ok ⟨t, h⟩
  else .error (.invalidCommitSha raw)

theorem parse_ok_of_valid (raw : String)
    (h : isValidSha40 (trimStr raw).toLower = true) :
    ∃ s, parse raw = .ok s ∧ s.value = (trimStr raw).toLower := by
  refine ⟨⟨(trimStr raw).toLower, h⟩, ?_, rfl⟩
  unfold parse
  simp only [h, ↓reduceDIte]

theorem ne_null (s : CommitSha) : s.value ≠ nullCommitShaStr := by
  intro hEq
  have hVal := s.valid
  unfold isValidSha40 at hVal
  rw [hEq] at hVal
  simp at hVal

end CommitSha

namespace PullRequestRef

def parse (raw : String) : Except DecodeError PullRequestRef :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "pull_request_ref")
  else if h : isStrictToken t maxTrackingRefBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "pull_request_ref" "contains control/whitespace or exceeds byte cap")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxTrackingRefBytes = true) :
    ∃ p, parse raw = .ok p ∧ p.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end PullRequestRef

namespace IdempotencyKey

def decode (rawRepo rawRunId : String) (seqNo : Nat) (rawTag : String) :
    Except DecodeError IdempotencyKey :=
  match RepoId.parse rawRepo with
  | .error err => .error err
  | .ok repo =>
    match RunId.parse rawRunId with
    | .error err => .error err
    | .ok runId =>
      match EffectTag.parse (trimStr rawTag) with
      | .error err => .error err
      | .ok tag => .ok ⟨repo, runId, seqNo, tag⟩

end IdempotencyKey

namespace PolicyDigest

def parse (raw : String) : Except DecodeError PolicyDigest :=
  let t := trimStr raw
  if t.isEmpty then .error (.emptyValue "policy_digest")
  else if h : isStrictToken t maxIdentifierBytes = true then .ok ⟨t, h⟩
  else .error (.invalidIdentifier "policy_digest" "invalid policy digest")

theorem parse_ok_of_valid (raw : String)
    (h : isStrictToken (trimStr raw) maxIdentifierBytes = true) :
    ∃ d, parse raw = .ok d ∧ d.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [isStrictToken_nonEmpty _ _ h, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end PolicyDigest

namespace VerifiedBlobPath

def parse (raw : String) (blobExistsAtHead : Bool) : Except DecodeError VerifiedBlobPath :=
  if !blobExistsAtHead then
    .error (.invalidBlobPath s!"blob path does not exist at tested head: {raw}")
  else
    let t := trimStr raw
    if h : isValidRepoBlobPath t = true then .ok ⟨t, h⟩
    else .error (.invalidBlobPath s!"invalid repo blob path: {raw}")

theorem parse_ok_of_valid (raw : String)
    (h : isValidRepoBlobPath (trimStr raw) = true) :
    ∃ p, parse raw true = .ok p ∧ p.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

end VerifiedBlobPath

namespace BranchRef

def parse (rawBranch rawDefault : String) : Except DecodeError BranchRef :=
  let b := stripHeadsPrefix (trimStr rawBranch)
  let d := stripHeadsPrefix (trimStr rawDefault)
  if hb : isStrictToken b maxIdentifierBytes = true then
    if hd : isStrictToken d maxIdentifierBytes = true then
      if hne : b ≠ d then
        .ok ⟨b, d, hb, hd, hne⟩
      else
        .error (.defaultBranchForbidden b)
    else
      .error (.invalidIdentifier "default_branch" "invalid default branch name")
  else
    .error (.invalidIdentifier "branch" "invalid branch name")

theorem parse_ok_of_valid (rawBranch rawDefault : String)
    (hb : isStrictToken (stripHeadsPrefix (trimStr rawBranch)) maxIdentifierBytes = true)
    (hd : isStrictToken (stripHeadsPrefix (trimStr rawDefault)) maxIdentifierBytes = true)
    (hne : stripHeadsPrefix (trimStr rawBranch) ≠ stripHeadsPrefix (trimStr rawDefault)) :
    ∃ br, parse rawBranch rawDefault = .ok br ∧
      br.branch = stripHeadsPrefix (trimStr rawBranch) ∧
      br.defaultBranch = stripHeadsPrefix (trimStr rawDefault) := by
  refine ⟨⟨stripHeadsPrefix (trimStr rawBranch), stripHeadsPrefix (trimStr rawDefault), hb, hd, hne⟩, ?_, rfl, rfl⟩
  unfold parse
  simp only [hb, hd, ↓reduceDIte]
  exact dite_eq_left hne

theorem branch_ne_default (b : BranchRef) : b.branch ≠ b.defaultBranch :=
  b.notDefault

theorem parse_same_branch_rejected (raw : String)
    (hTok : isStrictToken (stripHeadsPrefix (trimStr raw)) maxIdentifierBytes = true) :
    parse raw raw = .error (.defaultBranchForbidden (stripHeadsPrefix (trimStr raw))) := by
  unfold parse
  simp [hTok]

end BranchRef

namespace NonVacuousIntent

def parse (raw : String) : Except DecodeError NonVacuousIntent :=
  if raw.utf8ByteSize > maxOwnerIntentBytes then
    .error (.tooLong "intent" raw.utf8ByteSize maxOwnerIntentBytes)
  else
    let t := trimStr raw
    if h : isNonVacuousProse t maxOwnerIntentBytes = true then .ok ⟨t, h⟩
    else .error (.vacuousIntent "intent must be non-empty, non-placeholder prose with >=2 distinct words, >=8 alphanumerics (or >=6 ideographic chars), and substantive non-filler terms")

theorem parse_ok_of_valid (raw : String)
    (hSize : ¬ raw.utf8ByteSize > maxOwnerIntentBytes)
    (hValid : isNonVacuousProse (trimStr raw) maxOwnerIntentBytes = true) :
    ∃ i, parse raw = .ok i ∧ i.text = trimStr raw := by
  refine ⟨⟨trimStr raw, hValid⟩, ?_, rfl⟩
  unfold parse
  simp only [hSize, ↓reduceIte, hValid, ↓reduceDIte]

end NonVacuousIntent

namespace NonVacuousRationale

def parse (raw : String) : Except DecodeError NonVacuousRationale :=
  if raw.utf8ByteSize > maxRationaleBytes then
    .error (.tooLong "rationale" raw.utf8ByteSize maxRationaleBytes)
  else
    let t := trimStr raw
    if h : isNonVacuousProse t maxRationaleBytes = true then .ok ⟨t, h⟩
    else .error (.vacuousRationale "rationale must be non-empty, non-placeholder prose with >=2 distinct words, >=8 alphanumerics (or >=6 ideographic chars), and substantive non-filler terms")

theorem parse_ok_of_valid (raw : String)
    (hSize : ¬ raw.utf8ByteSize > maxRationaleBytes)
    (hValid : isNonVacuousProse (trimStr raw) maxRationaleBytes = true) :
    ∃ r, parse raw = .ok r ∧ r.text = trimStr raw := by
  refine ⟨⟨trimStr raw, hValid⟩, ?_, rfl⟩
  unfold parse
  simp only [hSize, ↓reduceIte, hValid, ↓reduceDIte]

end NonVacuousRationale

namespace TrackingRef

def parse (raw : String) : Except DecodeError TrackingRef :=
  let t := trimStr raw
  if h : isValidTrackingRef t = true then .ok ⟨t, h⟩
  else .error (.invalidTrackingRef s!"tracking_ref must be a non-empty, non-placeholder token: {raw}")

theorem parse_ok_of_valid (raw : String)
    (h : isValidTrackingRef (trimStr raw) = true) :
    ∃ tr, parse raw = .ok tr ∧ tr.value = trimStr raw := by
  refine ⟨⟨trimStr raw, h⟩, ?_, rfl⟩
  unfold parse
  simp only [h, ↓reduceDIte]

end TrackingRef

namespace AuthorityProof

def mintOwner
    (ownership : RepoOwnership)
    (actor : ActorId)
    (principal : Principal)
    (origin : ResponseOrigin)
    (changeAuthorsAndFixers : List ActorId) : Except DecodeError OwnerAuthorityProof :=
  match origin with
  | .unattendedAutomation => .error .unattendedOwnerForbidden
  | .explicitInteractive =>
    if !ownership.hasOwner actor then
      .error (.unauthorizedPrincipal actor.value)
    else
      match principal with
      | .humanOwner =>
        .ok ⟨ownership.repo, actor, true, changeAuthorsAndFixers, fun h => by cases h⟩
      | .authorizedOwnerCoordinator =>
        if ownership.humanOnlyGovernance then
          .error .humanOnlyGovernanceRequired
        else if h : changeAuthorsAndFixers.contains actor = false then
          .ok ⟨ownership.repo, actor, false, changeAuthorsAndFixers, fun _ => h⟩
        else
          .error (.authorFixerConflict actor.value)
      | .independentChecker | .authorOrFixer =>
        .error (.unauthorizedPrincipal principal.wireName)

def mintIndependentChecker
    (repo : RepoId)
    (actor : ActorId)
    (principal : Principal)
    (origin : ResponseOrigin)
    (changeAuthorsAndFixers : List ActorId) : Except DecodeError IndependentCheckerProof :=
  match principal with
  | .independentChecker =>
    if h : changeAuthorsAndFixers.contains actor = false then
      .ok ⟨repo, actor, origin, changeAuthorsAndFixers, h⟩
    else
      .error (.authorFixerConflict actor.value)
  | other => .error (.unauthorizedPrincipal other.wireName)

theorem mintOwner_unattended_rejected
    (ownership : RepoOwnership) (actor : ActorId) (principal : Principal)
    (authors : List ActorId) :
    mintOwner ownership actor principal .unattendedAutomation authors =
      .error .unattendedOwnerForbidden := by
  unfold mintOwner
  rfl

theorem mintOwner_nonOwner_rejected
    (ownership : RepoOwnership) (actor : ActorId) (principal : Principal)
    (authors : List ActorId) (hNotOwner : ownership.hasOwner actor = false) :
    mintOwner ownership actor principal .explicitInteractive authors =
      .error (.unauthorizedPrincipal actor.value) := by
  unfold mintOwner
  simp [hNotOwner]

theorem mintOwner_humanOnly_rejected
    (ownership : RepoOwnership) (actor : ActorId) (authors : List ActorId)
    (hOwner : ownership.hasOwner actor = true)
    (hHumanOnly : ownership.humanOnlyGovernance = true) :
    mintOwner ownership actor .authorizedOwnerCoordinator .explicitInteractive authors =
      .error .humanOnlyGovernanceRequired := by
  unfold mintOwner
  simp [hOwner, hHumanOnly]

theorem mintOwner_coordinator_conflict_rejected
    (ownership : RepoOwnership) (actor : ActorId) (authors : List ActorId)
    (hOwner : ownership.hasOwner actor = true)
    (hHumanOnly : ownership.humanOnlyGovernance = false)
    (hConflict : authors.contains actor = true) :
    mintOwner ownership actor .authorizedOwnerCoordinator .explicitInteractive authors =
      .error (.authorFixerConflict actor.value) := by
  unfold mintOwner
  simp only [hOwner, hHumanOnly, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hConflict,
    Bool.true_eq_false, ↓reduceDIte]

theorem mintOwner_ok_fields
    (ownership : RepoOwnership) (actor : ActorId) (principal : Principal)
    (origin : ResponseOrigin) (authors : List ActorId) (proof : OwnerAuthorityProof)
    (hOk : mintOwner ownership actor principal origin authors = .ok proof) :
    origin = .explicitInteractive ∧
    proof.repo = ownership.repo ∧
    proof.actor = actor ∧
    ownership.hasOwner actor = true ∧
    (principal = .humanOwner ∨ principal = .authorizedOwnerCoordinator) := by
  unfold mintOwner at hOk
  cases origin with
  | unattendedAutomation => cases hOk
  | explicitInteractive =>
    cases hMem : ownership.hasOwner actor with
    | false =>
      simp [hMem] at hOk
    | true =>
      cases principal with
      | humanOwner =>
        simp [hMem] at hOk
        cases hOk
        exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      | authorizedOwnerCoordinator =>
        cases hGov : ownership.humanOnlyGovernance with
        | true =>
          simp [hMem, hGov] at hOk
        | false =>
          cases hC : authors.contains actor with
          | false =>
            rw [hMem, hGov] at hOk
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hC, ↓reduceDIte] at hOk
            cases hOk
            exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
          | true =>
            rw [hMem, hGov] at hOk
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hC, Bool.true_eq_false, ↓reduceDIte] at hOk
            cases hOk
      | independentChecker =>
        simp [hMem] at hOk
      | authorOrFixer =>
        simp [hMem] at hOk

theorem mintIndependentChecker_conflict_rejected
    (repo : RepoId) (actor : ActorId) (origin : ResponseOrigin) (authors : List ActorId)
    (hConflict : authors.contains actor = true) :
    mintIndependentChecker repo actor .independentChecker origin authors =
      .error (.authorFixerConflict actor.value) := by
  unfold mintIndependentChecker
  simp only [hConflict, Bool.true_eq_false, ↓reduceDIte]

theorem mintIndependentChecker_ok_fields
    (repo : RepoId) (actor : ActorId) (principal : Principal)
    (origin : ResponseOrigin) (authors : List ActorId) (proof : IndependentCheckerProof)
    (hOk : mintIndependentChecker repo actor principal origin authors = .ok proof) :
    principal = .independentChecker ∧
    proof.repo = repo ∧
    proof.actor = actor ∧
    proof.origin = origin ∧
    authors.contains actor = false := by
  unfold mintIndependentChecker at hOk
  cases principal with
  | independentChecker =>
    cases hC : authors.contains actor with
    | false =>
      simp only [hC, ↓reduceDIte] at hOk
      cases hOk
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [hC, Bool.true_eq_false, ↓reduceDIte] at hOk
      cases hOk
  | humanOwner => cases hOk
  | authorizedOwnerCoordinator => cases hOk
  | authorOrFixer => cases hOk

theorem mintOwner_human_ok
    (ownership : RepoOwnership) (actor : ActorId) (authors : List ActorId)
    (hOwner : ownership.hasOwner actor = true) :
    ∃ p, mintOwner ownership actor .humanOwner .explicitInteractive authors = .ok p ∧
      p.repo = ownership.repo ∧ p.actor = actor ∧ p.isHuman = true := by
  refine ⟨⟨ownership.repo, actor, true, authors, fun h => by cases h⟩, ?_, rfl, rfl, rfl⟩
  unfold mintOwner
  simp only [hOwner, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem mintOwner_coordinator_ok
    (ownership : RepoOwnership) (actor : ActorId) (authors : List ActorId)
    (hOwner : ownership.hasOwner actor = true)
    (hHumanOnly : ownership.humanOnlyGovernance = false)
    (hDistinct : authors.contains actor = false) :
    ∃ p, mintOwner ownership actor .authorizedOwnerCoordinator .explicitInteractive authors = .ok p ∧
      p.repo = ownership.repo ∧ p.actor = actor ∧ p.isHuman = false := by
  refine ⟨⟨ownership.repo, actor, false, authors, fun _ => hDistinct⟩, ?_, rfl, rfl, rfl⟩
  unfold mintOwner
  simp only [hOwner, hHumanOnly, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDistinct, ↓reduceDIte]

theorem mintIndependentChecker_ok
    (repo : RepoId) (actor : ActorId) (origin : ResponseOrigin) (authors : List ActorId)
    (hDistinct : authors.contains actor = false) :
    ∃ p, mintIndependentChecker repo actor .independentChecker origin authors = .ok p ∧
      p.repo = repo ∧ p.actor = actor ∧ p.origin = origin := by
  refine ⟨⟨repo, actor, origin, authors, hDistinct⟩, ?_, rfl, rfl, rfl⟩
  unfold mintIndependentChecker
  simp only [hDistinct, ↓reduceDIte]

end AuthorityProof

namespace RepoPathScope

def parse (raw : String) (existsInRepo : Bool) : Except DecodeError RepoPathScope :=
  if !existsInRepo then
    .error (.invalidScope s!"scope path does not exist in repository tree: {raw}")
  else
    match canonicalizeRepoScopePath raw with
    | .error err => .error err
    | .ok canon =>
      if h : isCanonicalRepoPathScope canon = true then
        .ok ⟨canon, h⟩
      else
        .error (.invalidScope s!"non-canonical repository path scope: {raw}")

theorem parse_ok_of_valid (raw canon : String)
    (hCanon : canonicalizeRepoScopePath raw = .ok canon)
    (hValid : isCanonicalRepoPathScope canon = true) :
    ∃ s, parse raw true = .ok s ∧ s.value = canon := by
  refine ⟨⟨canon, hValid⟩, ?_, rfl⟩
  unfold parse
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCanon, hValid, ↓reduceDIte]

theorem forbids_synthetic_scope (s : RepoPathScope) :
    forbiddenSyntheticScopes.contains s.value = false := by
  have h := s.valid
  unfold isCanonicalRepoPathScope at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

theorem ne_verify_test_verdict (s : RepoPathScope) : s.value ≠ "verify/test-verdict" := by
  intro hEq
  have h := forbids_synthetic_scope s
  rw [hEq] at h
  exact absurd h (by decide)

theorem ne_verify_test_command (s : RepoPathScope) : s.value ≠ "verify/test-command" := by
  intro hEq
  have h := forbids_synthetic_scope s
  rw [hEq] at h
  exact absurd h (by decide)

theorem ne_verify_general (s : RepoPathScope) : s.value ≠ "verify/general" := by
  intro hEq
  have h := forbids_synthetic_scope s
  rw [hEq] at h
  exact absurd h (by decide)

end RepoPathScope

namespace SpecificScope

def parseRepoFile (raw : String) (existsInRepo : Bool) : Except DecodeError SpecificScope :=
  match RepoPathScope.parse raw existsInRepo with
  | .ok p => .ok (.repoFile p)
  | .error err => .error err

def parsePackageDir (raw : String) (existsInRepo : Bool) : Except DecodeError SpecificScope :=
  match RepoPathScope.parse raw existsInRepo with
  | .ok d => .ok (.packageDir d)
  | .error err => .error err

end SpecificScope

namespace TrustedPolicySnapshot

def construct
    (fromTrustedDefaultBranch : Bool)
    (repo : RepoId)
    (trustedDefaultBranch : String)
    (trustedCommitSha : CommitSha)
    (digest : PolicyDigest)
    (allowRepoCommands : Bool)
    (commands : TrustedCommands)
    (testsAsEvidence : TestsAsEvidencePolicy)
    (noSurface : NoSurfacePolicy)
    (noSurfaceFastPath : NoSurfaceFastPathSpec)
    (openClaims : OpenClaimsPolicy)
    (allowApproveOverFailure : Bool)
    (reviewMaxFixRounds : Nat)
    (verifyMaxFixRounds : Nat)
    (ignorePatterns : List String)
    (pathInstructions : List PathInstructionRule)
    (lintCoveredByVerify : Bool)
    (prTemplatePath : Option String)
    (prBaseBranchOverride : Option String)
    (prPublishIntent : Bool)
    (prMinimalAppendix : Bool)
    (protectedPaths : List String)
    (noCi : Bool)
    (disableProjectSettings : Bool)
    (rebaseStrategy : RebaseStrategy)
    (autoFixBudgets : AutoFixBudgets)
    (chronicChurnThreshold : Nat) : Except DecodeError TrustedPolicySnapshot :=
  if !fromTrustedDefaultBranch then
    .error .untrustedPolicySource
  else
    let normDefault := BranchRef.stripHeadsPrefix (trimStr trustedDefaultBranch)
    if !isStrictToken normDefault maxIdentifierBytes then
      .error (.invalidIdentifier "trusted_default_branch" "invalid default branch name")
    else
      let normPrBaseRes : Except DecodeError (Option String) :=
        match prBaseBranchOverride with
        | none => .ok none
        | some rawOv =>
          let trimmedOv := trimStr rawOv
          if trimmedOv.isEmpty then
            .ok none
          else
            let norm := BranchRef.stripHeadsPrefix trimmedOv
            if isStrictToken norm maxIdentifierBytes then
              .ok (some norm)
            else
              .error (.invalidIdentifier "pr.base_branch" "invalid pr.base_branch override")
      match normPrBaseRes with
      | .error err => .error err
      | .ok normPrBase? =>
        let normTemplateRes : Except DecodeError (Option String) :=
          match prTemplatePath with
          | none => .ok none
          | some rawTpl =>
            let t := trimStr rawTpl
            if t.isEmpty then
              .error (.emptyValue "pr.template")
            else if isValidRepoBlobPath t then
              .ok (some t)
            else
              .error (.invalidBlobPath s!"invalid pr.template path: {rawTpl}")
        match normTemplateRes with
        | .error err => .error err
        | .ok normTemplate? =>
          match validateAllGlobs ignorePatterns with
          | .error err => .error err
          | .ok () =>
            match validateAllGlobs (pathInstructions.map (·.glob)) with
            | .error err => .error err
            | .ok () =>
              match validateAllGlobs protectedPaths with
              | .error err => .error err
              | .ok () =>
                match validateAllGlobs noSurfaceFastPath.allowPaths with
                | .error err => .error err
                | .ok () =>
                  if hRev : reviewMaxFixRounds >= 1 then
                    if hVer : verifyMaxFixRounds >= 1 then
                      if h : chronicChurnThreshold >= 2 then
                        let effectiveCommands : TrustedCommands :=
                          if allowRepoCommands then commands else ⟨none, none, none, none⟩
                        let effectiveTestsAsEvidence : TestsAsEvidencePolicy :=
                          if allowRepoCommands then testsAsEvidence
                          else match testsAsEvidence with
                            | .allow => .allow
                            | .forbid _ timeoutSec => .forbid none timeoutSec
                        .ok
                          { repo := repo
                            trustedDefaultBranch := normDefault
                            trustedCommitSha := trustedCommitSha
                            digest := digest
                            allowRepoCommands := allowRepoCommands
                            commands := effectiveCommands
                            testsAsEvidence := effectiveTestsAsEvidence
                            noSurface := noSurface
                            noSurfaceFastPath := noSurfaceFastPath
                            openClaims := openClaims
                            allowApproveOverFailure := allowApproveOverFailure
                            reviewMaxFixRounds := reviewMaxFixRounds
                            reviewMaxFixRoundsValid := hRev
                            verifyMaxFixRounds := verifyMaxFixRounds
                            verifyMaxFixRoundsValid := hVer
                            ignorePatterns := ignorePatterns
                            pathInstructions := pathInstructions
                            lintCoveredByVerify := lintCoveredByVerify
                            prTemplatePath := normTemplate?
                            prBaseBranchOverride := normPrBase?
                            prPublishIntent := prPublishIntent
                            prMinimalAppendix := prMinimalAppendix
                            protectedPaths := protectedPaths
                            noCi := noCi
                            disableProjectSettings := disableProjectSettings
                            rebaseStrategy := rebaseStrategy
                            autoFixBudgets := autoFixBudgets
                            chronicChurnThreshold := chronicChurnThreshold
                            thresholdValid := h }
                      else
                        .error (.invalidThreshold chronicChurnThreshold)
                    else
                      .error (.invalidThreshold verifyMaxFixRounds)
                  else
                    .error (.invalidThreshold reviewMaxFixRounds)

theorem construct_untrusted_rejected
    (repo : RepoId) (trustedDefaultBranch : String) (trustedCommitSha : CommitSha)
    (digest : PolicyDigest) (allowRepoCommands : Bool) (commands : TrustedCommands)
    (testsAsEvidence : TestsAsEvidencePolicy) (noSurface : NoSurfacePolicy)
    (noSurfaceFastPath : NoSurfaceFastPathSpec) (openClaims : OpenClaimsPolicy)
    (allowApproveOverFailure : Bool) (reviewMaxFixRounds verifyMaxFixRounds : Nat)
    (ignorePatterns : List String) (pathInstructions : List PathInstructionRule)
    (lintCoveredByVerify : Bool) (prTemplatePath prBaseBranchOverride : Option String)
    (prPublishIntent prMinimalAppendix : Bool) (protectedPaths : List String)
    (noCi disableProjectSettings : Bool) (rebaseStrategy : RebaseStrategy)
    (autoFixBudgets : AutoFixBudgets) (chronicChurnThreshold : Nat) :
    construct false repo trustedDefaultBranch trustedCommitSha digest allowRepoCommands
      commands testsAsEvidence noSurface noSurfaceFastPath openClaims
      allowApproveOverFailure reviewMaxFixRounds verifyMaxFixRounds ignorePatterns
      pathInstructions lintCoveredByVerify prTemplatePath prBaseBranchOverride
      prPublishIntent prMinimalAppendix protectedPaths noCi disableProjectSettings
      rebaseStrategy autoFixBudgets chronicChurnThreshold =
      .error .untrustedPolicySource := by
  unfold construct
  rfl

theorem construct_allowRepoCommands_false_strips
    (repo : RepoId) (trustedDefaultBranch : String) (trustedCommitSha : CommitSha)
    (digest : PolicyDigest) (commands : TrustedCommands)
    (testsAsEvidence : TestsAsEvidencePolicy) (noSurface : NoSurfacePolicy)
    (noSurfaceFastPath : NoSurfaceFastPathSpec) (openClaims : OpenClaimsPolicy)
    (allowApproveOverFailure : Bool) (reviewMaxFixRounds verifyMaxFixRounds : Nat)
    (ignorePatterns : List String) (pathInstructions : List PathInstructionRule)
    (lintCoveredByVerify : Bool) (prTemplatePath prBaseBranchOverride : Option String)
    (prPublishIntent prMinimalAppendix : Bool) (protectedPaths : List String)
    (noCi disableProjectSettings : Bool) (rebaseStrategy : RebaseStrategy)
    (autoFixBudgets : AutoFixBudgets) (chronicChurnThreshold : Nat)
    (snap : TrustedPolicySnapshot)
    (hOk : construct true repo trustedDefaultBranch trustedCommitSha digest false
      commands testsAsEvidence noSurface noSurfaceFastPath openClaims
      allowApproveOverFailure reviewMaxFixRounds verifyMaxFixRounds ignorePatterns
      pathInstructions lintCoveredByVerify prTemplatePath prBaseBranchOverride
      prPublishIntent prMinimalAppendix protectedPaths noCi disableProjectSettings
      rebaseStrategy autoFixBudgets chronicChurnThreshold = .ok snap) :
    snap.commands = ⟨none, none, none, none⟩ ∧
    (match snap.testsAsEvidence with
      | .allow => True
      | .forbid cmd _ => cmd = none) := by
  unfold construct at hOk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · split at hOk
                · split at hOk
                  · split at hOk
                    · cases hOk
                      refine ⟨rfl, ?_⟩
                      cases testsAsEvidence with
                      | allow => trivial
                      | forbid _ _ => rfl
                    · cases hOk
                  · cases hOk
                · cases hOk

end TrustedPolicySnapshot

namespace PrePushSafetyPlan

def construct
    (proposedHead : CommitSha)
    (expectedRemoteHead : Option CommitSha)
    (containment : Option ContainmentEvidence)
    (archiveRefRaw : String)
    (cleanliness : WorktreeCleanliness) : Except DecodeError PrePushSafetyPlan :=
  match containment with
  | none => .error .missingContainmentEvidence
  | some ev =>
    let arch := trimStr archiveRefRaw
    if hArch : isValidArchiveRef arch = true then
      if hClean : cleanliness = .clean then
        .ok
          { proposedHead := proposedHead
            expectedRemoteHead := expectedRemoteHead
            containment := ev
            archiveRef := arch
            archiveValid := hArch
            cleanliness := cleanliness
            isClean := hClean }
      else
        .error (.worktreeNotClean (reprStr cleanliness))
    else
      .error (.invalidIdentifier "archive_ref" "archive-before-delete ref under refs/vandv/archive/ is required")

theorem construct_ok
    (proposedHead : CommitSha) (expectedRemoteHead : Option CommitSha)
    (ev : ContainmentEvidence) (archiveRefRaw : String)
    (hArch : isValidArchiveRef (trimStr archiveRefRaw) = true) :
    ∃ p, construct proposedHead expectedRemoteHead (some ev) archiveRefRaw .clean = .ok p ∧
      p.proposedHead = proposedHead ∧
      p.expectedRemoteHead = expectedRemoteHead ∧
      p.containment = ev ∧
      p.archiveRef = trimStr archiveRefRaw ∧
      p.cleanliness = .clean := by
  refine ⟨⟨proposedHead, expectedRemoteHead, ev, trimStr archiveRefRaw, hArch, .clean, rfl⟩,
    ?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold construct
  simp only [hArch, ↓reduceDIte]

theorem construct_missing_containment_rejected
    (proposedHead : CommitSha) (expectedRemoteHead : Option CommitSha)
    (archiveRefRaw : String) (cleanliness : WorktreeCleanliness) :
    construct proposedHead expectedRemoteHead none archiveRefRaw cleanliness =
      .error .missingContainmentEvidence := by
  unfold construct
  rfl

theorem construct_nonclean_rejected
    (proposedHead : CommitSha) (expectedRemoteHead : Option CommitSha)
    (ev : ContainmentEvidence) (archiveRefRaw : String) (cleanliness : WorktreeCleanliness)
    (hArch : isValidArchiveRef (trimStr archiveRefRaw) = true)
    (hDirty : cleanliness ≠ .clean) :
    construct proposedHead expectedRemoteHead (some ev) archiveRefRaw cleanliness =
      .error (.worktreeNotClean (reprStr cleanliness)) := by
  unfold construct
  simp [hArch, hDirty]

theorem archiveRef_nonEmpty (p : PrePushSafetyPlan) : p.archiveRef.isEmpty = false := by
  have h := p.archiveValid
  unfold isValidArchiveRef isStrictToken at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1.1.1.1

theorem archiveRef_startsWith_prefix (p : PrePushSafetyPlan) :
    p.archiveRef.startsWith archiveRefPrefix = true := by
  have h := p.archiveValid
  unfold isValidArchiveRef at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2

end PrePushSafetyPlan

namespace PushSafetyWitness

def forNewBranch (plan : PrePushSafetyPlan) : PushSafetyWitness :=
  { plan := plan
    existingPr := none
    prePushAttested := false
    attestationOk := fun h => by cases h }

def afterVerifiedAttestation (plan : PrePushSafetyPlan) (prRef : PullRequestRef) : PushSafetyWitness :=
  { plan := plan
    existingPr := some prRef
    prePushAttested := true
    attestationOk := fun _ => rfl }

theorem forNewBranch_plan (plan : PrePushSafetyPlan) :
    (forNewBranch plan).plan = plan := by
  unfold forNewBranch
  rfl

theorem forNewBranch_existingPr (plan : PrePushSafetyPlan) :
    (forNewBranch plan).existingPr = none := by
  unfold forNewBranch
  rfl

theorem forNewBranch_prePushAttested (plan : PrePushSafetyPlan) :
    (forNewBranch plan).prePushAttested = false := by
  unfold forNewBranch
  rfl

theorem afterVerifiedAttestation_plan (plan : PrePushSafetyPlan) (prRef : PullRequestRef) :
    (afterVerifiedAttestation plan prRef).plan = plan := by
  unfold afterVerifiedAttestation
  rfl

theorem afterVerifiedAttestation_existingPr (plan : PrePushSafetyPlan) (prRef : PullRequestRef) :
    (afterVerifiedAttestation plan prRef).existingPr = some prRef := by
  unfold afterVerifiedAttestation
  rfl

theorem afterVerifiedAttestation_prePushAttested (plan : PrePushSafetyPlan) (prRef : PullRequestRef) :
    (afterVerifiedAttestation plan prRef).prePushAttested = true := by
  unfold afterVerifiedAttestation
  rfl

end PushSafetyWitness

end

end VandVCore
