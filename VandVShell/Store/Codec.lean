module

public import VandVCore
import VandVShell.Git

open VandVCore

public section

namespace VandVShell.Store.Codec

def errMsg (boundary detail : String) : DecodeError :=
  .schemaViolation boundary detail

def reqField (boundary : String) (entries : List (String × JsonValue)) (key : String) :
    Except DecodeError JsonValue :=
  match jsonFindEntry entries key with
  | some v => .ok v
  | none => .error (errMsg boundary s!"missing required field '{key}'")

def optField (entries : List (String × JsonValue)) (key : String) : Option JsonValue :=
  match jsonFindEntry entries key with
  | none | some .null => none
  | some v => some v

def decodeNat (boundary : String) (v : JsonValue) : Except DecodeError Nat :=
  match v.asNat? with
  | some n => .ok n
  | none => .error (errMsg boundary "expected non-negative JSON integer")

def reqNat (boundary : String) (entries : List (String × JsonValue)) (key : String) :
    Except DecodeError Nat := do
  decodeNat (boundary ++ "." ++ key) (← reqField boundary entries key)

def optNat (boundary : String) (entries : List (String × JsonValue)) (key : String) :
    Except DecodeError (Option Nat) := do
  match optField entries key with
  | none => .ok none
  | some v => .ok (some (← decodeNat (boundary ++ "." ++ key) v))

def decodeList {α : Type} (boundary : String) (f : JsonValue → Except DecodeError α) (v : JsonValue) :
    Except DecodeError (List α) :=
  match v with
  | .arr items => mapExcept f items
  | _ => .error (errMsg boundary "expected JSON array")

def reqList {α : Type} (boundary : String) (entries : List (String × JsonValue)) (key : String)
    (f : JsonValue → Except DecodeError α) : Except DecodeError (List α) := do
  decodeList (boundary ++ "." ++ key) f (← reqField boundary entries key)

def decodeNel {α : Type} (boundary : String) (f : JsonValue → Except DecodeError α) (v : JsonValue) :
    Except DecodeError (NonEmptyList α) := do
  let xs ← decodeList boundary f v
  match NonEmptyList.ofList? xs with
  | some nel => .ok nel
  | none => .error (.emptyCollection boundary)

def reqNel {α : Type} (boundary : String) (entries : List (String × JsonValue)) (key : String)
    (f : JsonValue → Except DecodeError α) : Except DecodeError (NonEmptyList α) := do
  decodeNel (boundary ++ "." ++ key) f (← reqField boundary entries key)

def encOpt {α : Type} (f : α → JsonValue) : Option α → JsonValue
  | none => .null
  | some a => f a

def encList {α : Type} (f : α → JsonValue) (xs : List α) : JsonValue :=
  .arr (xs.map f)

def encNel {α : Type} (f : α → JsonValue) (xs : NonEmptyList α) : JsonValue :=
  .arr (xs.toList.map f)

def decOpt {α : Type} (f : JsonValue → Except DecodeError α) : Option JsonValue → Except DecodeError (Option α)
  | none => .ok none
  | some v => do .ok (some (← f v))

def reqStr (boundary : String) (entries : List (String × JsonValue)) (key : String) :
    Except DecodeError String :=
  jsonReqString entries key (boundary ++ "." ++ key)

def optStr (boundary : String) (entries : List (String × JsonValue)) (key : String) :
    Except DecodeError (Option String) :=
  jsonOptString entries key (boundary ++ "." ++ key)

def reqBool (boundary : String) (entries : List (String × JsonValue)) (key : String) :
    Except DecodeError Bool :=
  jsonReqBool entries key (boundary ++ "." ++ key)

def reqStrList (boundary : String) (entries : List (String × JsonValue)) (key : String) :
    Except DecodeError (List String) :=
  jsonReqStringArray entries key (boundary ++ "." ++ key)

def decodeStringWith {α : Type} (boundary : String) (parse : String → Except DecodeError α) (v : JsonValue) :
    Except DecodeError α :=
  match v with
  | .str s => parse s
  | _ => .error (errMsg boundary "expected JSON string")

def encResponseOrigin : ResponseOrigin → JsonValue
  | .explicitInteractive => .str "explicit-interactive"
  | .unattendedAutomation => .str "unattended-automation"

def decResponseOrigin (v : JsonValue) : Except DecodeError ResponseOrigin :=
  match v with
  | .str "explicit-interactive" => .ok .explicitInteractive
  | .str "unattended-automation" => .ok .unattendedAutomation
  | _ => .error (errMsg "response_origin" "invalid response origin")

def encRepoOwnership (o : RepoOwnership) : JsonValue :=
  .obj
    [ ("repo", .str o.repo.value)
    , ("owners", encNel (fun a => .str a.value) o.owners)
    , ("human_only_governance", .bool o.humanOnlyGovernance) ]

def decRepoOwnership (v : JsonValue) : Except DecodeError RepoOwnership := do
  let es ← jsonObjectStrict "repo_ownership" v ["repo", "owners", "human_only_governance"]
  let repo ← RepoId.parse (← reqStr "repo_ownership" es "repo")
  let owners ← reqNel "repo_ownership" es "owners" (decodeStringWith "actor_id" ActorId.parse)
  let humanOnly ← reqBool "repo_ownership" es "human_only_governance"
  .ok { repo, owners, humanOnlyGovernance := humanOnly }

def encPersistedAuthority (r : PersistedAuthorityRecord) : JsonValue :=
  .obj
    [ ("repo", .str r.repo.value)
    , ("actor", .str r.actor.value)
    , ("principal", .str r.principal.wireName)
    , ("origin", encResponseOrigin r.origin)
    , ("was_owner_authority", .bool r.wasOwnerAuthority) ]

def decPersistedAuthority (v : JsonValue) : Except DecodeError PersistedAuthorityRecord := do
  let es ← jsonObjectStrict "persisted_authority" v
    ["repo", "actor", "principal", "origin", "was_owner_authority"]
  let repoId ← reqStr "persisted_authority" es "repo"
  let actorId ← reqStr "persisted_authority" es "actor"
  let principal ← reqStr "persisted_authority" es "principal"
  let origin ← reqStr "persisted_authority" es "origin"
  let wasOwner ← reqBool "persisted_authority" es "was_owner_authority"
  decodePersistedAuthority { repoId, actorId, principal, origin, wasOwnerAuthority := wasOwner }

def encIdempotencyKey (k : IdempotencyKey) : JsonValue :=
  .obj
    [ ("repo", .str k.repo.value)
    , ("run_id", .str k.runId.value)
    , ("seq_no", JsonValue.ofNat k.seqNo)
    , ("tag", .str k.tag.wireName) ]

def decIdempotencyKey (v : JsonValue) : Except DecodeError IdempotencyKey := do
  let es ← jsonObjectStrict "idempotency_key" v ["repo", "run_id", "seq_no", "tag"]
  IdempotencyKey.decode
    (← reqStr "idempotency_key" es "repo")
    (← reqStr "idempotency_key" es "run_id")
    (← reqNat "idempotency_key" es "seq_no")
    (← reqStr "idempotency_key" es "tag")

def encBranchRef (b : BranchRef) : JsonValue :=
  .obj [("branch", .str b.branch), ("default_branch", .str b.defaultBranch)]

def decBranchRef (v : JsonValue) : Except DecodeError BranchRef := do
  let es ← jsonObjectStrict "branch_ref" v ["branch", "default_branch"]
  BranchRef.parse (← reqStr "branch_ref" es "branch") (← reqStr "branch_ref" es "default_branch")

def encSpecificScope : SpecificScope → JsonValue
  | .repoFile p => .obj [("kind", .str "repo-file"), ("value", .str p.value)]
  | .packageDir d => .obj [("kind", .str "package-dir"), ("value", .str d.value)]
  | .knownRule r => .obj [("kind", .str "known-rule"), ("value", .str r.wireName)]

def decSpecificScope (v : JsonValue) : Except DecodeError SpecificScope := do
  let es ← jsonObjectStrict "specific_scope" v ["kind", "value"]
  let kind ← reqStr "specific_scope" es "kind"
  let val ← reqStr "specific_scope" es "value"
  match kind with
  | "repo-file" => SpecificScope.parseRepoFile val true
  | "package-dir" => SpecificScope.parsePackageDir val true
  | "known-rule" => SpecificScope.parseKnownRule val
  | other => .error (errMsg "specific_scope" s!"unknown scope kind: {other}")

def encCanonicalScope : CanonicalScope → JsonValue
  | .repoWide => .obj [("kind", .str "repo-wide")]
  | .specific s => .obj [("kind", .str "specific"), ("scope", encSpecificScope s)]

def decCanonicalScope (v : JsonValue) : Except DecodeError CanonicalScope := do
  let es ← jsonObjectStrict "canonical_scope" v ["kind", "scope"]
  match ← reqStr "canonical_scope" es "kind" with
  | "repo-wide" => .ok .repoWide
  | "specific" => .ok (.specific (← decSpecificScope (← reqField "canonical_scope" es "scope")))
  | other => .error (errMsg "canonical_scope" s!"unknown canonical scope kind: {other}")

def encDefectSourceKey : DefectSourceKey → JsonValue
  | .classified cls sc =>
    .obj [("kind", .str "classified"), ("defect_class", .str cls.wireName), ("scope", encCanonicalScope sc)]
  | .unclassified sc =>
    .obj [("kind", .str "unclassified"), ("scope", encSpecificScope sc)]

def decDefectSourceKey (v : JsonValue) : Except DecodeError DefectSourceKey := do
  let es ← jsonObjectStrict "defect_source_key" v ["kind", "defect_class", "scope"]
  match ← reqStr "defect_source_key" es "kind" with
  | "classified" =>
    let cls ← DefectClass.parse (← reqStr "defect_source_key" es "defect_class")
    let sc ← decCanonicalScope (← reqField "defect_source_key" es "scope")
    .ok (.classified cls sc)
  | "unclassified" =>
    let sc ← decSpecificScope (← reqField "defect_source_key" es "scope")
    .ok (.unclassified sc)
  | other => .error (errMsg "defect_source_key" s!"unknown defect source key kind: {other}")

def encDefectSource (s : DefectSource) : JsonValue :=
  .obj [("repo", .str s.repo.value), ("key", encDefectSourceKey s.key)]

def decDefectSource (v : JsonValue) : Except DecodeError DefectSource := do
  let es ← jsonObjectStrict "defect_source" v ["repo", "key"]
  let repo ← RepoId.parse (← reqStr "defect_source" es "repo")
  let key ← decDefectSourceKey (← reqField "defect_source" es "key")
  .ok { repo, key }

def encTestsAsEvidence : TestsAsEvidencePolicy → JsonValue
  | .allow => .obj [("policy", .str "allow")]
  | .forbid cmd timeout =>
    .obj
      [ ("policy", .str "forbid")
      , ("list_command", encOpt JsonValue.str cmd)
      , ("list_timeout_sec", encOpt JsonValue.ofNat timeout) ]

def decTestsAsEvidence (v : JsonValue) : Except DecodeError TestsAsEvidencePolicy := do
  let es ← jsonObjectStrict "tests_as_evidence" v ["policy", "list_command", "list_timeout_sec"]
  match ← reqStr "tests_as_evidence" es "policy" with
  | "allow" => .ok .allow
  | "forbid" =>
    let cmd ← optStr "tests_as_evidence" es "list_command"
    let timeout ← optNat "tests_as_evidence" es "list_timeout_sec"
    .ok (.forbid cmd timeout)
  | other => .error (errMsg "tests_as_evidence" s!"unknown policy: {other}")

def encNoSurfacePolicy : NoSurfacePolicy → JsonValue
  | .park => .str "park"
  | .proceed => .str "proceed"

def decNoSurfacePolicy (v : JsonValue) : Except DecodeError NoSurfacePolicy :=
  match v with
  | .str "park" => .ok .park
  | .str "proceed" => .ok .proceed
  | _ => .error (errMsg "no_surface" "invalid no_surface policy")

def encOpenClaimsPolicy : OpenClaimsPolicy → JsonValue
  | .allow => .str "allow"
  | .park => .str "park"

def decOpenClaimsPolicy (v : JsonValue) : Except DecodeError OpenClaimsPolicy :=
  match v with
  | .str "allow" => .ok .allow
  | .str "park" => .ok .park
  | _ => .error (errMsg "open_claims" "invalid open_claims policy")

def encRebaseStrategy : RebaseStrategy → JsonValue
  | .rebase => .str "rebase"
  | .merge => .str "merge"

def decRebaseStrategy (v : JsonValue) : Except DecodeError RebaseStrategy :=
  match v with
  | .str "rebase" => .ok .rebase
  | .str "merge" => .ok .merge
  | _ => .error (errMsg "rebase_strategy" "invalid rebase strategy")

def encTrustedCommands (c : TrustedCommands) : JsonValue :=
  .obj
    [ ("prepare", encOpt JsonValue.str c.prepare)
    , ("verify", encOpt JsonValue.str c.verify)
    , ("lint", encOpt JsonValue.str c.lint)
    , ("format", encOpt JsonValue.str c.format) ]

def decTrustedCommands (v : JsonValue) : Except DecodeError TrustedCommands := do
  let es ← jsonObjectStrict "trusted_commands" v ["prepare", "verify", "lint", "format"]
  .ok
    { prepare := ← optStr "trusted_commands" es "prepare"
      verify := ← optStr "trusted_commands" es "verify"
      lint := ← optStr "trusted_commands" es "lint"
      format := ← optStr "trusted_commands" es "format" }

def encPathInstructionRule (r : PathInstructionRule) : JsonValue :=
  .obj [("glob", .str r.glob), ("instructions", .str r.instructions)]

def decPathInstructionRule (v : JsonValue) : Except DecodeError PathInstructionRule := do
  let es ← jsonObjectStrict "path_instruction_rule" v ["glob", "instructions"]
  .ok { glob := ← reqStr "path_instruction_rule" es "glob", instructions := ← reqStr "path_instruction_rule" es "instructions" }

def encFastPathSpec (fp : NoSurfaceFastPathSpec) : JsonValue :=
  .obj
    [ ("enabled", .bool fp.enabled)
    , ("allow_paths", encList JsonValue.str fp.allowPaths)
    , ("require_reason", .bool fp.requireReason) ]

def decFastPathSpec (v : JsonValue) : Except DecodeError NoSurfaceFastPathSpec := do
  let es ← jsonObjectStrict "no_surface_fast_path" v ["enabled", "allow_paths", "require_reason"]
  .ok
    { enabled := ← reqBool "no_surface_fast_path" es "enabled"
      allowPaths := ← reqStrList "no_surface_fast_path" es "allow_paths"
      requireReason := ← reqBool "no_surface_fast_path" es "require_reason" }

def encAutoFixBudgets (b : AutoFixBudgets) : JsonValue :=
  .obj
    [ ("review", JsonValue.ofNat b.review)
    , ("verify", JsonValue.ofNat b.verify)
    , ("lint", JsonValue.ofNat b.lint)
    , ("document", JsonValue.ofNat b.document) ]

def decAutoFixBudgets (v : JsonValue) : Except DecodeError AutoFixBudgets := do
  let es ← jsonObjectStrict "auto_fix_budgets" v ["review", "verify", "lint", "document", "ci"]
  let _ ← optNat "auto_fix_budgets" es "ci"
  .ok
    { review := ← reqNat "auto_fix_budgets" es "review"
      verify := ← reqNat "auto_fix_budgets" es "verify"
      lint := ← reqNat "auto_fix_budgets" es "lint"
      document := ← reqNat "auto_fix_budgets" es "document" }

def encTrustedPolicySnapshot (p : TrustedPolicySnapshot) : JsonValue :=
  .obj
    [ ("repo", .str p.repo.value)
    , ("trusted_default_branch", .str p.trustedDefaultBranch)
    , ("trusted_commit_sha", .str p.trustedCommitSha.value)
    , ("digest", .str p.digest.value)
    , ("allow_repo_commands", .bool p.allowRepoCommands)
    , ("commands", encTrustedCommands p.commands)
    , ("tests_as_evidence", encTestsAsEvidence p.testsAsEvidence)
    , ("no_surface", encNoSurfacePolicy p.noSurface)
    , ("no_surface_fast_path", encFastPathSpec p.noSurfaceFastPath)
    , ("open_claims", encOpenClaimsPolicy p.openClaims)
    , ("allow_approve_over_failure", .bool p.allowApproveOverFailure)
    , ("review_max_fix_rounds", JsonValue.ofNat p.reviewMaxFixRounds)
    , ("verify_max_fix_rounds", JsonValue.ofNat p.verifyMaxFixRounds)
    , ("ignore_patterns", encList JsonValue.str p.ignorePatterns)
    , ("path_instructions", encList encPathInstructionRule p.pathInstructions)
    , ("lint_covered_by_verify", .bool p.lintCoveredByVerify)
    , ("pr_template_path", encOpt JsonValue.str p.prTemplatePath)
    , ("pr_base_branch_override", encOpt JsonValue.str p.prBaseBranchOverride)
    , ("pr_publish_intent", .bool p.prPublishIntent)
    , ("pr_minimal_appendix", .bool p.prMinimalAppendix)
    , ("protected_paths", encList JsonValue.str p.protectedPaths)
    , ("no_ci", .bool p.noCi)
    , ("disable_project_settings", .bool p.disableProjectSettings)
    , ("rebase_strategy", encRebaseStrategy p.rebaseStrategy)
    , ("auto_fix_budgets", encAutoFixBudgets p.autoFixBudgets)
    , ("chronic_churn_threshold", JsonValue.ofNat p.chronicChurnThreshold) ]

def decTrustedPolicySnapshot (v : JsonValue) : Except DecodeError TrustedPolicySnapshot := do
  let es ← jsonObjectStrict "trusted_policy_snapshot" v
    [ "repo", "trusted_default_branch", "trusted_commit_sha", "digest",
      "allow_repo_commands", "commands", "tests_as_evidence", "no_surface",
      "no_surface_fast_path", "open_claims", "allow_approve_over_failure",
      "review_max_fix_rounds", "verify_max_fix_rounds", "ignore_patterns",
      "path_instructions", "lint_covered_by_verify", "pr_template_path",
      "pr_base_branch_override", "pr_publish_intent", "pr_minimal_appendix",
      "protected_paths", "no_ci", "disable_project_settings", "rebase_strategy",
      "auto_fix_budgets", "chronic_churn_threshold" ]
  let repo ← RepoId.parse (← reqStr "trusted_policy_snapshot" es "repo")
  let defaultBranch ← reqStr "trusted_policy_snapshot" es "trusted_default_branch"
  let commitSha ← CommitSha.parse (← reqStr "trusted_policy_snapshot" es "trusted_commit_sha")
  let digest ← PolicyDigest.parse (← reqStr "trusted_policy_snapshot" es "digest")
  let allowCmds ← reqBool "trusted_policy_snapshot" es "allow_repo_commands"
  let cmds ← decTrustedCommands (← reqField "trusted_policy_snapshot" es "commands")
  let tae ← decTestsAsEvidence (← reqField "trusted_policy_snapshot" es "tests_as_evidence")
  let noSurf ← decNoSurfacePolicy (← reqField "trusted_policy_snapshot" es "no_surface")
  let fp ← decFastPathSpec (← reqField "trusted_policy_snapshot" es "no_surface_fast_path")
  let openCl ← decOpenClaimsPolicy (← reqField "trusted_policy_snapshot" es "open_claims")
  let allowApprove ← reqBool "trusted_policy_snapshot" es "allow_approve_over_failure"
  let revRounds ← reqNat "trusted_policy_snapshot" es "review_max_fix_rounds"
  let verRounds ← reqNat "trusted_policy_snapshot" es "verify_max_fix_rounds"
  let ignores ← reqStrList "trusted_policy_snapshot" es "ignore_patterns"
  let pathInstrs ← reqList "trusted_policy_snapshot" es "path_instructions" decPathInstructionRule
  let lintCov ← reqBool "trusted_policy_snapshot" es "lint_covered_by_verify"
  let prTpl ← optStr "trusted_policy_snapshot" es "pr_template_path"
  let prBase ← optStr "trusted_policy_snapshot" es "pr_base_branch_override"
  let prPubIntent ← reqBool "trusted_policy_snapshot" es "pr_publish_intent"
  let prMinApp ← reqBool "trusted_policy_snapshot" es "pr_minimal_appendix"
  let protPaths ← reqStrList "trusted_policy_snapshot" es "protected_paths"
  let noCi ← reqBool "trusted_policy_snapshot" es "no_ci"
  let disProj ← reqBool "trusted_policy_snapshot" es "disable_project_settings"
  let rebStrat ← decRebaseStrategy (← reqField "trusted_policy_snapshot" es "rebase_strategy")
  let afBudgets ← decAutoFixBudgets (← reqField "trusted_policy_snapshot" es "auto_fix_budgets")
  let churnThresh ← reqNat "trusted_policy_snapshot" es "chronic_churn_threshold"
  TrustedPolicySnapshot.construct true repo defaultBranch commitSha digest allowCmds cmds tae
    noSurf fp openCl allowApprove revRounds verRounds ignores pathInstrs lintCov prTpl prBase
    prPubIntent prMinApp protPaths noCi disProj rebStrat afBudgets churnThresh

def encWorktreeCleanliness : WorktreeCleanliness → JsonValue
  | .clean => .str "clean"
  | .inProgressGitOp => .str "in-progress-git-op"
  | .dirtyUncommitted => .str "dirty-uncommitted"
  | .untrackedFiles => .str "untracked-files"
  | .assumeUnchangedOrSkipWorktree => .str "assume-unchanged-or-skip-worktree"
  | .dirtySubmodule => .str "dirty-submodule"
  | .unreadableStatus => .str "unreadable-status"

def decWorktreeCleanliness (v : JsonValue) : Except DecodeError WorktreeCleanliness :=
  match v with
  | .str "clean" => .ok .clean
  | .str "in-progress-git-op" => .ok .inProgressGitOp
  | .str "dirty-uncommitted" => .ok .dirtyUncommitted
  | .str "untracked-files" => .ok .untrackedFiles
  | .str "assume-unchanged-or-skip-worktree" => .ok .assumeUnchangedOrSkipWorktree
  | .str "dirty-submodule" => .ok .dirtySubmodule
  | .str "unreadable-status" => .ok .unreadableStatus
  | _ => .error (errMsg "worktree_cleanliness" "invalid worktree cleanliness")

def encBranchRelation : BranchRelation → JsonValue
  | .equal => .str "equal"
  | .behind => .str "behind"
  | .ahead => .str "ahead"
  | .diverged => .str "diverged"
  | .unknown => .str "unknown"

def decBranchRelation (v : JsonValue) : Except DecodeError BranchRelation :=
  match v with
  | .str "equal" => .ok .equal
  | .str "behind" => .ok .behind
  | .str "ahead" => .ok .ahead
  | .str "diverged" => .ok .diverged
  | .str "unknown" => .ok .unknown
  | _ => .error (errMsg "branch_relation" "invalid branch relation")

def encWorktreeCustody : WorktreeCustodyState → JsonValue
  | .userOwned h => .obj [("kind", .str "user-owned"), ("local_head", .str h.value)]
  | .pipelineOwned wt sub cur cl =>
    .obj
      [ ("kind", .str "pipeline-owned")
      , ("worktree_id", .str wt)
      , ("submitted_head", .str sub.value)
      , ("current_head", .str cur.value)
      , ("cleanliness", encWorktreeCleanliness cl) ]
  | .pushInProgress wt head arch att =>
    .obj
      [ ("kind", .str "push-in-progress")
      , ("worktree_id", .str wt)
      , ("proposed_head", .str head.value)
      , ("archive_ref", .str arch)
      , ("pre_push_attested", .bool att) ]
  | .custodyReturned h arch =>
    .obj
      [ ("kind", .str "custody-returned")
      , ("returned_head", .str h.value)
      , ("archive_ref", encOpt JsonValue.str arch) ]
  | .strandedRecoverable wt head arch rel =>
    .obj
      [ ("kind", .str "stranded-recoverable")
      , ("worktree_id", .str wt)
      , ("pipeline_head", .str head.value)
      , ("archive_ref", .str arch)
      , ("relation", encBranchRelation rel) ]

def decWorktreeCustody (v : JsonValue) : Except DecodeError WorktreeCustodyState := do
  let es ← jsonObjectStrict "worktree_custody" v
    [ "kind", "local_head", "worktree_id", "submitted_head", "current_head",
      "cleanliness", "proposed_head", "archive_ref", "pre_push_attested",
      "returned_head", "pipeline_head", "relation" ]
  match ← reqStr "worktree_custody" es "kind" with
  | "user-owned" =>
    .ok (.userOwned (← CommitSha.parse (← reqStr "worktree_custody" es "local_head")))
  | "pipeline-owned" =>
    let wt ← reqStr "worktree_custody" es "worktree_id"
    let sub ← CommitSha.parse (← reqStr "worktree_custody" es "submitted_head")
    let cur ← CommitSha.parse (← reqStr "worktree_custody" es "current_head")
    let cl ← decWorktreeCleanliness (← reqField "worktree_custody" es "cleanliness")
    .ok (.pipelineOwned wt sub cur cl)
  | "push-in-progress" =>
    let wt ← reqStr "worktree_custody" es "worktree_id"
    let head ← CommitSha.parse (← reqStr "worktree_custody" es "proposed_head")
    let arch ← reqStr "worktree_custody" es "archive_ref"
    let att ← reqBool "worktree_custody" es "pre_push_attested"
    .ok (.pushInProgress wt head arch att)
  | "custody-returned" =>
    let h ← CommitSha.parse (← reqStr "worktree_custody" es "returned_head")
    let arch ← optStr "worktree_custody" es "archive_ref"
    .ok (.custodyReturned h arch)
  | "stranded-recoverable" =>
    let wt ← reqStr "worktree_custody" es "worktree_id"
    let head ← CommitSha.parse (← reqStr "worktree_custody" es "pipeline_head")
    let arch ← reqStr "worktree_custody" es "archive_ref"
    let rel ← decBranchRelation (← reqField "worktree_custody" es "relation")
    .ok (.strandedRecoverable wt head arch rel)
  | other => .error (errMsg "worktree_custody" s!"unknown custody kind: {other}")

def encContainment : ContainmentEvidence → JsonValue
  | .ancestorOfTarget => .str "ancestor-of-target"
  | .identicalTreePreserved => .str "identical-tree-preserved"
  | .exactSubmittedOrLastPushedHead => .str "exact-submitted-or-last-pushed-head"

def decContainment (v : JsonValue) : Except DecodeError ContainmentEvidence :=
  match v with
  | .str "ancestor-of-target" => .ok .ancestorOfTarget
  | .str "identical-tree-preserved" => .ok .identicalTreePreserved
  | .str "exact-submitted-or-last-pushed-head" => .ok .exactSubmittedOrLastPushedHead
  | _ => .error (errMsg "containment" "invalid containment evidence")

def encPrePushSafetyPlan (p : PrePushSafetyPlan) : JsonValue :=
  .obj
    [ ("proposed_head", .str p.proposedHead.value)
    , ("expected_remote_head", encOpt (fun s => .str s.value) p.expectedRemoteHead)
    , ("containment", encContainment p.containment)
    , ("archive_ref", .str p.archiveRef)
    , ("cleanliness", encWorktreeCleanliness p.cleanliness) ]

def decPrePushSafetyPlan (v : JsonValue) : Except DecodeError PrePushSafetyPlan := do
  let es ← jsonObjectStrict "pre_push_safety_plan" v
    ["proposed_head", "expected_remote_head", "containment", "archive_ref", "cleanliness"]
  let proposed ← CommitSha.parse (← reqStr "pre_push_safety_plan" es "proposed_head")
  let expRemote ← decOpt (decodeStringWith "commit_sha" CommitSha.parse) (optField es "expected_remote_head")
  let cont ← decContainment (← reqField "pre_push_safety_plan" es "containment")
  let arch ← reqStr "pre_push_safety_plan" es "archive_ref"
  let cl ← decWorktreeCleanliness (← reqField "pre_push_safety_plan" es "cleanliness")
  PrePushSafetyPlan.construct proposed expRemote (some cont) arch cl

def encPushSafetyWitness (w : PushSafetyWitness) : JsonValue :=
  .obj
    [ ("plan", encPrePushSafetyPlan w.plan)
    , ("existing_pr", encOpt (fun pr => .str pr.value) w.existingPr)
    , ("pre_push_attested", .bool w.prePushAttested) ]

def decPushSafetyWitness (v : JsonValue) : Except DecodeError PushSafetyWitness := do
  let es ← jsonObjectStrict "push_safety_witness" v ["plan", "existing_pr", "pre_push_attested"]
  let plan ← decPrePushSafetyPlan (← reqField "push_safety_witness" es "plan")
  let pr? ← decOpt (decodeStringWith "pr_ref" PullRequestRef.parse) (optField es "existing_pr")
  let att ← reqBool "push_safety_witness" es "pre_push_attested"
  match pr?, att with
  | none, false => .ok (PushSafetyWitness.forNewBranch plan)
  | some pr, true => .ok (PushSafetyWitness.afterVerifiedAttestation plan pr)
  | _, _ => .error (errMsg "push_safety_witness" "inconsistent existing_pr and pre_push_attested")

def encOccurrenceKey (k : OccurrenceKey) : JsonValue :=
  encNel (fun c => .str c.value) k.changes

def decOccurrenceKey (v : JsonValue) : Except DecodeError OccurrenceKey := do
  let cids ← decodeNel "occurrence_key" (decodeStringWith "change_id" ChangeId.parse) v
  .ok (OccurrenceKey.normalize cids)

def encRootCause (r : RootCause) : JsonValue :=
  .obj [("stage", .str r.stage.wireName), ("summary", .str r.summary)]

def decRootCause (v : JsonValue) : Except DecodeError RootCause := do
  let es ← jsonObjectStrict "root_cause" v ["stage", "summary"]
  let st ← SDLCStage.parse (← reqStr "root_cause" es "stage")
  RootCause.construct st (← reqStr "root_cause" es "summary")

def encPass1AutoEditKind : Pass1AutoEditKind → JsonValue
  | .documentFactualDefect => .str "document-factual-defect"
  | .lintFactualDefect => .str "lint-factual-defect"
  | .deterministicMechanicalFormat => .str "deterministic-mechanical-format"

def decPass1AutoEditKind (v : JsonValue) : Except DecodeError Pass1AutoEditKind :=
  decodeStringWith "pass1_auto_edit_kind" parsePass1AutoEditKind v

def encChangeRecord (c : ChangeRecord) : JsonValue :=
  .obj
    [ ("change_id", .str c.changeId.value)
    , ("repo", .str c.repo.value)
    , ("intent", .str c.intent.text)
    , ("authors_and_fixers", encNel (fun a => .str a.value) c.authorsAndFixers) ]

def decChangeRecord (v : JsonValue) : Except DecodeError ChangeRecord := do
  let es ← jsonObjectStrict "change_record" v ["change_id", "repo", "intent", "authors_and_fixers"]
  .ok
    { changeId := ← ChangeId.parse (← reqStr "change_record" es "change_id")
      repo := ← RepoId.parse (← reqStr "change_record" es "repo")
      intent := ← NonVacuousIntent.parse (← reqStr "change_record" es "intent")
      authorsAndFixers := ← reqNel "change_record" es "authors_and_fixers" (decodeStringWith "actor_id" ActorId.parse) }

def encConfirmedDefectFinding (f : ConfirmedDefectFinding) : JsonValue :=
  .obj
    [ ("finding_id", .str f.findingId.value)
    , ("run_id", .str f.runId.value)
    , ("source", encDefectSource f.source)
    , ("attributed_changes", encOccurrenceKey f.attributedChanges)
    , ("root_causes", encNel encRootCause f.rootCauses)
    , ("content_key", .str f.contentKey)
    , ("description", .str f.description)
    , ("repair_introduced", .bool f.repairIntroduced) ]

def decConfirmedDefectFinding (v : JsonValue) : Except DecodeError ConfirmedDefectFinding := do
  let es ← jsonObjectStrict "confirmed_defect_finding" v
    [ "finding_id", "run_id", "source", "attributed_changes", "root_causes",
      "content_key", "description", "repair_introduced" ]
  .ok
    { findingId := ← FindingId.parse (← reqStr "confirmed_defect_finding" es "finding_id")
      runId := ← RunId.parse (← reqStr "confirmed_defect_finding" es "run_id")
      source := ← decDefectSource (← reqField "confirmed_defect_finding" es "source")
      attributedChanges := ← decOccurrenceKey (← reqField "confirmed_defect_finding" es "attributed_changes")
      rootCauses := ← reqNel "confirmed_defect_finding" es "root_causes" decRootCause
      contentKey := ← reqStr "confirmed_defect_finding" es "content_key"
      description := ← reqStr "confirmed_defect_finding" es "description"
      repairIntroduced := ← reqBool "confirmed_defect_finding" es "repair_introduced" }

def encGateFinding : GateFinding → JsonValue
  | .confirmedDefect f => .obj [("kind", .str "confirmed-defect"), ("finding", encConfirmedDefectFinding f)]
  | .refutedFalsePositive fid rid desc target =>
    .obj
      [ ("kind", .str "refuted-false-positive")
      , ("finding_id", .str fid.value)
      , ("run_id", .str rid.value)
      , ("description", .str desc)
      , ("rule_fix_target", encOpt (fun r => .str r.value) target) ]
  | .nonBlockingObservation fid rid note =>
    .obj
      [ ("kind", .str "non-blocking-observation")
      , ("finding_id", .str fid.value)
      , ("run_id", .str rid.value)
      , ("note", .str note) ]
  | .infrastructureFlake fid rid src desc =>
    .obj
      [ ("kind", .str "infrastructure-flake")
      , ("finding_id", .str fid.value)
      , ("run_id", .str rid.value)
      , ("flake_source", .str src)
      , ("description", .str desc) ]

def decGateFinding (v : JsonValue) : Except DecodeError GateFinding := do
  let es ← jsonObjectStrict "gate_finding" v
    ["kind", "finding", "finding_id", "run_id", "description", "rule_fix_target", "note", "flake_source"]
  match ← reqStr "gate_finding" es "kind" with
  | "confirmed-defect" =>
    .ok (.confirmedDefect (← decConfirmedDefectFinding (← reqField "gate_finding" es "finding")))
  | "refuted-false-positive" =>
    let fid ← FindingId.parse (← reqStr "gate_finding" es "finding_id")
    let rid ← RunId.parse (← reqStr "gate_finding" es "run_id")
    let desc ← reqStr "gate_finding" es "description"
    let tgt ← decOpt (decodeStringWith "repo_id" RepoId.parse) (optField es "rule_fix_target")
    .ok (.refutedFalsePositive fid rid desc tgt)
  | "non-blocking-observation" =>
    let fid ← FindingId.parse (← reqStr "gate_finding" es "finding_id")
    let rid ← RunId.parse (← reqStr "gate_finding" es "run_id")
    let note ← reqStr "gate_finding" es "note"
    .ok (.nonBlockingObservation fid rid note)
  | "infrastructure-flake" =>
    let fid ← FindingId.parse (← reqStr "gate_finding" es "finding_id")
    let rid ← RunId.parse (← reqStr "gate_finding" es "run_id")
    let src ← reqStr "gate_finding" es "flake_source"
    let desc ← reqStr "gate_finding" es "description"
    .ok (.infrastructureFlake fid rid src desc)
  | other => .error (errMsg "gate_finding" s!"unknown gate finding kind: {other}")

def encVerifyClaimStatus : VerifyClaimStatus → JsonValue
  | .pass e => .obj [("kind", .str "pass"), ("text", .str e)]
  | .fail e => .obj [("kind", .str "fail"), ("text", .str e)]
  | .machineChecked e => .obj [("kind", .str "machine-checked"), ("text", .str e)]
  | .argued e => .obj [("kind", .str "argued"), ("text", .str e)]
  | .assumed r => .obj [("kind", .str "assumed"), ("text", .str r)]
  | .openClaim r t => .obj [("kind", .str "open"), ("text", .str r), ("tracked_by", encOpt (fun p => .str p.value) t)]

def decVerifyClaimStatus (v : JsonValue) : Except DecodeError VerifyClaimStatus := do
  let es ← jsonObjectStrict "verify_claim_status" v ["kind", "text", "tracked_by"]
  let text ← reqStr "verify_claim_status" es "text"
  match ← reqStr "verify_claim_status" es "kind" with
  | "pass" => .ok (.pass text)
  | "fail" => .ok (.fail text)
  | "machine-checked" => .ok (.machineChecked text)
  | "argued" => .ok (.argued text)
  | "assumed" => .ok (.assumed text)
  | "open" =>
    let tracked ← decOpt (decodeStringWith "verified_blob_path" (fun s => VerifiedBlobPath.parse s true))
      (optField es "tracked_by")
    .ok (.openClaim text tracked)
  | other => .error (errMsg "verify_claim_status" s!"unknown verify claim kind: {other}")

def encVerifyVerdict : VerifyVerdict → JsonValue
  | .go cs _ => .obj [("kind", .str "go"), ("claims", encNel encVerifyClaimStatus cs)]
  | .noGo cs => .obj [("kind", .str "no-go"), ("claims", encList encVerifyClaimStatus cs)]
  | .inconclusive r => .obj [("kind", .str "inconclusive"), ("reason", .str r)]
  | .noSurface cs => .obj [("kind", .str "no-surface"), ("claims", encList encVerifyClaimStatus cs)]

def decVerifyVerdict (v : JsonValue) : Except DecodeError VerifyVerdict := do
  let es ← jsonObjectStrict "verify_verdict" v ["kind", "claims", "reason"]
  match ← reqStr "verify_verdict" es "kind" with
  | "go" => VerifyVerdict.mkGo (← reqNel "verify_verdict" es "claims" decVerifyClaimStatus)
  | "no-go" => .ok (.noGo (← reqList "verify_verdict" es "claims" decVerifyClaimStatus))
  | "inconclusive" => .ok (.inconclusive (← reqStr "verify_verdict" es "reason"))
  | "no-surface" => .ok (.noSurface (← reqList "verify_verdict" es "claims" decVerifyClaimStatus))
  | other => .error (errMsg "verify_verdict" s!"unknown verify verdict kind: {other}")

def encDeferralBound : DeferralBound → JsonValue
  | .guardBloat => .obj [("kind", .str "guard-bloat")]
  | .externalRealityLimit => .obj [("kind", .str "external-reality-limit")]
  | .proportionality => .obj [("kind", .str "proportionality")]
  | .pendingCrossRepoLanding r => .obj [("kind", .str "pending-cross-repo-landing"), ("tracking_ref", .str r.value)]

def decDeferralBound (v : JsonValue) : Except DecodeError DeferralBound := do
  let es ← jsonObjectStrict "deferral_bound" v ["kind", "tracking_ref"]
  match ← reqStr "deferral_bound" es "kind" with
  | "guard-bloat" => .ok .guardBloat
  | "external-reality-limit" => .ok .externalRealityLimit
  | "proportionality" => .ok .proportionality
  | "pending-cross-repo-landing" =>
    .ok (.pendingCrossRepoLanding (← TrackingRef.parse (← reqStr "deferral_bound" es "tracking_ref")))
  | other => .error (errMsg "deferral_bound" s!"unknown deferral bound kind: {other}")

def instanceClosureKindWire : InstanceClosure → String
  | .fixedBeforeLanding => "fixed-before-landing"
  | .scopedShippedException _ _ _ _ => "scoped-shipped-exception"

def formatInstanceClosureSummary : InstanceClosure → String
  | .fixedBeforeLanding => "fixed-before-landing"
  | .scopedShippedException _ _ rat _ => s!"scoped-shipped-exception ({rat.text})"

def encInstanceClosure : InstanceClosure → JsonValue
  | .fixedBeforeLanding => .obj [("kind", .str "fixed-before-landing")]
  | .scopedShippedException repo byRec rat changes =>
    .obj
      [ ("kind", .str "scoped-shipped-exception")
      , ("repo", .str repo.value)
      , ("approved_by", encPersistedAuthority byRec)
      , ("rationale", .str rat.text)
      , ("attributed_changes", encOccurrenceKey changes) ]

def decInstanceClosure (v : JsonValue) : Except DecodeError InstanceClosure := do
  let es ← jsonObjectStrict "instance_closure" v
    ["kind", "repo", "approved_by", "rationale", "attributed_changes"]
  match ← reqStr "instance_closure" es "kind" with
  | "fixed-before-landing" => .ok .fixedBeforeLanding
  | "scoped-shipped-exception" =>
    let repo ← RepoId.parse (← reqStr "instance_closure" es "repo")
    let byRec ← decPersistedAuthority (← reqField "instance_closure" es "approved_by")
    let rat ← NonVacuousRationale.parse (← reqStr "instance_closure" es "rationale")
    let changes ← decOccurrenceKey (← reqField "instance_closure" es "attributed_changes")
    .ok (.scopedShippedException repo byRec rat changes)
  | other => .error (errMsg "instance_closure" s!"unknown instance closure kind: {other}")

def formatDeferralBoundSummary : DeferralBound → String
  | .guardBloat => "guard-bloat"
  | .externalRealityLimit => "external-reality-limit"
  | .proportionality => "proportionality"
  | .pendingCrossRepoLanding r => s!"pending-cross-repo-landing:{r.value}"

def systemicClosureKindWire : SystemicClosure → String
  | .eliminatedUpstream _ _ _ _ => "eliminated-upstream"
  | .deferredWithinBounds _ _ _ => "deferred-within-bounds"
  | .ownerAcceptedRisk _ _ _ => "owner-accepted-risk"

def formatSystemicClosureSummary : SystemicClosure → String
  | .eliminatedUpstream _ forms _ sha =>
    let fs := String.intercalate "," (forms.toList.map EliminationForm.wireName)
    s!"eliminated-upstream (forms={fs}, landed_commit={sha.value})"
  | .deferredWithinBounds _ bounds _ =>
    let bs := String.intercalate "," (bounds.toList.map formatDeferralBoundSummary)
    s!"deferred-within-bounds (bounds={bs})"
  | .ownerAcceptedRisk _ _ rat =>
    s!"owner-accepted-risk ({rat.text})"

def encSystemicClosure : SystemicClosure → JsonValue
  | .eliminatedUpstream src forms cert sha =>
    .obj
      [ ("kind", .str "eliminated-upstream")
      , ("source", encDefectSource src)
      , ("forms", encNel (fun f => .str f.wireName) forms)
      , ("certified_by", encPersistedAuthority cert)
      , ("landed_commit", .str sha.value) ]
  | .deferredWithinBounds src bounds cert =>
    .obj
      [ ("kind", .str "deferred-within-bounds")
      , ("source", encDefectSource src)
      , ("bounds", encNel encDeferralBound bounds)
      , ("certified_by", encPersistedAuthority cert) ]
  | .ownerAcceptedRisk src acc rat =>
    .obj
      [ ("kind", .str "owner-accepted-risk")
      , ("source", encDefectSource src)
      , ("accepted_by", encPersistedAuthority acc)
      , ("rationale", .str rat.text) ]

def decSystemicClosure (v : JsonValue) : Except DecodeError SystemicClosure := do
  let es ← jsonObjectStrict "systemic_closure" v
    ["kind", "source", "forms", "certified_by", "landed_commit", "bounds", "accepted_by", "rationale"]
  let src ← decDefectSource (← reqField "systemic_closure" es "source")
  match ← reqStr "systemic_closure" es "kind" with
  | "eliminated-upstream" =>
    let forms ← reqNel "systemic_closure" es "forms" (decodeStringWith "elimination_form" EliminationForm.parse)
    let cert ← decPersistedAuthority (← reqField "systemic_closure" es "certified_by")
    let sha ← CommitSha.parse (← reqStr "systemic_closure" es "landed_commit")
    .ok (.eliminatedUpstream src forms cert sha)
  | "deferred-within-bounds" =>
    let bounds ← reqNel "systemic_closure" es "bounds" decDeferralBound
    let cert ← decPersistedAuthority (← reqField "systemic_closure" es "certified_by")
    .ok (.deferredWithinBounds src bounds cert)
  | "owner-accepted-risk" =>
    let acc ← decPersistedAuthority (← reqField "systemic_closure" es "accepted_by")
    let rat ← NonVacuousRationale.parse (← reqStr "systemic_closure" es "rationale")
    .ok (.ownerAcceptedRisk src acc rat)
  | other => .error (errMsg "systemic_closure" s!"unknown systemic closure kind: {other}")

def encDeferralExpiryTrigger : DeferralExpiryTrigger → JsonValue
  | .recurrenceOnDistinctChange o => .obj [("kind", .str "recurrence"), ("occurrence", encOccurrenceKey o)]
  | .repairIntroducedDefect o => .obj [("kind", .str "repair-introduced"), ("occurrence", encOccurrenceKey o)]
  | .chronicChurnBreach n t =>
    .obj [("kind", .str "chronic-churn"), ("unacknowledged_count", JsonValue.ofNat n), ("threshold", JsonValue.ofNat t)]

def decDeferralExpiryTrigger (v : JsonValue) : Except DecodeError DeferralExpiryTrigger := do
  let es ← jsonObjectStrict "deferral_expiry_trigger" v ["kind", "occurrence", "unacknowledged_count", "threshold"]
  match ← reqStr "deferral_expiry_trigger" es "kind" with
  | "recurrence" =>
    .ok (.recurrenceOnDistinctChange (← decOccurrenceKey (← reqField "deferral_expiry_trigger" es "occurrence")))
  | "repair-introduced" =>
    .ok (.repairIntroducedDefect (← decOccurrenceKey (← reqField "deferral_expiry_trigger" es "occurrence")))
  | "chronic-churn" =>
    .ok (.chronicChurnBreach
      (← reqNat "deferral_expiry_trigger" es "unacknowledged_count")
      (← reqNat "deferral_expiry_trigger" es "threshold"))
  | other => .error (errMsg "deferral_expiry_trigger" s!"unknown expiry trigger kind: {other}")

def encSM1State : SM1State → JsonValue
  | .defectDetected => .obj [("kind", .str "defect-detected")]
  | .eliminatedUpstream forms cert sha =>
    .obj
      [ ("kind", .str "eliminated-upstream")
      , ("forms", encNel (fun f => .str f.wireName) forms)
      , ("certified_by", encPersistedAuthority cert)
      , ("landed_commit", .str sha.value) ]
  | .eliminationFalsified forms occ =>
    .obj
      [ ("kind", .str "elimination-falsified")
      , ("prior_forms", encNel (fun f => .str f.wireName) forms)
      , ("falsifying_occurrence", encOccurrenceKey occ) ]
  | .deferredActive bounds cert occ =>
    .obj
      [ ("kind", .str "deferred-active")
      , ("bounds", encNel encDeferralBound bounds)
      , ("certified_by", encPersistedAuthority cert)
      , ("origin_occurrence", encOccurrenceKey occ) ]
  | .deferredExpired bounds trig =>
    .obj
      [ ("kind", .str "deferred-expired")
      , ("prior_bounds", encNel encDeferralBound bounds)
      , ("trigger", encDeferralExpiryTrigger trig) ]
  | .ownerAcceptedRisk acc rat =>
    .obj
      [ ("kind", .str "owner-accepted-risk")
      , ("accepted_by", encPersistedAuthority acc)
      , ("rationale", .str rat.text) ]
  | .reopenedByOwner prior byRec rat =>
    .obj
      [ ("kind", .str "reopened-by-owner")
      , ("prior_accepted_by", encPersistedAuthority prior)
      , ("reopened_by", encPersistedAuthority byRec)
      , ("reopen_rationale", .str rat.text) ]

def decSM1State (v : JsonValue) : Except DecodeError SM1State := do
  let es ← jsonObjectStrict "sm1_state" v
    [ "kind", "forms", "certified_by", "landed_commit", "prior_forms",
      "falsifying_occurrence", "bounds", "origin_occurrence", "prior_bounds",
      "trigger", "accepted_by", "rationale", "prior_accepted_by",
      "reopened_by", "reopen_rationale" ]
  match ← reqStr "sm1_state" es "kind" with
  | "defect-detected" => .ok .defectDetected
  | "eliminated-upstream" =>
    .ok (.eliminatedUpstream
      (← reqNel "sm1_state" es "forms" (decodeStringWith "elimination_form" EliminationForm.parse))
      (← decPersistedAuthority (← reqField "sm1_state" es "certified_by"))
      (← CommitSha.parse (← reqStr "sm1_state" es "landed_commit")))
  | "elimination-falsified" =>
    .ok (.eliminationFalsified
      (← reqNel "sm1_state" es "prior_forms" (decodeStringWith "elimination_form" EliminationForm.parse))
      (← decOccurrenceKey (← reqField "sm1_state" es "falsifying_occurrence")))
  | "deferred-active" =>
    .ok (.deferredActive
      (← reqNel "sm1_state" es "bounds" decDeferralBound)
      (← decPersistedAuthority (← reqField "sm1_state" es "certified_by"))
      (← decOccurrenceKey (← reqField "sm1_state" es "origin_occurrence")))
  | "deferred-expired" =>
    .ok (.deferredExpired
      (← reqNel "sm1_state" es "prior_bounds" decDeferralBound)
      (← decDeferralExpiryTrigger (← reqField "sm1_state" es "trigger")))
  | "owner-accepted-risk" =>
    .ok (.ownerAcceptedRisk
      (← decPersistedAuthority (← reqField "sm1_state" es "accepted_by"))
      (← NonVacuousRationale.parse (← reqStr "sm1_state" es "rationale")))
  | "reopened-by-owner" =>
    .ok (.reopenedByOwner
      (← decPersistedAuthority (← reqField "sm1_state" es "prior_accepted_by"))
      (← decPersistedAuthority (← reqField "sm1_state" es "reopened_by"))
      (← NonVacuousRationale.parse (← reqStr "sm1_state" es "reopen_rationale")))
  | other => .error (errMsg "sm1_state" s!"unknown SM1 state kind: {other}")

def encChurnWatermark (w : ChurnWatermark) : JsonValue :=
  .obj
    [ ("source", encDefectSource w.source)
    , ("acknowledged_count", JsonValue.ofNat w.acknowledgedCount)
    , ("acknowledged_by", encPersistedAuthority w.acknowledgedBy)
    , ("rationale", .str w.rationale.text) ]

def decChurnWatermark (v : JsonValue) : Except DecodeError ChurnWatermark := do
  let es ← jsonObjectStrict "churn_watermark" v ["source", "acknowledged_count", "acknowledged_by", "rationale"]
  .ok
    { source := ← decDefectSource (← reqField "churn_watermark" es "source")
      acknowledgedCount := ← reqNat "churn_watermark" es "acknowledged_count"
      acknowledgedBy := ← decPersistedAuthority (← reqField "churn_watermark" es "acknowledged_by")
      rationale := ← NonVacuousRationale.parse (← reqStr "churn_watermark" es "rationale") }

def encSM1Record (r : SM1Record) : JsonValue :=
  .obj
    [ ("source", encDefectSource r.source)
    , ("state", encSM1State r.state)
    , ("seen_occurrences", encNel encOccurrenceKey r.seenOccurrences)
    , ("repair_introduced_count", JsonValue.ofNat r.repairIntroducedCount)
    , ("watermark", encOpt encChurnWatermark r.watermark)
    , ("churn_threshold", JsonValue.ofNat r.churnThreshold) ]

def decSM1Record (v : JsonValue) : Except DecodeError SM1Record := do
  let es ← jsonObjectStrict "sm1_record" v
    ["source", "state", "seen_occurrences", "repair_introduced_count", "watermark", "churn_threshold"]
  let source ← decDefectSource (← reqField "sm1_record" es "source")
  let state ← decSM1State (← reqField "sm1_record" es "state")
  let seen ← reqNel "sm1_record" es "seen_occurrences" decOccurrenceKey
  let repCount ← reqNat "sm1_record" es "repair_introduced_count"
  let wm ← decOpt decChurnWatermark (optField es "watermark")
  let thresh ← reqNat "sm1_record" es "churn_threshold"
  if h : thresh >= 2 then
    .ok
      { source
        state
        seenOccurrences := seen
        repairIntroducedCount := repCount
        watermark := wm
        churnThreshold := thresh
        thresholdValid := h }
  else
    .error (.invalidThreshold thresh)

def encChangeDefect (d : ChangeDefect) : JsonValue :=
  .obj
    [ ("defect_id", .str d.defectId.value)
    , ("source", encDefectSource d.source)
    , ("attributed_changes", encOccurrenceKey d.attributedChanges)
    , ("root_causes", encNel encRootCause d.rootCauses)
    , ("content_key", .str d.contentKey)
    , ("description", .str d.description)
    , ("repair_introduced", .bool d.repairIntroduced)
    , ("detected_at_head", .str d.detectedAtHead.value)
    , ("instance_closure", encOpt encInstanceClosure d.instanceClosure)
    , ("systemic_closure", encOpt encSystemicClosure d.systemicClosure) ]

def decChangeDefect (v : JsonValue) : Except DecodeError ChangeDefect := do
  let es ← jsonObjectStrict "change_defect" v
    [ "defect_id", "source", "attributed_changes", "root_causes", "content_key",
      "description", "repair_introduced", "detected_at_head", "instance_closure",
      "systemic_closure" ]
  .ok
    { defectId := ← DefectId.parse (← reqStr "change_defect" es "defect_id")
      source := ← decDefectSource (← reqField "change_defect" es "source")
      attributedChanges := ← decOccurrenceKey (← reqField "change_defect" es "attributed_changes")
      rootCauses := ← reqNel "change_defect" es "root_causes" decRootCause
      contentKey := ← reqStr "change_defect" es "content_key"
      description := ← reqStr "change_defect" es "description"
      repairIntroduced := ← reqBool "change_defect" es "repair_introduced"
      detectedAtHead := ← CommitSha.parse (← reqStr "change_defect" es "detected_at_head")
      instanceClosure := ← decOpt decInstanceClosure (optField es "instance_closure")
      systemicClosure := ← decOpt decSystemicClosure (optField es "systemic_closure") }

def encGateEscape (e : GateEscape) : JsonValue :=
  .obj
    [ ("escape_id", .str e.escapeId.value)
    , ("repo", .str e.repo.value)
    , ("origin_changeset_id", .str e.originChangeSetId.value)
    , ("attributed_changes", encOccurrenceKey e.attributedChanges)
    , ("source", encDefectSource e.source)
    , ("description", .str e.description) ]

def decGateEscape (v : JsonValue) : Except DecodeError GateEscape := do
  let es ← jsonObjectStrict "gate_escape" v
    ["escape_id", "repo", "origin_changeset_id", "attributed_changes", "source", "description"]
  .ok
    { escapeId := ← DefectId.parse (← reqStr "gate_escape" es "escape_id")
      repo := ← RepoId.parse (← reqStr "gate_escape" es "repo")
      originChangeSetId := ← ChangeSetId.parse (← reqStr "gate_escape" es "origin_changeset_id")
      attributedChanges := ← decOccurrenceKey (← reqField "gate_escape" es "attributed_changes")
      source := ← decDefectSource (← reqField "gate_escape" es "source")
      description := ← reqStr "gate_escape" es "description" }

def encCheckStep (st : CheckStep) : JsonValue :=
  .str (checkStepWireName st)

def decCheckStep (v : JsonValue) : Except DecodeError CheckStep :=
  match v with
  | .str "rebase" => .ok .rebase
  | .str "review" => .ok .review
  | .str "document" => .ok .document
  | .str "verify" => .ok .verify
  | .str "lint" => .ok .lint
  | _ => .error (errMsg "check_step" "unknown check step")

def encTerminalOutcome : TerminalOutcomeKind → JsonValue
  | .cleanPass h pr =>
    .obj [("kind", .str "clean-pass"), ("published_head", .str h.value), ("pr_ref", encOpt (fun p => .str p.value) pr)]
  | .passedWithClosure h pr ov =>
    .obj
      [ ("kind", .str "passed-with-closure")
      , ("published_head", .str h.value)
      , ("pr_ref", encOpt (fun p => .str p.value) pr)
      , ("with_override", .bool ov) ]
  | .aborted r h =>
    .obj [("kind", .str "aborted"), ("reason", .str r), ("held_head", .str h.value)]

def decTerminalOutcome (v : JsonValue) : Except DecodeError TerminalOutcomeKind := do
  let es ← jsonObjectStrict "terminal_outcome" v ["kind", "published_head", "pr_ref", "with_override", "reason", "held_head"]
  match ← reqStr "terminal_outcome" es "kind" with
  | "clean-pass" =>
    .ok (.cleanPass
      (← CommitSha.parse (← reqStr "terminal_outcome" es "published_head"))
      (← decOpt (decodeStringWith "pr_ref" PullRequestRef.parse) (optField es "pr_ref")))
  | "passed-with-closure" =>
    .ok (.passedWithClosure
      (← CommitSha.parse (← reqStr "terminal_outcome" es "published_head"))
      (← decOpt (decodeStringWith "pr_ref" PullRequestRef.parse) (optField es "pr_ref"))
      (← reqBool "terminal_outcome" es "with_override"))
  | "aborted" =>
    .ok (.aborted
      (← reqStr "terminal_outcome" es "reason")
      (← CommitSha.parse (← reqStr "terminal_outcome" es "held_head")))
  | other => .error (errMsg "terminal_outcome" s!"unknown terminal outcome kind: {other}")

def encParkingReason : ParkingReason → JsonValue
  | .deferredExpired s => .obj [("kind", .str "deferred-expired"), ("source", encDefectSource s)]
  | .eliminationFalsified s => .obj [("kind", .str "elimination-falsified"), ("source", encDefectSource s)]
  | .reopenedByOwner s => .obj [("kind", .str "reopened-by-owner"), ("source", encDefectSource s)]
  | .chronicChurn s => .obj [("kind", .str "chronic-churn"), ("source", encDefectSource s)]
  | .recurrenceOwnerResolution s => .obj [("kind", .str "recurrence-owner-resolution"), ("source", encDefectSource s)]
  | .scopedShippedExceptionApproval d => .obj [("kind", .str "scoped-shipped-exception-approval"), ("defect_id", .str d.value)]
  | .ownerAcceptedRiskApproval s => .obj [("kind", .str "owner-accepted-risk-approval"), ("source", encDefectSource s)]
  | .missingTwoPartClosure d => .obj [("kind", .str "missing-two-part-closure"), ("defect_id", .str d.value)]
  | .boundedEffortExhausted st => .obj [("kind", .str "bounded-effort-exhausted"), ("step", encCheckStep st)]
  | .autoFixBudgetExhausted st => .obj [("kind", .str "auto-fix-budget-exhausted"), ("step", encCheckStep st)]
  | .externalFixRequired st d => .obj [("kind", .str "external-fix-required"), ("step", encCheckStep st), ("detail", .str d)]
  | .protectedPathModified ps => .obj [("kind", .str "protected-path-modified"), ("paths", encNel JsonValue.str ps)]
  | .cleanVerifyNoSurface r => .obj [("kind", .str "clean-verify-no-surface"), ("reason", .str r)]
  | .verifyInconclusive r => .obj [("kind", .str "verify-inconclusive"), ("reason", .str r)]
  | .verifyUntrackedOpenClaim r => .obj [("kind", .str "verify-untracked-open-claim"), ("reason", .str r)]
  | .checkerProtocolViolation st d => .obj [("kind", .str "checker-protocol-violation"), ("step", encCheckStep st), ("detail", .str d)]
  | .unresolvedInfrastructureFlake st s => .obj [("kind", .str "unresolved-infrastructure-flake"), ("step", encCheckStep st), ("flake_source", .str s)]
  | .forgeCIBlocking d => .obj [("kind", .str "forge-ci-blocking"), ("detail", .str d)]
  | .pushSafetyBlocked d => .obj [("kind", .str "push-safety-blocked"), ("detail", .str d)]

def decParkingReason (v : JsonValue) : Except DecodeError ParkingReason := do
  let es ← jsonObjectStrict "parking_reason" v
    ["kind", "source", "defect_id", "step", "detail", "paths", "reason", "flake_source"]
  match ← reqStr "parking_reason" es "kind" with
  | "deferred-expired" => .ok (.deferredExpired (← decDefectSource (← reqField "parking_reason" es "source")))
  | "elimination-falsified" => .ok (.eliminationFalsified (← decDefectSource (← reqField "parking_reason" es "source")))
  | "reopened-by-owner" => .ok (.reopenedByOwner (← decDefectSource (← reqField "parking_reason" es "source")))
  | "chronic-churn" => .ok (.chronicChurn (← decDefectSource (← reqField "parking_reason" es "source")))
  | "recurrence-owner-resolution" => .ok (.recurrenceOwnerResolution (← decDefectSource (← reqField "parking_reason" es "source")))
  | "scoped-shipped-exception-approval" => .ok (.scopedShippedExceptionApproval (← DefectId.parse (← reqStr "parking_reason" es "defect_id")))
  | "owner-accepted-risk-approval" => .ok (.ownerAcceptedRiskApproval (← decDefectSource (← reqField "parking_reason" es "source")))
  | "missing-two-part-closure" => .ok (.missingTwoPartClosure (← DefectId.parse (← reqStr "parking_reason" es "defect_id")))
  | "bounded-effort-exhausted" => .ok (.boundedEffortExhausted (← decCheckStep (← reqField "parking_reason" es "step")))
  | "auto-fix-budget-exhausted" => .ok (.autoFixBudgetExhausted (← decCheckStep (← reqField "parking_reason" es "step")))
  | "external-fix-required" =>
    .ok (.externalFixRequired (← decCheckStep (← reqField "parking_reason" es "step")) (← reqStr "parking_reason" es "detail"))
  | "protected-path-modified" =>
    .ok (.protectedPathModified (← reqNel "parking_reason" es "paths" (decodeStringWith "path" Except.ok)))
  | "clean-verify-no-surface" => .ok (.cleanVerifyNoSurface (← reqStr "parking_reason" es "reason"))
  | "verify-inconclusive" => .ok (.verifyInconclusive (← reqStr "parking_reason" es "reason"))
  | "verify-untracked-open-claim" => .ok (.verifyUntrackedOpenClaim (← reqStr "parking_reason" es "reason"))
  | "checker-protocol-violation" =>
    .ok (.checkerProtocolViolation (← decCheckStep (← reqField "parking_reason" es "step")) (← reqStr "parking_reason" es "detail"))
  | "unresolved-infrastructure-flake" =>
    .ok (.unresolvedInfrastructureFlake (← decCheckStep (← reqField "parking_reason" es "step")) (← reqStr "parking_reason" es "flake_source"))
  | "forge-ci-blocking" => .ok (.forgeCIBlocking (← reqStr "parking_reason" es "detail"))
  | "push-safety-blocked" => .ok (.pushSafetyBlocked (← reqStr "parking_reason" es "detail"))
  | other => .error (errMsg "parking_reason" s!"unknown parking reason kind: {other}")

def encParkedResumeTarget : ParkedResumeTarget → JsonValue
  | .clearVerifyNoSurface h rem =>
    .obj [("kind", .str "clear-verify-no-surface"), ("head_sha", .str h.value), ("pending_recheck", encList encCheckStep rem)]
  | .resumeWorktreePrepare h =>
    .obj [("kind", .str "resume-worktree-prepare"), ("submitted_head", .str h.value)]
  | .resumeResweepPrepare ph th rem st =>
    .obj
      [ ("kind", .str "resume-resweep-prepare")
      , ("parked_head", .str ph.value)
      , ("target_head", .str th.value)
      , ("pending_recheck", encList encCheckStep rem)
      , ("repair_step", encCheckStep st) ]
  | .resumeTwoPartClosure h rem =>
    .obj [("kind", .str "resume-two-part-closure"), ("head_sha", .str h.value), ("pending_recheck", encList encCheckStep rem)]
  | .resumeSweepStep st h rem =>
    .obj [("kind", .str "resume-sweep-step"), ("step", encCheckStep st), ("head_sha", .str h.value), ("pending_recheck", encList encCheckStep rem)]
  | .resumePublish h =>
    .obj [("kind", .str "resume-publish"), ("head_sha", .str h.value)]
  | .resumeCI h pr =>
    .obj [("kind", .str "resume-ci"), ("head_sha", .str h.value), ("pr_ref", .str pr.value)]
  | .resumeCleanup out =>
    .obj [("kind", .str "resume-cleanup"), ("outcome", encTerminalOutcome out)]

def decParkedResumeTarget (v : JsonValue) : Except DecodeError ParkedResumeTarget := do
  let es ← jsonObjectStrict "parked_resume_target" v
    ["kind", "head_sha", "pending_recheck", "submitted_head", "parked_head", "target_head", "repair_step", "step", "pr_ref", "outcome"]
  match ← reqStr "parked_resume_target" es "kind" with
  | "clear-verify-no-surface" =>
    .ok (.clearVerifyNoSurface
      (← CommitSha.parse (← reqStr "parked_resume_target" es "head_sha"))
      (← reqList "parked_resume_target" es "pending_recheck" decCheckStep))
  | "resume-worktree-prepare" =>
    .ok (.resumeWorktreePrepare (← CommitSha.parse (← reqStr "parked_resume_target" es "submitted_head")))
  | "resume-resweep-prepare" =>
    .ok (.resumeResweepPrepare
      (← CommitSha.parse (← reqStr "parked_resume_target" es "parked_head"))
      (← CommitSha.parse (← reqStr "parked_resume_target" es "target_head"))
      (← reqList "parked_resume_target" es "pending_recheck" decCheckStep)
      (← decCheckStep (← reqField "parked_resume_target" es "repair_step")))
  | "resume-two-part-closure" =>
    .ok (.resumeTwoPartClosure
      (← CommitSha.parse (← reqStr "parked_resume_target" es "head_sha"))
      (← reqList "parked_resume_target" es "pending_recheck" decCheckStep))
  | "resume-sweep-step" =>
    .ok (.resumeSweepStep
      (← decCheckStep (← reqField "parked_resume_target" es "step"))
      (← CommitSha.parse (← reqStr "parked_resume_target" es "head_sha"))
      (← reqList "parked_resume_target" es "pending_recheck" decCheckStep))
  | "resume-publish" =>
    .ok (.resumePublish (← CommitSha.parse (← reqStr "parked_resume_target" es "head_sha")))
  | "resume-ci" =>
    .ok (.resumeCI
      (← CommitSha.parse (← reqStr "parked_resume_target" es "head_sha"))
      (← PullRequestRef.parse (← reqStr "parked_resume_target" es "pr_ref")))
  | "resume-cleanup" =>
    .ok (.resumeCleanup (← decTerminalOutcome (← reqField "parked_resume_target" es "outcome")))
  | other => .error (errMsg "parked_resume_target" s!"unknown parked resume target kind: {other}")

def encAgentTurnKind : AgentTurnKind → JsonValue
  | .readOnlyReview => .obj [("kind", .str "read-only-review")]
  | .readOnlyVerify => .obj [("kind", .str "read-only-verify")]
  | .readOnlyDocument => .obj [("kind", .str "read-only-document")]
  | .readOnlyLint => .obj [("kind", .str "read-only-lint")]
  | .readOnlyRca => .obj [("kind", .str "read-only-rca")]
  | .fixerRepair st fx =>
    .obj [("kind", .str "fixer-repair"), ("step", encCheckStep st), ("fixer_actor", .str fx.value)]

def decAgentTurnKind (v : JsonValue) : Except DecodeError AgentTurnKind := do
  let es ← jsonObjectStrict "agent_turn_kind" v ["kind", "step", "fixer_actor"]
  match ← reqStr "agent_turn_kind" es "kind" with
  | "read-only-review" => .ok .readOnlyReview
  | "read-only-verify" => .ok .readOnlyVerify
  | "read-only-document" => .ok .readOnlyDocument
  | "read-only-lint" => .ok .readOnlyLint
  | "read-only-rca" => .ok .readOnlyRca
  | "fixer-repair" =>
    .ok (.fixerRepair
      (← decCheckStep (← reqField "agent_turn_kind" es "step"))
      (← ActorId.parse (← reqStr "agent_turn_kind" es "fixer_actor")))
  | other => .error (errMsg "agent_turn_kind" s!"unknown agent turn kind: {other}")

def encNeutralizationDecision (d : NeutralizationDecision) : JsonValue :=
  match d.kind with
  | .isolatedEmptyTempCwd rel flags =>
    .obj
      [ ("kind", .str "isolated-empty-temp-cwd")
      , ("target_worktree_rel", .str rel)
      , ("allowlisted_flags", encList JsonValue.str flags) ]
  | .standardWorktreeTurn flags =>
    .obj
      [ ("kind", .str "standard-worktree-turn")
      , ("allowlisted_flags", encList JsonValue.str flags) ]

def decNeutralizationDecision (v : JsonValue) : Except DecodeError NeutralizationDecision := do
  let es ← jsonObjectStrict "neutralization_decision" v ["kind", "target_worktree_rel", "allowlisted_flags"]
  let flags ← reqStrList "neutralization_decision" es "allowlisted_flags"
  match ← reqStr "neutralization_decision" es "kind" with
  | "isolated-empty-temp-cwd" =>
    let rel ← reqStr "neutralization_decision" es "target_worktree_rel"
    decideAgentNeutralization
      { disableProjectSettings := true
        turnKind := .readOnlyReview
        hasIsolatedEmptyCwd := true
        cwdInsideTargetRepo := false
        ancestorHasWorkspaceMarker := false
        detectedAncestorMarkers := []
        usesCheckoutOverlay := false
        isResumedSession := false
        hasNonAllowlistedFlag := false
        targetWorktreeRel := rel
        allowlistedFlags := flags }
  | "standard-worktree-turn" =>
    decideAgentNeutralization
      { disableProjectSettings := false
        turnKind := .readOnlyReview
        hasIsolatedEmptyCwd := false
        cwdInsideTargetRepo := true
        ancestorHasWorkspaceMarker := false
        detectedAncestorMarkers := []
        usesCheckoutOverlay := false
        isResumedSession := false
        hasNonAllowlistedFlag := false
        targetWorktreeRel := ""
        allowlistedFlags := flags }
  | other => .error (errMsg "neutralization_decision" s!"unknown neutralization kind: {other}")

def encAgentInvocationSpec (s : AgentInvocationSpec) : JsonValue :=
  .obj
    [ ("run_id", .str s.runId.value)
    , ("turn_kind", encAgentTurnKind s.turnKind)
    , ("neutralization", encNeutralizationDecision s.neutralization)
    , ("head_sha", .str s.headSha.value)
    , ("change_intents", encList (fun (cid, i) => .obj [("change_id", .str cid.value), ("intent", .str i.text)]) s.changeIntents)
    , ("fast_path_allowed", .bool s.fastPathAllowed) ]

def decAgentInvocationSpec (v : JsonValue) : Except DecodeError AgentInvocationSpec := do
  let es ← jsonObjectStrict "agent_invocation_spec" v
    ["run_id", "turn_kind", "neutralization", "head_sha", "change_intents", "fast_path_allowed"]
  let intents ← reqList "agent_invocation_spec" es "change_intents" fun item => do
    let ies ← jsonObjectStrict "change_intent" item ["change_id", "intent"]
    let cid ← ChangeId.parse (← reqStr "change_intent" ies "change_id")
    let intent ← NonVacuousIntent.parse (← reqStr "change_intent" ies "intent")
    .ok (cid, intent)
  .ok
    { runId := ← RunId.parse (← reqStr "agent_invocation_spec" es "run_id")
      turnKind := ← decAgentTurnKind (← reqField "agent_invocation_spec" es "turn_kind")
      neutralization := ← decNeutralizationDecision (← reqField "agent_invocation_spec" es "neutralization")
      headSha := ← CommitSha.parse (← reqStr "agent_invocation_spec" es "head_sha")
      changeIntents := intents
      fastPathAllowed := ← reqBool "agent_invocation_spec" es "fast_path_allowed" }

def encForgePRInfo (p : ForgePRInfo) : JsonValue :=
  .obj [("pr_ref", .str p.prRef.value), ("branch", .str p.branch), ("live_base_branch", .str p.liveBaseBranch)]

def decForgePRInfo (v : JsonValue) : Except DecodeError ForgePRInfo := do
  let es ← jsonObjectStrict "forge_pr_info" v ["pr_ref", "branch", "live_base_branch"]
  .ok
    { prRef := ← PullRequestRef.parse (← reqStr "forge_pr_info" es "pr_ref")
      branch := ← reqStr "forge_pr_info" es "branch"
      liveBaseBranch := ← reqStr "forge_pr_info" es "live_base_branch" }

def encForgeCIOutcome : ForgeCIOutcome → JsonValue
  | .checksPassed sha => .obj [("kind", .str "checks-passed"), ("head_sha", .str sha.value)]
  | .noCiConfigured sha => .obj [("kind", .str "no-ci-configured"), ("head_sha", .str sha.value)]
  | .emptyChecksRefused sha => .obj [("kind", .str "empty-checks-refused"), ("head_sha", .str sha.value)]
  | .checksPending sha => .obj [("kind", .str "checks-pending"), ("head_sha", .str sha.value)]
  | .checksFailed sha fs =>
    .obj [("kind", .str "checks-failed"), ("head_sha", .str sha.value), ("failed_names", encNel JsonValue.str fs)]
  | .reviewBotParked sha app =>
    .obj [("kind", .str "review-bot-parked"), ("head_sha", .str sha.value), ("bot_app_name", .str app)]

def decForgeCIOutcome (v : JsonValue) : Except DecodeError ForgeCIOutcome := do
  let es ← jsonObjectStrict "forge_ci_outcome" v ["kind", "head_sha", "failed_names", "bot_app_name"]
  let sha ← CommitSha.parse (← reqStr "forge_ci_outcome" es "head_sha")
  match ← reqStr "forge_ci_outcome" es "kind" with
  | "checks-passed" => .ok (.checksPassed sha)
  | "no-ci-configured" => .ok (.noCiConfigured sha)
  | "empty-checks-refused" => .ok (.emptyChecksRefused sha)
  | "checks-pending" => .ok (.checksPending sha)
  | "checks-failed" =>
    .ok (.checksFailed sha (← reqNel "forge_ci_outcome" es "failed_names" (decodeStringWith "name" Except.ok)))
  | "review-bot-parked" =>
    .ok (.reviewBotParked sha (← reqStr "forge_ci_outcome" es "bot_app_name"))
  | other => .error (errMsg "forge_ci_outcome" s!"unknown forge CI outcome kind: {other}")

def escapeGlobLiteralChar (c : Char) : String :=
  match c with
  | '[' => "[[]"
  | ']' => "[]]"
  | '{' => "[{]"
  | '}' => "[}]"
  | '*' => "[*]"
  | '?' => "[?]"
  | _ => String.singleton c

def escapeGlobLiteralPath (path : String) : String :=
  let segs := (path.splitOn "/").filter (fun s => !s.isEmpty && s != ".")
  let escapedSegs := segs.map fun seg =>
    String.intercalate "" (seg.toList.map escapeGlobLiteralChar)
  String.intercalate "/" escapedSegs

def encReviewStepReport (r : ReviewStepReport) (policyIgnorePatterns : List String := []) : JsonValue :=
  let hints :=
    if !policyIgnorePatterns.isEmpty then policyIgnorePatterns
    else
      ((r.allChangedPaths.toList.filter fun p => !r.trustedReviewablePaths.contains p).map
        escapeGlobLiteralPath).filter (fun p => !p.isEmpty)
  .obj
    [ ("head_sha", .str r.headSha.value)
    , ("reviewed_paths", encList JsonValue.str r.reviewedPaths)
    , ("all_changed_paths", encNel JsonValue.str r.allChangedPaths)
    , ("trusted_reviewable_paths", encList JsonValue.str r.trustedReviewablePaths)
    , ("findings", encList encGateFinding r.findings)
    , ("policy_ignore_patterns", encList JsonValue.str hints) ]

def decReviewStepReport (v : JsonValue) : Except DecodeError ReviewStepReport := do
  let es ← jsonObjectStrict "review_step_report" v
    ["head_sha", "reviewed_paths", "all_changed_paths", "trusted_reviewable_paths", "findings", "policy_ignore_patterns"]
  let headSha ← CommitSha.parse (← reqStr "review_step_report" es "head_sha")
  let reviewedPaths ← reqStrList "review_step_report" es "reviewed_paths"
  let allChangedNel ← reqNel "review_step_report" es "all_changed_paths" (decodeStringWith "path" Except.ok)
  let expectedReviewable ← reqStrList "review_step_report" es "trusted_reviewable_paths"
  let findings ← reqList "review_step_report" es "findings" decGateFinding
  let ignoreHints ← reqStrList "review_step_report" es "policy_ignore_patterns"
  let tmpRepo ← RepoId.parse "vandv/review-rehydrate"
  let tmpSha ← CommitSha.parse "1111111111111111111111111111111111111111"
  let tmpDig ← PolicyDigest.parse "rehydrate"
  let tmpPol ← TrustedPolicySnapshot.construct true tmpRepo "main" tmpSha tmpDig
    false ⟨none, none, none, none⟩ .allow .park defaultNoSurfaceFastPath .allow false
    1 1 ignoreHints [] false none none true false [] true false .rebase defaultAutoFixBudgets 2
  let rep ← ReviewStepReport.construct tmpPol headSha reviewedPaths allChangedNel.toList findings
  if rep.trustedReviewablePaths != expectedReviewable ||
     rep.allChangedPaths != allChangedNel ||
     rep.reviewedPaths != reviewedPaths then
    .error (errMsg "review_step_report" "reconstructed review report paths do not match persisted fields")
  else
    .ok rep

def encVerifyStepReport (r : VerifyStepReport) : JsonValue :=
  .obj
    [ ("head_sha", .str r.headSha.value)
    , ("verdict", encVerifyVerdict r.verdict)
    , ("findings", encList encGateFinding r.findings)
    , ("unexpected_tests_detected", .bool r.unexpectedTestsDetected) ]

def decVerifyStepReport (v : JsonValue) : Except DecodeError VerifyStepReport := do
  let es ← jsonObjectStrict "verify_step_report" v
    ["head_sha", "verdict", "findings", "unexpected_tests_detected"]
  .ok
    { headSha := ← CommitSha.parse (← reqStr "verify_step_report" es "head_sha")
      verdict := ← decVerifyVerdict (← reqField "verify_step_report" es "verdict")
      findings := ← reqList "verify_step_report" es "findings" decGateFinding
      unexpectedTestsDetected := ← reqBool "verify_step_report" es "unexpected_tests_detected" }

def encGateEntryRequest (r : GateEntryRequest) : JsonValue :=
  .obj
    [ ("repo", .str r.repo.value)
    , ("changeset_id", .str r.changeSetId.value)
    , ("run_id", .str r.runId.value)
    , ("branch", encBranchRef r.branch)
    , ("changes", encNel encChangeRecord r.changes)
    , ("ownership", encRepoOwnership r.ownership)
    , ("submitted_head", .str r.submittedHead.value)
    , ("closing_refs", encList JsonValue.str r.closingRefs) ]

def decGateEntryRequest (v : JsonValue) : Except DecodeError GateEntryRequest := do
  let es ← jsonObjectStrict "gate_entry_request" v
    ["repo", "changeset_id", "run_id", "branch", "changes", "ownership", "submitted_head", "closing_refs"]
  .ok
    { repo := ← RepoId.parse (← reqStr "gate_entry_request" es "repo")
      changeSetId := ← ChangeSetId.parse (← reqStr "gate_entry_request" es "changeset_id")
      runId := ← RunId.parse (← reqStr "gate_entry_request" es "run_id")
      branch := ← decBranchRef (← reqField "gate_entry_request" es "branch")
      changes := ← reqNel "gate_entry_request" es "changes" decChangeRecord
      ownership := ← decRepoOwnership (← reqField "gate_entry_request" es "ownership")
      submittedHead := ← CommitSha.parse (← reqStr "gate_entry_request" es "submitted_head")
      closingRefs := ← reqStrList "gate_entry_request" es "closing_refs" }

def encodeEffectCommand : EffectCommand → JsonValue
  | .loadTrustedPolicy repo defBr =>
    .obj [("kind", .str "load-trusted-policy"), ("repo", .str repo.value), ("default_branch", .str defBr)]
  | .prepareWorktree rid repo br head =>
    .obj [("kind", .str "prepare-worktree"), ("run_id", .str rid.value), ("repo", .str repo.value), ("branch", encBranchRef br), ("submitted_head", .str head.value)]
  | .prepareResweepWorktree rid repo br parkedHead newHead =>
    .obj
      [ ("kind", .str "prepare-resweep-worktree")
      , ("run_id", .str rid.value)
      , ("repo", .str repo.value)
      , ("branch", encBranchRef br)
      , ("parked_head", .str parkedHead.value)
      , ("new_head", .str newHead.value) ]
  | .invokeNeutralizedAgent spec =>
    .obj [("kind", .str "invoke-neutralized-agent"), ("spec", encAgentInvocationSpec spec)]
  | .runTrustedCommand rid st cmd =>
    .obj [("kind", .str "run-trusted-command"), ("run_id", .str rid.value), ("step", encCheckStep st), ("command", .str cmd)]
  | .verifyUpstreamCommit rid repo src landed target =>
    .obj
      [ ("kind", .str "verify-upstream-commit")
      , ("run_id", .str rid.value)
      , ("repo", .str repo.value)
      , ("source", encDefectSource src)
      , ("landed_commit", .str landed.value)
      , ("target_head", .str target.value) ]
  | .preparePublishFacts rid repo br head =>
    .obj [("kind", .str "prepare-publish-facts"), ("run_id", .str rid.value), ("repo", .str repo.value), ("branch", encBranchRef br), ("head_sha", .str head.value)]
  | .writePrePushAttestation rid pr head =>
    .obj [("kind", .str "write-pre-push-attestation"), ("run_id", .str rid.value), ("pr_ref", .str pr.value), ("proposed_head", .str head.value)]
  | .pushWithSafety rid w =>
    .obj [("kind", .str "push-with-safety"), ("run_id", .str rid.value), ("witness", encPushSafetyWitness w)]
  | .publishPullRequest rid br base head closes =>
    .obj
      [ ("kind", .str "publish-pull-request")
      , ("run_id", .str rid.value)
      , ("branch", encBranchRef br)
      , ("effective_base_branch", .str base)
      , ("head_sha", .str head.value)
      , ("closing_refs", encList JsonValue.str closes) ]
  | .pollForgeCI rid pr head =>
    .obj [("kind", .str "poll-forge-ci"), ("run_id", .str rid.value), ("pr_ref", .str pr.value), ("head_sha", .str head.value)]
  | .cleanupWorktree rid wt =>
    .obj [("kind", .str "cleanup-worktree"), ("run_id", .str rid.value), ("worktree_id", .str wt)]

def decodeEffectCommand (v : JsonValue) : Except DecodeError EffectCommand := do
  let es ← jsonObjectStrict "effect_command" v
    [ "kind", "repo", "default_branch", "run_id", "branch", "submitted_head",
      "parked_head", "new_head", "spec", "step", "command", "source",
      "landed_commit", "target_head", "head_sha", "pr_ref", "proposed_head",
      "witness", "effective_base_branch", "closing_refs", "worktree_id" ]
  match ← reqStr "effect_command" es "kind" with
  | "load-trusted-policy" =>
    .ok (.loadTrustedPolicy
      (← RepoId.parse (← reqStr "effect_command" es "repo"))
      (← reqStr "effect_command" es "default_branch"))
  | "prepare-worktree" =>
    .ok (.prepareWorktree
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← RepoId.parse (← reqStr "effect_command" es "repo"))
      (← decBranchRef (← reqField "effect_command" es "branch"))
      (← CommitSha.parse (← reqStr "effect_command" es "submitted_head")))
  | "prepare-resweep-worktree" =>
    .ok (.prepareResweepWorktree
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← RepoId.parse (← reqStr "effect_command" es "repo"))
      (← decBranchRef (← reqField "effect_command" es "branch"))
      (← CommitSha.parse (← reqStr "effect_command" es "parked_head"))
      (← CommitSha.parse (← reqStr "effect_command" es "new_head")))
  | "invoke-neutralized-agent" =>
    .ok (.invokeNeutralizedAgent (← decAgentInvocationSpec (← reqField "effect_command" es "spec")))
  | "run-trusted-command" =>
    .ok (.runTrustedCommand
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← decCheckStep (← reqField "effect_command" es "step"))
      (← reqStr "effect_command" es "command"))
  | "verify-upstream-commit" =>
    .ok (.verifyUpstreamCommit
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← RepoId.parse (← reqStr "effect_command" es "repo"))
      (← decDefectSource (← reqField "effect_command" es "source"))
      (← CommitSha.parse (← reqStr "effect_command" es "landed_commit"))
      (← CommitSha.parse (← reqStr "effect_command" es "target_head")))
  | "prepare-publish-facts" =>
    .ok (.preparePublishFacts
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← RepoId.parse (← reqStr "effect_command" es "repo"))
      (← decBranchRef (← reqField "effect_command" es "branch"))
      (← CommitSha.parse (← reqStr "effect_command" es "head_sha")))
  | "write-pre-push-attestation" =>
    .ok (.writePrePushAttestation
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← PullRequestRef.parse (← reqStr "effect_command" es "pr_ref"))
      (← CommitSha.parse (← reqStr "effect_command" es "proposed_head")))
  | "push-with-safety" =>
    .ok (.pushWithSafety
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← decPushSafetyWitness (← reqField "effect_command" es "witness")))
  | "publish-pull-request" =>
    .ok (.publishPullRequest
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← decBranchRef (← reqField "effect_command" es "branch"))
      (← reqStr "effect_command" es "effective_base_branch")
      (← CommitSha.parse (← reqStr "effect_command" es "head_sha"))
      (← reqStrList "effect_command" es "closing_refs"))
  | "poll-forge-ci" =>
    .ok (.pollForgeCI
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← PullRequestRef.parse (← reqStr "effect_command" es "pr_ref"))
      (← CommitSha.parse (← reqStr "effect_command" es "head_sha")))
  | "cleanup-worktree" =>
    .ok (.cleanupWorktree
      (← RunId.parse (← reqStr "effect_command" es "run_id"))
      (← reqStr "effect_command" es "worktree_id"))
  | other => .error (errMsg "effect_command" s!"unknown effect command kind: {other}")

def encodePendingEffect (p : PendingEffect) : JsonValue :=
  .obj [("idempotency_key", encIdempotencyKey p.idempotencyKey), ("command", encodeEffectCommand p.command)]

def decodePendingEffect (v : JsonValue) : Except DecodeError PendingEffect := do
  let es ← jsonObjectStrict "pending_effect" v ["idempotency_key", "command"]
  .ok
    { idempotencyKey := ← decIdempotencyKey (← reqField "pending_effect" es "idempotency_key")
      command := ← decodeEffectCommand (← reqField "pending_effect" es "command") }

def encEffectResumeTarget : EffectResumeTarget → JsonValue
  | .afterPolicyLoad => .obj [("kind", .str "after-policy-load")]
  | .afterWorktreePrepare => .obj [("kind", .str "after-worktree-prepare")]
  | .afterResweepWorktree parkedHead newHead rem repairStep =>
    .obj
      [ ("kind", .str "after-resweep-worktree")
      , ("parked_head", .str parkedHead.value)
      , ("new_head", .str newHead.value)
      , ("pending_recheck", encList encCheckStep rem)
      , ("repair_step", encCheckStep repairStep) ]
  | .afterRebase base rem =>
    .obj [("kind", .str "after-rebase"), ("base_head", .str base.value), ("pending_recheck", encList encCheckStep rem)]
  | .afterRepairCommit base rem fx =>
    .obj [("kind", .str "after-repair-commit"), ("base_head", .str base.value), ("next_recheck", encList encCheckStep rem), ("fixer_actor", .str fx.value)]
  | .afterVerifyUpstreamCommit src forms sha cert ack h rem =>
    .obj
      [ ("kind", .str "after-verify-upstream-commit")
      , ("source", encDefectSource src)
      , ("forms", encNel (fun f => .str f.wireName) forms)
      , ("landed_commit", .str sha.value)
      , ("certifier", encPersistedAuthority cert)
      , ("churn_ack", encOpt (fun r => .str r.text) ack)
      , ("head_sha", .str h.value)
      , ("pending_recheck", encList encCheckStep rem) ]
  | .afterPublishFacts h => .obj [("kind", .str "after-publish-facts"), ("head_sha", .str h.value)]
  | .afterPrePushAttestation plan pr base =>
    .obj [("kind", .str "after-pre-push-attestation"), ("plan", encPrePushSafetyPlan plan), ("expected_pr", .str pr.value), ("effective_base_branch", .str base)]
  | .afterPush head base pr =>
    .obj [("kind", .str "after-push"), ("proposed_head", .str head.value), ("effective_base_branch", .str base), ("existing_pr", encOpt (fun p => .str p.value) pr)]
  | .afterPublishPR h => .obj [("kind", .str "after-publish-pr"), ("head_sha", .str h.value)]
  | .afterCleanup out => .obj [("kind", .str "after-cleanup"), ("outcome", encTerminalOutcome out)]

def decEffectResumeTarget (v : JsonValue) : Except DecodeError EffectResumeTarget := do
  let es ← jsonObjectStrict "effect_resume_target" v
    [ "kind", "base_head", "parked_head", "new_head", "pending_recheck",
      "next_recheck", "repair_step", "fixer_actor",
      "source", "forms", "landed_commit", "certifier", "churn_ack", "head_sha",
      "plan", "expected_pr", "effective_base_branch", "proposed_head",
      "existing_pr", "outcome" ]
  match ← reqStr "effect_resume_target" es "kind" with
  | "after-policy-load" => .ok .afterPolicyLoad
  | "after-worktree-prepare" => .ok .afterWorktreePrepare
  | "after-resweep-worktree" =>
    .ok (.afterResweepWorktree
      (← CommitSha.parse (← reqStr "effect_resume_target" es "parked_head"))
      (← CommitSha.parse (← reqStr "effect_resume_target" es "new_head"))
      (← reqList "effect_resume_target" es "pending_recheck" decCheckStep)
      (← decCheckStep (← reqField "effect_resume_target" es "repair_step")))
  | "after-rebase" =>
    .ok (.afterRebase
      (← CommitSha.parse (← reqStr "effect_resume_target" es "base_head"))
      (← reqList "effect_resume_target" es "pending_recheck" decCheckStep))
  | "after-repair-commit" =>
    .ok (.afterRepairCommit
      (← CommitSha.parse (← reqStr "effect_resume_target" es "base_head"))
      (← reqList "effect_resume_target" es "next_recheck" decCheckStep)
      (← ActorId.parse (← reqStr "effect_resume_target" es "fixer_actor")))
  | "after-verify-upstream-commit" =>
    .ok (.afterVerifyUpstreamCommit
      (← decDefectSource (← reqField "effect_resume_target" es "source"))
      (← reqNel "effect_resume_target" es "forms" (decodeStringWith "elimination_form" EliminationForm.parse))
      (← CommitSha.parse (← reqStr "effect_resume_target" es "landed_commit"))
      (← decPersistedAuthority (← reqField "effect_resume_target" es "certifier"))
      (← decOpt (decodeStringWith "rationale" NonVacuousRationale.parse) (optField es "churn_ack"))
      (← CommitSha.parse (← reqStr "effect_resume_target" es "head_sha"))
      (← reqList "effect_resume_target" es "pending_recheck" decCheckStep))
  | "after-publish-facts" =>
    .ok (.afterPublishFacts (← CommitSha.parse (← reqStr "effect_resume_target" es "head_sha")))
  | "after-pre-push-attestation" =>
    .ok (.afterPrePushAttestation
      (← decPrePushSafetyPlan (← reqField "effect_resume_target" es "plan"))
      (← PullRequestRef.parse (← reqStr "effect_resume_target" es "expected_pr"))
      (← reqStr "effect_resume_target" es "effective_base_branch"))
  | "after-push" =>
    .ok (.afterPush
      (← CommitSha.parse (← reqStr "effect_resume_target" es "proposed_head"))
      (← reqStr "effect_resume_target" es "effective_base_branch")
      (← decOpt (decodeStringWith "pr_ref" PullRequestRef.parse) (optField es "existing_pr")))
  | "after-publish-pr" =>
    .ok (.afterPublishPR (← CommitSha.parse (← reqStr "effect_resume_target" es "head_sha")))
  | "after-cleanup" =>
    .ok (.afterCleanup (← decTerminalOutcome (← reqField "effect_resume_target" es "outcome")))
  | other => .error (errMsg "effect_resume_target" s!"unknown resume target kind: {other}")

def encSM2Phase : SM2Phase → JsonValue
  | .awaitingEffect p t => .obj [("kind", .str "awaiting-effect"), ("pending", encodePendingEffect p), ("resume_target", encEffectResumeTarget t)]
  | .sweeping st rem h => .obj [("kind", .str "sweeping"), ("active_step", encCheckStep st), ("pending_recheck", encList encCheckStep rem), ("swept_head", .str h.value)]
  | .firstPrinciplesRCA ids rem h => .obj [("kind", .str "first-principles-rca"), ("open_defect_ids", encNel (fun d => .str d.value) ids), ("pending_recheck", encList encCheckStep rem), ("swept_head", .str h.value)]
  | .awaitingCI h pr => .obj [("kind", .str "awaiting-ci"), ("head_sha", .str h.value), ("pr_ref", .str pr.value)]
  | .parkedForOwner rs tgt => .obj [("kind", .str "parked-for-owner"), ("reasons", encNel encParkingReason rs), ("resume_target", encParkedResumeTarget tgt)]
  | .cleanPass h pr => .obj [("kind", .str "clean-pass"), ("published_head", .str h.value), ("pr_ref", encOpt (fun p => .str p.value) pr)]
  | .passedWithClosure h pr ov => .obj [("kind", .str "passed-with-closure"), ("published_head", .str h.value), ("pr_ref", encOpt (fun p => .str p.value) pr), ("with_override", .bool ov)]
  | .aborted r h => .obj [("kind", .str "aborted"), ("reason", .str r), ("held_head", .str h.value)]

def decSM2Phase (v : JsonValue) : Except DecodeError SM2Phase := do
  let es ← jsonObjectStrict "sm2_phase" v
    [ "kind", "pending", "resume_target", "active_step", "pending_recheck", "swept_head",
      "open_defect_ids", "head_sha", "pr_ref", "reasons", "published_head",
      "with_override", "reason", "held_head" ]
  match ← reqStr "sm2_phase" es "kind" with
  | "awaiting-effect" =>
    .ok (.awaitingEffect
      (← decodePendingEffect (← reqField "sm2_phase" es "pending"))
      (← decEffectResumeTarget (← reqField "sm2_phase" es "resume_target")))
  | "sweeping" =>
    .ok (.sweeping
      (← decCheckStep (← reqField "sm2_phase" es "active_step"))
      (← reqList "sm2_phase" es "pending_recheck" decCheckStep)
      (← CommitSha.parse (← reqStr "sm2_phase" es "swept_head")))
  | "first-principles-rca" =>
    .ok (.firstPrinciplesRCA
      (← reqNel "sm2_phase" es "open_defect_ids" (decodeStringWith "defect_id" DefectId.parse))
      (← reqList "sm2_phase" es "pending_recheck" decCheckStep)
      (← CommitSha.parse (← reqStr "sm2_phase" es "swept_head")))
  | "awaiting-ci" =>
    .ok (.awaitingCI
      (← CommitSha.parse (← reqStr "sm2_phase" es "head_sha"))
      (← PullRequestRef.parse (← reqStr "sm2_phase" es "pr_ref")))
  | "parked-for-owner" =>
    .ok (.parkedForOwner
      (← reqNel "sm2_phase" es "reasons" decParkingReason)
      (← decParkedResumeTarget (← reqField "sm2_phase" es "resume_target")))
  | "clean-pass" =>
    .ok (.cleanPass
      (← CommitSha.parse (← reqStr "sm2_phase" es "published_head"))
      (← decOpt (decodeStringWith "pr_ref" PullRequestRef.parse) (optField es "pr_ref")))
  | "passed-with-closure" =>
    .ok (.passedWithClosure
      (← CommitSha.parse (← reqStr "sm2_phase" es "published_head"))
      (← decOpt (decodeStringWith "pr_ref" PullRequestRef.parse) (optField es "pr_ref"))
      (← reqBool "sm2_phase" es "with_override"))
  | "aborted" =>
    .ok (.aborted
      (← reqStr "sm2_phase" es "reason")
      (← CommitSha.parse (← reqStr "sm2_phase" es "held_head")))
  | other => .error (errMsg "sm2_phase" s!"unknown SM2 phase kind: {other}")

def encInstanceProposal : InstanceProposal → JsonValue
  | .fixedBeforeLanding => .obj [("kind", .str "fixed-before-landing")]
  | .requestScopedShippedException rat => .obj [("kind", .str "request-scoped-shipped-exception"), ("rationale", .str rat.text)]

def decInstanceProposal (v : JsonValue) : Except DecodeError InstanceProposal := do
  let es ← jsonObjectStrict "instance_proposal" v ["kind", "rationale"]
  match ← reqStr "instance_proposal" es "kind" with
  | "fixed-before-landing" => .ok .fixedBeforeLanding
  | "request-scoped-shipped-exception" =>
    .ok (.requestScopedShippedException (← NonVacuousRationale.parse (← reqStr "instance_proposal" es "rationale")))
  | other => .error (errMsg "instance_proposal" s!"unknown instance proposal kind: {other}")

def encSystemicProposal : SystemicProposal → JsonValue
  | .keepStanding => .obj [("kind", .str "keep-standing")]
  | .proposeEliminatedUpstream forms sha =>
    .obj [("kind", .str "propose-eliminated-upstream"), ("forms", encNel (fun f => .str f.wireName) forms), ("landed_commit", .str sha.value)]
  | .proposeDeferredWithinBounds bounds =>
    .obj [("kind", .str "propose-deferred-within-bounds"), ("bounds", encNel encDeferralBound bounds)]
  | .requestOwnerAcceptedRisk rat =>
    .obj [("kind", .str "request-owner-accepted-risk"), ("rationale", .str rat.text)]

def decSystemicProposal (v : JsonValue) : Except DecodeError SystemicProposal := do
  let es ← jsonObjectStrict "systemic_proposal" v ["kind", "forms", "landed_commit", "bounds", "rationale"]
  match ← reqStr "systemic_proposal" es "kind" with
  | "keep-standing" => .ok .keepStanding
  | "propose-eliminated-upstream" =>
    .ok (.proposeEliminatedUpstream
      (← reqNel "systemic_proposal" es "forms" (decodeStringWith "elimination_form" EliminationForm.parse))
      (← CommitSha.parse (← reqStr "systemic_proposal" es "landed_commit")))
  | "propose-deferred-within-bounds" =>
    .ok (.proposeDeferredWithinBounds (← reqNel "systemic_proposal" es "bounds" decDeferralBound))
  | "request-owner-accepted-risk" =>
    .ok (.requestOwnerAcceptedRisk (← NonVacuousRationale.parse (← reqStr "systemic_proposal" es "rationale")))
  | other => .error (errMsg "systemic_proposal" s!"unknown systemic proposal kind: {other}")

def encPersistedClosureProposal (p : PersistedClosureProposal) : JsonValue :=
  .obj
    [ ("defect_id", .str p.defectId.value)
    , ("instance_action", encInstanceProposal p.instanceAction)
    , ("systemic_action", encSystemicProposal p.systemicAction)
    , ("certifier_record", encPersistedAuthority p.certifierRecord)
    , ("fixer_actor", encOpt (fun a => .str a.value) p.fixerActor)
    , ("churn_ack", encOpt (fun r => .str r.text) p.churnAck) ]

def decPersistedClosureProposal (v : JsonValue) : Except DecodeError PersistedClosureProposal := do
  let es ← jsonObjectStrict "persisted_closure_proposal" v
    ["defect_id", "instance_action", "systemic_action", "certifier_record", "fixer_actor", "churn_ack"]
  .ok
    { defectId := ← DefectId.parse (← reqStr "persisted_closure_proposal" es "defect_id")
      instanceAction := ← decInstanceProposal (← reqField "persisted_closure_proposal" es "instance_action")
      systemicAction := ← decSystemicProposal (← reqField "persisted_closure_proposal" es "systemic_action")
      certifierRecord := ← decPersistedAuthority (← reqField "persisted_closure_proposal" es "certifier_record")
      fixerActor := ← decOpt (decodeStringWith "actor_id" ActorId.parse) (optField es "fixer_actor")
      churnAck := ← decOpt (decodeStringWith "rationale" NonVacuousRationale.parse) (optField es "churn_ack") }

def encPersistedOwnerDecision : PersistedOwnerDecision → JsonValue
  | .approveCleanNoSurface rec =>
    .obj [("kind", .str "approve-clean-no-surface"), ("owner_record", encPersistedAuthority rec)]
  | .approveScopedShippedException rec did rat =>
    .obj [("kind", .str "approve-scoped-shipped-exception"), ("owner_record", encPersistedAuthority rec), ("defect_id", .str did.value), ("rationale", .str rat.text)]
  | .acceptSystemicRisk rec src rat =>
    .obj [("kind", .str "accept-systemic-risk"), ("owner_record", encPersistedAuthority rec), ("source", encDefectSource src), ("rationale", .str rat.text)]
  | .reopenAcceptedRisk rec src rat =>
    .obj [("kind", .str "reopen-accepted-risk"), ("owner_record", encPersistedAuthority rec), ("source", encDefectSource src), ("rationale", .str rat.text)]
  | .certifyOwnerElimination rec src forms sha ack =>
    .obj
      [ ("kind", .str "certify-owner-elimination")
      , ("owner_record", encPersistedAuthority rec)
      , ("source", encDefectSource src)
      , ("forms", encNel (fun f => .str f.wireName) forms)
      , ("landed_commit", .str sha.value)
      , ("churn_ack", encOpt (fun r => .str r.text) ack) ]
  | .directRepair rec st fx ack =>
    .obj
      [ ("kind", .str "direct-repair")
      , ("owner_record", encPersistedAuthority rec)
      , ("step", encCheckStep st)
      , ("fixer_actor", .str fx.value)
      , ("churn_ack", encOpt (fun r => .str r.text) ack) ]
  | .resumeAfterExternalFix rec h cl fx mods ack =>
    .obj
      [ ("kind", .str "resume-after-external-fix")
      , ("owner_record", encPersistedAuthority rec)
      , ("new_head", .str h.value)
      , ("cleanliness", encWorktreeCleanliness cl)
      , ("fixer_actor", .str fx.value)
      , ("modified_paths", encList JsonValue.str mods)
      , ("churn_ack", encOpt (fun r => .str r.text) ack) ]
  | .retryParkedStep rec =>
    .obj [("kind", .str "retry-parked-step"), ("owner_record", encPersistedAuthority rec)]
  | .retryCleanup rec =>
    .obj [("kind", .str "retry-cleanup"), ("owner_record", encPersistedAuthority rec)]
  | .overrideBlockingCI rec rat =>
    .obj [("kind", .str "override-blocking-ci"), ("owner_record", encPersistedAuthority rec), ("rationale", .str rat.text)]
  | .approveProtectedPathModification rec rat =>
    .obj [("kind", .str "approve-protected-path-modification"), ("owner_record", encPersistedAuthority rec), ("rationale", .str rat.text)]
  | .abortRun rec reason =>
    .obj [("kind", .str "abort-run"), ("owner_record", encPersistedAuthority rec), ("reason", .str reason)]

def decPersistedOwnerDecision (v : JsonValue) : Except DecodeError PersistedOwnerDecision := do
  let es ← jsonObjectStrict "persisted_owner_decision" v
    [ "kind", "owner_record", "defect_id", "rationale", "source", "forms",
      "landed_commit", "churn_ack", "step", "fixer_actor", "new_head",
      "cleanliness", "modified_paths", "reason" ]
  let rec ← decPersistedAuthority (← reqField "persisted_owner_decision" es "owner_record")
  match ← reqStr "persisted_owner_decision" es "kind" with
  | "approve-clean-no-surface" => .ok (.approveCleanNoSurface rec)
  | "approve-scoped-shipped-exception" =>
    .ok (.approveScopedShippedException rec
      (← DefectId.parse (← reqStr "persisted_owner_decision" es "defect_id"))
      (← NonVacuousRationale.parse (← reqStr "persisted_owner_decision" es "rationale")))
  | "accept-systemic-risk" =>
    .ok (.acceptSystemicRisk rec
      (← decDefectSource (← reqField "persisted_owner_decision" es "source"))
      (← NonVacuousRationale.parse (← reqStr "persisted_owner_decision" es "rationale")))
  | "reopen-accepted-risk" =>
    .ok (.reopenAcceptedRisk rec
      (← decDefectSource (← reqField "persisted_owner_decision" es "source"))
      (← NonVacuousRationale.parse (← reqStr "persisted_owner_decision" es "rationale")))
  | "certify-owner-elimination" =>
    .ok (.certifyOwnerElimination rec
      (← decDefectSource (← reqField "persisted_owner_decision" es "source"))
      (← reqNel "persisted_owner_decision" es "forms" (decodeStringWith "elimination_form" EliminationForm.parse))
      (← CommitSha.parse (← reqStr "persisted_owner_decision" es "landed_commit"))
      (← decOpt (decodeStringWith "rationale" NonVacuousRationale.parse) (optField es "churn_ack")))
  | "direct-repair" =>
    .ok (.directRepair rec
      (← decCheckStep (← reqField "persisted_owner_decision" es "step"))
      (← ActorId.parse (← reqStr "persisted_owner_decision" es "fixer_actor"))
      (← decOpt (decodeStringWith "rationale" NonVacuousRationale.parse) (optField es "churn_ack")))
  | "resume-after-external-fix" =>
    .ok (.resumeAfterExternalFix rec
      (← CommitSha.parse (← reqStr "persisted_owner_decision" es "new_head"))
      (← decWorktreeCleanliness (← reqField "persisted_owner_decision" es "cleanliness"))
      (← ActorId.parse (← reqStr "persisted_owner_decision" es "fixer_actor"))
      (← reqStrList "persisted_owner_decision" es "modified_paths")
      (← decOpt (decodeStringWith "rationale" NonVacuousRationale.parse) (optField es "churn_ack")))
  | "retry-parked-step" => .ok (.retryParkedStep rec)
  | "retry-cleanup" => .ok (.retryCleanup rec)
  | "override-blocking-ci" =>
    .ok (.overrideBlockingCI rec (← NonVacuousRationale.parse (← reqStr "persisted_owner_decision" es "rationale")))
  | "approve-protected-path-modification" =>
    .ok (.approveProtectedPathModification rec (← NonVacuousRationale.parse (← reqStr "persisted_owner_decision" es "rationale")))
  | "abort-run" =>
    .ok (.abortRun rec (← reqStr "persisted_owner_decision" es "reason"))
  | other => .error (errMsg "persisted_owner_decision" s!"unknown owner decision kind: {other}")

def encEffectOutcome : EffectOutcome → JsonValue
  | .policyLoaded p => .obj [("kind", .str "policy-loaded"), ("policy", encTrustedPolicySnapshot p)]
  | .worktreePrepared wt h cl =>
    .obj [("kind", .str "worktree-prepared"), ("worktree_id", .str wt), ("head_sha", .str h.value), ("cleanliness", encWorktreeCleanliness cl)]
  | .resweepWorktreePrepared h cl prepOk mods =>
    .obj
      [ ("kind", .str "resweep-worktree-prepared")
      , ("observed_head", .str h.value)
      , ("cleanliness", encWorktreeCleanliness cl)
      , ("prepare_ok", .bool prepOk)
      , ("modified_paths", encList JsonValue.str mods) ]
  | .rebaseCompleted h cl anc cust mods =>
    .obj
      [ ("kind", .str "rebase-completed")
      , ("new_head", .str h.value)
      , ("cleanliness", encWorktreeCleanliness cl)
      , ("target_base_ancestor", .bool anc)
      , ("custody_preserved", .bool cust)
      , ("modified_paths", encList JsonValue.str mods) ]
  | .repairCommitLanded h cl fx mods =>
    .obj
      [ ("kind", .str "repair-commit-landed")
      , ("new_head", .str h.value)
      , ("cleanliness", encWorktreeCleanliness cl)
      , ("fixer_actor", .str fx.value)
      , ("modified_paths", encList JsonValue.str mods) ]
  | .upstreamCommitVerified sha ex anc =>
    .obj [("kind", .str "upstream-commit-verified"), ("landed_commit", .str sha.value), ("commit_exists", .bool ex), ("is_ancestor_or_pinned", .bool anc)]
  | .publishFactsReady plan pr =>
    .obj [("kind", .str "publish-facts-ready"), ("plan", encPrePushSafetyPlan plan), ("live_pr", encOpt encForgePRInfo pr)]
  | .prePushAttestationWritten pr h =>
    .obj [("kind", .str "pre-push-attestation-written"), ("pr_ref", .str pr.value), ("attested_head", .str h.value)]
  | .pushSucceeded h => .obj [("kind", .str "push-succeeded"), ("pushed_head", .str h.value)]
  | .pushCasConflict h => .obj [("kind", .str "push-cas-conflict"), ("observed_remote_head", .str h.value)]
  | .pullRequestPublished pr base h att cls =>
    .obj
      [ ("kind", .str "pull-request-published")
      , ("pr_ref", .str pr.value)
      , ("live_base_branch", .str base)
      , ("published_head_sha", .str h.value)
      , ("attestation_matches_head", .bool att)
      , ("closing_refs_verified", .bool cls) ]
  | .worktreeCleaned => .obj [("kind", .str "worktree-cleaned")]
  | .effectFailed d => .obj [("kind", .str "effect-failed"), ("detail", .str d)]

def decEffectOutcome (v : JsonValue) : Except DecodeError EffectOutcome := do
  let es ← jsonObjectStrict "effect_outcome" v
    [ "kind", "policy", "worktree_id", "head_sha", "observed_head", "cleanliness",
      "prepare_ok", "new_head", "target_base_ancestor", "custody_preserved",
      "modified_paths", "fixer_actor", "landed_commit", "commit_exists",
      "is_ancestor_or_pinned", "plan", "live_pr", "pr_ref", "attested_head",
      "pushed_head", "observed_remote_head", "live_base_branch",
      "published_head_sha", "attestation_matches_head",
      "closing_refs_verified", "detail" ]
  match ← reqStr "effect_outcome" es "kind" with
  | "policy-loaded" => .ok (.policyLoaded (← decTrustedPolicySnapshot (← reqField "effect_outcome" es "policy")))
  | "worktree-prepared" =>
    .ok (.worktreePrepared
      (← reqStr "effect_outcome" es "worktree_id")
      (← CommitSha.parse (← reqStr "effect_outcome" es "head_sha"))
      (← decWorktreeCleanliness (← reqField "effect_outcome" es "cleanliness")))
  | "resweep-worktree-prepared" =>
    .ok (.resweepWorktreePrepared
      (← CommitSha.parse (← reqStr "effect_outcome" es "observed_head"))
      (← decWorktreeCleanliness (← reqField "effect_outcome" es "cleanliness"))
      (← reqBool "effect_outcome" es "prepare_ok")
      (← reqStrList "effect_outcome" es "modified_paths"))
  | "rebase-completed" =>
    .ok (.rebaseCompleted
      (← CommitSha.parse (← reqStr "effect_outcome" es "new_head"))
      (← decWorktreeCleanliness (← reqField "effect_outcome" es "cleanliness"))
      (← reqBool "effect_outcome" es "target_base_ancestor")
      (← reqBool "effect_outcome" es "custody_preserved")
      (← reqStrList "effect_outcome" es "modified_paths"))
  | "repair-commit-landed" =>
    .ok (.repairCommitLanded
      (← CommitSha.parse (← reqStr "effect_outcome" es "new_head"))
      (← decWorktreeCleanliness (← reqField "effect_outcome" es "cleanliness"))
      (← ActorId.parse (← reqStr "effect_outcome" es "fixer_actor"))
      (← reqStrList "effect_outcome" es "modified_paths"))
  | "upstream-commit-verified" =>
    .ok (.upstreamCommitVerified
      (← CommitSha.parse (← reqStr "effect_outcome" es "landed_commit"))
      (← reqBool "effect_outcome" es "commit_exists")
      (← reqBool "effect_outcome" es "is_ancestor_or_pinned"))
  | "publish-facts-ready" =>
    .ok (.publishFactsReady
      (← decPrePushSafetyPlan (← reqField "effect_outcome" es "plan"))
      (← decOpt decForgePRInfo (optField es "live_pr")))
  | "pre-push-attestation-written" =>
    .ok (.prePushAttestationWritten
      (← PullRequestRef.parse (← reqStr "effect_outcome" es "pr_ref"))
      (← CommitSha.parse (← reqStr "effect_outcome" es "attested_head")))
  | "push-succeeded" =>
    .ok (.pushSucceeded (← CommitSha.parse (← reqStr "effect_outcome" es "pushed_head")))
  | "push-cas-conflict" =>
    .ok (.pushCasConflict (← CommitSha.parse (← reqStr "effect_outcome" es "observed_remote_head")))
  | "pull-request-published" =>
    .ok (.pullRequestPublished
      (← PullRequestRef.parse (← reqStr "effect_outcome" es "pr_ref"))
      (← reqStr "effect_outcome" es "live_base_branch")
      (← CommitSha.parse (← reqStr "effect_outcome" es "published_head_sha"))
      (← reqBool "effect_outcome" es "attestation_matches_head")
      (← reqBool "effect_outcome" es "closing_refs_verified"))
  | "worktree-cleaned" => .ok .worktreeCleaned
  | "effect-failed" => .ok (.effectFailed (← reqStr "effect_outcome" es "detail"))
  | other => .error (errMsg "effect_outcome" s!"unknown effect outcome kind: {other}")

def encObservedFact : ObservedExternalFact → JsonValue
  | .policyObserved p => .obj [("kind", .str "policy-observed"), ("policy", encTrustedPolicySnapshot p)]
  | .worktreeObserved wt h cl =>
    .obj [("kind", .str "worktree-observed"), ("worktree_id", .str wt), ("head_sha", .str h.value), ("cleanliness", encWorktreeCleanliness cl)]
  | .worktreeMissing => .obj [("kind", .str "worktree-missing")]
  | .resweepWorktreeObserved h cl mods =>
    .obj
      [ ("kind", .str "resweep-worktree-observed")
      , ("observed_head", .str h.value)
      , ("cleanliness", encWorktreeCleanliness cl)
      , ("modified_paths", encList JsonValue.str mods) ]
  | .rebaseObserved h cl anc cust mods =>
    .obj
      [ ("kind", .str "rebase-observed")
      , ("observed_head", .str h.value)
      , ("cleanliness", encWorktreeCleanliness cl)
      , ("target_base_ancestor", .bool anc)
      , ("custody_preserved", .bool cust)
      , ("modified_paths", encList JsonValue.str mods) ]
  | .repairCommitObserved h cl fx mods =>
    .obj
      [ ("kind", .str "repair-commit-observed")
      , ("observed_head", .str h.value)
      , ("cleanliness", encWorktreeCleanliness cl)
      , ("fixer_actor", encOpt (fun a => .str a.value) fx)
      , ("modified_paths", encList JsonValue.str mods) ]
  | .upstreamCommitObserved sha ex anc =>
    .obj [("kind", .str "upstream-commit-observed"), ("landed_commit", .str sha.value), ("commit_exists", .bool ex), ("is_ancestor_or_pinned", .bool anc)]
  | .publishFactsObserved plan pr =>
    .obj [("kind", .str "publish-facts-observed"), ("plan", encPrePushSafetyPlan plan), ("live_pr", encOpt encForgePRInfo pr)]
  | .prePushAttestationObserved pr h =>
    .obj [("kind", .str "pre-push-attestation-observed"), ("pr_ref", .str pr.value), ("attested_head", .str h.value)]
  | .prePushAttestationMissing => .obj [("kind", .str "pre-push-attestation-missing")]
  | .remoteRefObserved h => .obj [("kind", .str "remote-ref-observed"), ("remote_head", encOpt (fun s => .str s.value) h)]
  | .pullRequestObserved pr base h att cls =>
    .obj
      [ ("kind", .str "pull-request-observed")
      , ("pr_ref", .str pr.value)
      , ("live_base_branch", .str base)
      , ("observed_head_sha", .str h.value)
      , ("attestation_matches_head", .bool att)
      , ("closing_refs_verified", .bool cls) ]
  | .pullRequestMissing => .obj [("kind", .str "pull-request-missing")]

def decObservedFact (v : JsonValue) : Except DecodeError ObservedExternalFact := do
  let es ← jsonObjectStrict "observed_external_fact" v
    [ "kind", "policy", "worktree_id", "head_sha", "cleanliness", "observed_head",
      "target_base_ancestor", "custody_preserved", "modified_paths", "fixer_actor",
      "landed_commit", "commit_exists", "is_ancestor_or_pinned", "plan", "live_pr",
      "pr_ref", "attested_head", "remote_head", "live_base_branch",
      "observed_head_sha", "attestation_matches_head", "closing_refs_verified" ]
  match ← reqStr "observed_external_fact" es "kind" with
  | "policy-observed" => .ok (.policyObserved (← decTrustedPolicySnapshot (← reqField "observed_external_fact" es "policy")))
  | "worktree-observed" =>
    .ok (.worktreeObserved
      (← reqStr "observed_external_fact" es "worktree_id")
      (← CommitSha.parse (← reqStr "observed_external_fact" es "head_sha"))
      (← decWorktreeCleanliness (← reqField "observed_external_fact" es "cleanliness")))
  | "worktree-missing" => .ok .worktreeMissing
  | "resweep-worktree-observed" =>
    .ok (.resweepWorktreeObserved
      (← CommitSha.parse (← reqStr "observed_external_fact" es "observed_head"))
      (← decWorktreeCleanliness (← reqField "observed_external_fact" es "cleanliness"))
      (← reqStrList "observed_external_fact" es "modified_paths"))
  | "rebase-observed" =>
    .ok (.rebaseObserved
      (← CommitSha.parse (← reqStr "observed_external_fact" es "observed_head"))
      (← decWorktreeCleanliness (← reqField "observed_external_fact" es "cleanliness"))
      (← reqBool "observed_external_fact" es "target_base_ancestor")
      (← reqBool "observed_external_fact" es "custody_preserved")
      (← reqStrList "observed_external_fact" es "modified_paths"))
  | "repair-commit-observed" =>
    .ok (.repairCommitObserved
      (← CommitSha.parse (← reqStr "observed_external_fact" es "observed_head"))
      (← decWorktreeCleanliness (← reqField "observed_external_fact" es "cleanliness"))
      (← decOpt (decodeStringWith "actor_id" ActorId.parse) (optField es "fixer_actor"))
      (← reqStrList "observed_external_fact" es "modified_paths"))
  | "upstream-commit-observed" =>
    .ok (.upstreamCommitObserved
      (← CommitSha.parse (← reqStr "observed_external_fact" es "landed_commit"))
      (← reqBool "observed_external_fact" es "commit_exists")
      (← reqBool "observed_external_fact" es "is_ancestor_or_pinned"))
  | "publish-facts-observed" =>
    .ok (.publishFactsObserved
      (← decPrePushSafetyPlan (← reqField "observed_external_fact" es "plan"))
      (← decOpt decForgePRInfo (optField es "live_pr")))
  | "pre-push-attestation-observed" =>
    .ok (.prePushAttestationObserved
      (← PullRequestRef.parse (← reqStr "observed_external_fact" es "pr_ref"))
      (← CommitSha.parse (← reqStr "observed_external_fact" es "attested_head")))
  | "pre-push-attestation-missing" => .ok .prePushAttestationMissing
  | "remote-ref-observed" =>
    .ok (.remoteRefObserved (← decOpt (decodeStringWith "commit_sha" CommitSha.parse) (optField es "remote_head")))
  | "pull-request-observed" =>
    .ok (.pullRequestObserved
      (← PullRequestRef.parse (← reqStr "observed_external_fact" es "pr_ref"))
      (← reqStr "observed_external_fact" es "live_base_branch")
      (← CommitSha.parse (← reqStr "observed_external_fact" es "observed_head_sha"))
      (← reqBool "observed_external_fact" es "attestation_matches_head")
      (← reqBool "observed_external_fact" es "closing_refs_verified"))
  | "pull-request-missing" => .ok .pullRequestMissing
  | other => .error (errMsg "observed_external_fact" s!"unknown observed external fact kind: {other}")

def encOrphanLockObservation : OrphanLockObservation → JsonValue
  | .held => .str "held"
  | .unlockedOrMissing => .str "unlocked-or-missing"

def decOrphanLockObservation (v : JsonValue) : Except DecodeError OrphanLockObservation :=
  match v with
  | .str "held" => .ok .held
  | .str "unlocked-or-missing" => .ok .unlockedOrMissing
  | _ => .error (errMsg "orphan_lock_observation" "invalid orphan lock observation")

def encOrphanBranchObservation : OrphanBranchObservation → JsonValue
  | .present => .str "present"
  | .unverifiable => .str "unverifiable"
  | .verifiedAbsentLocallyAndRemote => .str "verified-absent-locally-and-remote"

def decOrphanBranchObservation (v : JsonValue) : Except DecodeError OrphanBranchObservation :=
  match v with
  | .str "present" => .ok .present
  | .str "unverifiable" => .ok .unverifiable
  | .str "verified-absent-locally-and-remote" => .ok .verifiedAbsentLocallyAndRemote
  | _ => .error (errMsg "orphan_branch_observation" "invalid orphan branch observation")

def encOrphanWorktreeObservation : OrphanWorktreeObservation → JsonValue
  | .absent arch? =>
    .obj [("kind", .str "absent"), ("archive_ref", encOpt JsonValue.str arch?)]
  | .presentClean h arch =>
    .obj [("kind", .str "present-clean"), ("observed_head", .str h.value), ("archive_ref", .str arch)]
  | .presentUnclean h cl =>
    .obj [("kind", .str "present-unclean"), ("observed_head", .str h.value), ("cleanliness", encWorktreeCleanliness cl)]
  | .unreadable detail =>
    .obj [("kind", .str "unreadable"), ("detail", .str detail)]

def decOrphanWorktreeObservation (v : JsonValue) : Except DecodeError OrphanWorktreeObservation := do
  let es ← jsonObjectStrict "orphan_worktree_observation" v
    ["kind", "archive_ref", "observed_head", "cleanliness", "detail"]
  match ← reqStr "orphan_worktree_observation" es "kind" with
  | "absent" =>
    .ok (.absent (← optStr "orphan_worktree_observation" es "archive_ref"))
  | "present-clean" =>
    .ok (.presentClean
      (← CommitSha.parse (← reqStr "orphan_worktree_observation" es "observed_head"))
      (← reqStr "orphan_worktree_observation" es "archive_ref"))
  | "present-unclean" =>
    .ok (.presentUnclean
      (← CommitSha.parse (← reqStr "orphan_worktree_observation" es "observed_head"))
      (← decWorktreeCleanliness (← reqField "orphan_worktree_observation" es "cleanliness")))
  | "unreadable" =>
    .ok (.unreadable (← reqStr "orphan_worktree_observation" es "detail"))
  | other => .error (errMsg "orphan_worktree_observation" s!"unknown orphan worktree observation kind: {other}")

def encOrphanReapRequest (req : OrphanReapRequest) : JsonValue :=
  .obj
    [ ("run_id", .str req.runId.value)
    , ("lock_state", encOrphanLockObservation req.lockState)
    , ("branch_state", encOrphanBranchObservation req.branchState)
    , ("worktree_state", encOrphanWorktreeObservation req.worktreeState)
    , ("retention_ms", JsonValue.ofNat req.retentionMs)
    , ("reason", .str req.reason) ]

def decOrphanReapRequest (v : JsonValue) : Except DecodeError OrphanReapRequest := do
  let es ← jsonObjectStrict "orphan_reap_request" v
    ["run_id", "lock_state", "branch_state", "worktree_state", "retention_ms", "reason"]
  .ok
    { runId := ← RunId.parse (← reqStr "orphan_reap_request" es "run_id")
      lockState := ← decOrphanLockObservation (← reqField "orphan_reap_request" es "lock_state")
      branchState := ← decOrphanBranchObservation (← reqField "orphan_reap_request" es "branch_state")
      worktreeState := ← decOrphanWorktreeObservation (← reqField "orphan_reap_request" es "worktree_state")
      retentionMs := ← reqNat "orphan_reap_request" es "retention_ms"
      reason := ← reqStr "orphan_reap_request" es "reason" }

def persistedEventKind : PersistedEvent → String
  | .enterChangeSet _ => "enter-changeset"
  | .reviewStepReported _ _ => "review-step-reported"
  | .verifyStepReported _ _ => "verify-step-reported"
  | .pass1AutoEditReported _ _ _ _ _ _ _ _ => "pass1-auto-edit-reported"
  | .cleanStepCompleted _ _ _ => "clean-step-completed"
  | .submitClosureProposals _ _ => "submit-closure-proposals"
  | .ownerDecided _ _ => "owner-decided"
  | .ejectChange _ _ _ => "eject-change"
  | .effectCompleted _ _ => "effect-completed"
  | .reconcilePendingEffect _ _ => "reconcile-pending-effect"
  | .resumeInterruptedStep _ _ _ => "resume-interrupted-step"
  | .authorResweep _ _ _ => "author-resweep"
  | .reapOrphanRun _ => "reap-orphan-run"
  | .forgeCIReported _ _ => "forge-ci-reported"
  | .recordGateEscape _ => "record-gate-escape"

def encodePersistedEvent (ev : PersistedEvent) (reviewIgnoreHint : List String := []) : JsonValue :=
  match ev with
  | .enterChangeSet req => .obj [("kind", .str "enter-changeset"), ("request", encGateEntryRequest req)]
  | .reviewStepReported rid rep =>
    .obj [("kind", .str "review-step-reported"), ("run_id", .str rid.value), ("report", encReviewStepReport rep reviewIgnoreHint)]
  | .verifyStepReported rid rep =>
    .obj [("kind", .str "verify-step-reported"), ("run_id", .str rid.value), ("report", encVerifyStepReport rep)]
  | .pass1AutoEditReported rid st kind h mods ed defs nonDefs =>
    .obj
      [ ("kind", .str "pass1-auto-edit-reported")
      , ("run_id", .str rid.value)
      , ("step", encCheckStep st)
      , ("edit_kind", encPass1AutoEditKind kind)
      , ("head_sha", .str h.value)
      , ("modified_paths", encList JsonValue.str mods)
      , ("editor_actor", encOpt (fun a => .str a.value) ed)
      , ("defects_if_factual", encList encConfirmedDefectFinding defs)
      , ("non_defect_findings", encList encGateFinding nonDefs) ]
  | .cleanStepCompleted rid st h =>
    .obj [("kind", .str "clean-step-completed"), ("run_id", .str rid.value), ("step", encCheckStep st), ("head_sha", .str h.value)]
  | .submitClosureProposals rid props =>
    .obj [("kind", .str "submit-closure-proposals"), ("run_id", .str rid.value), ("proposals", encNel encPersistedClosureProposal props)]
  | .ownerDecided rid? dec =>
    .obj [("kind", .str "owner-decided"), ("run_id", encOpt (fun r => .str r.value) rid?), ("decision", encPersistedOwnerDecision dec)]
  | .ejectChange rid cid dst =>
    .obj [("kind", .str "eject-change"), ("run_id", .str rid.value), ("change_id", .str cid.value), ("destination_changeset_id", .str dst.value)]
  | .effectCompleted key out =>
    .obj [("kind", .str "effect-completed"), ("key", encIdempotencyKey key), ("outcome", encEffectOutcome out)]
  | .reconcilePendingEffect key obs =>
    .obj [("kind", .str "reconcile-pending-effect"), ("key", encIdempotencyKey key), ("observed", encObservedFact obs)]
  | .resumeInterruptedStep rid h cl =>
    .obj [("kind", .str "resume-interrupted-step"), ("run_id", .str rid.value), ("observed_head", .str h.value), ("cleanliness", encWorktreeCleanliness cl)]
  | .authorResweep rid h actors =>
    .obj
      [ ("kind", .str "author-resweep")
      , ("run_id", .str rid.value)
      , ("new_head", .str h.value)
      , ("author_actors", encNel (fun a => .str a.value) actors) ]
  | .reapOrphanRun req =>
    .obj [("kind", .str "reap-orphan-run"), ("request", encOrphanReapRequest req)]
  | .forgeCIReported rid ci =>
    .obj [("kind", .str "forge-ci-reported"), ("run_id", .str rid.value), ("ci", encForgeCIOutcome ci)]
  | .recordGateEscape esc =>
    .obj [("kind", .str "record-gate-escape"), ("escape", encGateEscape esc)]

def decodePersistedEvent (v : JsonValue) : Except DecodeError PersistedEvent := do
  let es ← jsonObjectStrict "persisted_event" v
    [ "kind", "request", "run_id", "report", "step", "edit_kind", "head_sha",
      "modified_paths", "editor_actor", "defect_if_factual", "defects_if_factual",
      "non_defect_findings", "proposals",
      "decision", "change_id", "destination_changeset_id", "key", "outcome",
      "observed", "observed_head", "new_head", "cleanliness", "author_actors",
      "ci", "escape" ]
  match ← reqStr "persisted_event" es "kind" with
  | "enter-changeset" => .ok (.enterChangeSet (← decGateEntryRequest (← reqField "persisted_event" es "request")))
  | "review-step-reported" =>
    .ok (.reviewStepReported
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← decReviewStepReport (← reqField "persisted_event" es "report")))
  | "verify-step-reported" =>
    .ok (.verifyStepReported
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← decVerifyStepReport (← reqField "persisted_event" es "report")))
  | "pass1-auto-edit-reported" =>
    let hasPlural := (jsonFindEntry es "defects_if_factual").isSome
    let hasLegacy := (jsonFindEntry es "defect_if_factual").isSome
    let defects ←
      if hasPlural && hasLegacy then
        .error (errMsg "persisted_event"
          "pass1-auto-edit-reported cannot specify both defect_if_factual and defects_if_factual")
      else if hasPlural then
        reqList "persisted_event" es "defects_if_factual" decConfirmedDefectFinding
      else
        match ← decOpt decConfirmedDefectFinding (optField es "defect_if_factual") with
        | some f => .ok [f]
        | none => .ok []
    let nonDefects ←
      match jsonFindEntry es "non_defect_findings" with
      | none => .ok []
      | some ndv => decodeList "persisted_event.non_defect_findings" decGateFinding ndv
    .ok (.pass1AutoEditReported
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← decCheckStep (← reqField "persisted_event" es "step"))
      (← decPass1AutoEditKind (← reqField "persisted_event" es "edit_kind"))
      (← CommitSha.parse (← reqStr "persisted_event" es "head_sha"))
      (← reqStrList "persisted_event" es "modified_paths")
      (← decOpt (decodeStringWith "actor_id" ActorId.parse) (optField es "editor_actor"))
      defects
      nonDefects)
  | "clean-step-completed" =>
    .ok (.cleanStepCompleted
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← decCheckStep (← reqField "persisted_event" es "step"))
      (← CommitSha.parse (← reqStr "persisted_event" es "head_sha")))
  | "submit-closure-proposals" =>
    .ok (.submitClosureProposals
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← reqNel "persisted_event" es "proposals" decPersistedClosureProposal))
  | "owner-decided" =>
    .ok (.ownerDecided
      (← decOpt (decodeStringWith "run_id" RunId.parse) (optField es "run_id"))
      (← decPersistedOwnerDecision (← reqField "persisted_event" es "decision")))
  | "eject-change" =>
    .ok (.ejectChange
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← ChangeId.parse (← reqStr "persisted_event" es "change_id"))
      (← ChangeSetId.parse (← reqStr "persisted_event" es "destination_changeset_id")))
  | "effect-completed" =>
    .ok (.effectCompleted
      (← decIdempotencyKey (← reqField "persisted_event" es "key"))
      (← decEffectOutcome (← reqField "persisted_event" es "outcome")))
  | "reconcile-pending-effect" =>
    .ok (.reconcilePendingEffect
      (← decIdempotencyKey (← reqField "persisted_event" es "key"))
      (← decObservedFact (← reqField "persisted_event" es "observed")))
  | "resume-interrupted-step" =>
    .ok (.resumeInterruptedStep
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← CommitSha.parse (← reqStr "persisted_event" es "observed_head"))
      (← decWorktreeCleanliness (← reqField "persisted_event" es "cleanliness")))
  | "author-resweep" =>
    .ok (.authorResweep
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← CommitSha.parse (← reqStr "persisted_event" es "new_head"))
      (← reqNel "persisted_event" es "author_actors" (decodeStringWith "actor_id" ActorId.parse)))
  | "reap-orphan-run" =>
    .ok (.reapOrphanRun (← decOrphanReapRequest (← reqField "persisted_event" es "request")))
  | "forge-ci-reported" =>
    .ok (.forgeCIReported
      (← RunId.parse (← reqStr "persisted_event" es "run_id"))
      (← decForgeCIOutcome (← reqField "persisted_event" es "ci")))
  | "record-gate-escape" =>
    .ok (.recordGateEscape (← decGateEscape (← reqField "persisted_event" es "escape")))
  | other => .error (errMsg "persisted_event" s!"unknown persisted event kind: {other}")

def encodeJournalEntry (e : JournalEntry) (reviewIgnoreHint : List String := []) : JsonValue :=
  .obj
    [ ("seq_no", JsonValue.ofNat e.seqNo)
    , ("repo", .str e.repo.value)
    , ("timestamp_ms", JsonValue.ofNat e.timestampMs)
    , ("event", encodePersistedEvent e.event reviewIgnoreHint) ]

def decodeJournalEntry (v : JsonValue) : Except DecodeError JournalEntry := do
  let es ← jsonObjectStrict "journal_entry" v ["seq_no", "repo", "timestamp_ms", "event"]
  .ok
    { seqNo := ← reqNat "journal_entry" es "seq_no"
      repo := ← RepoId.parse (← reqStr "journal_entry" es "repo")
      timestampMs := ← reqNat "journal_entry" es "timestamp_ms"
      event := ← decodePersistedEvent (← reqField "journal_entry" es "event") }

def encRepoLedger (l : RepoLedger) : JsonValue :=
  .obj
    [ ("repo", .str l.repo.value)
    , ("ownership", encRepoOwnership l.ownership)
    , ("sm1", encList encSM1Record l.sm1)
    , ("change_authors", encList (fun (cid, as) => .obj [("change_id", .str cid.value), ("authors", encNel (fun a => .str a.value) as)]) l.changeAuthors)
    , ("ejected_defects", encList encChangeDefect l.ejectedDefects)
    , ("passed_changesets", encList (fun c => .str c.value) l.passedChangeSets)
    , ("gate_escapes", encList encGateEscape l.gateEscapes)
    , ("total_passed_changesets", JsonValue.ofNat l.totalPassedChangeSets)
    , ("pass1_clean_changesets", JsonValue.ofNat l.pass1CleanChangeSets)
    , ("total_confirmed_defects_observed", JsonValue.ofNat l.totalConfirmedDefectsObserved)
    , ("total_fix_rework_rounds", JsonValue.ofNat l.totalFixReworkRounds)
    , ("total_refuted_false_positives", JsonValue.ofNat l.totalRefutedFalsePositives)
    , ("total_non_blocking_observations", JsonValue.ofNat l.totalNonBlockingObservations)
    , ("false_positive_rule_targets", encList (fun (r?, n) => .obj [("repo", encOpt (fun r => .str r.value) r?), ("count", JsonValue.ofNat n)]) l.falsePositiveRuleTargets) ]

def decRepoLedger (v : JsonValue) : Except DecodeError RepoLedger := do
  let es ← jsonObjectStrict "repo_ledger" v
    [ "repo", "ownership", "sm1", "change_authors", "ejected_defects",
      "passed_changesets", "gate_escapes", "total_passed_changesets",
      "pass1_clean_changesets", "total_confirmed_defects_observed",
      "total_fix_rework_rounds", "total_refuted_false_positives",
      "total_non_blocking_observations", "false_positive_rule_targets" ]
  let changeAuthors ← reqList "repo_ledger" es "change_authors" fun item => do
    let ces ← jsonObjectStrict "change_author_entry" item ["change_id", "authors"]
    let cid ← ChangeId.parse (← reqStr "change_author_entry" ces "change_id")
    let authors ← reqNel "change_author_entry" ces "authors" (decodeStringWith "actor_id" ActorId.parse)
    .ok (cid, authors)
  let fpTargets ← reqList "repo_ledger" es "false_positive_rule_targets" fun item => do
    let fes ← jsonObjectStrict "fp_target_entry" item ["repo", "count"]
    let r? ← decOpt (decodeStringWith "repo_id" RepoId.parse) (optField fes "repo")
    let cnt ← reqNat "fp_target_entry" fes "count"
    .ok (r?, cnt)
  .ok
    { repo := ← RepoId.parse (← reqStr "repo_ledger" es "repo")
      ownership := ← decRepoOwnership (← reqField "repo_ledger" es "ownership")
      sm1 := ← reqList "repo_ledger" es "sm1" decSM1Record
      changeAuthors
      ejectedDefects := ← reqList "repo_ledger" es "ejected_defects" decChangeDefect
      passedChangeSets := ← reqList "repo_ledger" es "passed_changesets" (decodeStringWith "changeset_id" ChangeSetId.parse)
      gateEscapes := ← reqList "repo_ledger" es "gate_escapes" decGateEscape
      totalPassedChangeSets := ← reqNat "repo_ledger" es "total_passed_changesets"
      pass1CleanChangeSets := ← reqNat "repo_ledger" es "pass1_clean_changesets"
      totalConfirmedDefectsObserved := ← reqNat "repo_ledger" es "total_confirmed_defects_observed"
      totalFixReworkRounds := ← reqNat "repo_ledger" es "total_fix_rework_rounds"
      totalRefutedFalsePositives := ← reqNat "repo_ledger" es "total_refuted_false_positives"
      totalNonBlockingObservations := ← reqNat "repo_ledger" es "total_non_blocking_observations"
      falsePositiveRuleTargets := fpTargets }

def encBranchRunState (br : BranchRunState) : JsonValue :=
  .obj
    [ ("branch", encBranchRef br.branch)
    , ("run_id", .str br.runId.value)
    , ("changeset_id", .str br.changeSetId.value)
    , ("submitted_head", .str br.submittedHead.value)
    , ("resweep_submitted_heads", encList (fun s => .str s.value) br.resweepSubmittedHeads)
    , ("closing_refs", encList JsonValue.str br.closingRefs)
    , ("policy", encOpt encTrustedPolicySnapshot br.policy)
    , ("changes", encList encChangeRecord br.changes)
    , ("ejected_changes", encList encChangeRecord br.ejectedChanges)
    , ("swept_changes", encList (fun c => .str c.value) br.sweptChanges)
    , ("last_observed_changed_paths", encList JsonValue.str br.lastObservedChangedPaths)
    , ("custody", encOpt encWorktreeCustody br.custody)
    , ("phase", encSM2Phase br.phase)
    , ("defects", encList encChangeDefect br.defects)
    , ("staged_closures", encList encPersistedClosureProposal br.stagedClosures)
    , ("verified_upstream_commits", encList (fun s => .str s.value) br.verifiedUpstreamCommits)
    , ("settled_effects", encList encIdempotencyKey br.settledEffects)
    , ("review_repair_rounds", JsonValue.ofNat br.reviewRepairRounds)
    , ("verify_repair_rounds", JsonValue.ofNat br.verifyRepairRounds)
    , ("auto_fix_used", encAutoFixBudgets br.autoFixUsed)
    , ("reconcile_attempts", JsonValue.ofNat br.reconcileAttempts)
    , ("step_resume_attempts", JsonValue.ofNat br.stepResumeAttempts)
    , ("ci_poll_attempts", JsonValue.ofNat br.ciPollAttempts)
    , ("sweeps_completed", JsonValue.ofNat br.sweepsCompleted)
    , ("passed_with_override", .bool br.passedWithOverride)
    , ("ci_override_rationale", encOpt (fun r => .str r.text) br.ciOverrideRationale)
    , ("step_started_at_ms", JsonValue.ofNat br.stepStartedAtMs)
    , ("round_started_at_ms", JsonValue.ofNat br.roundStartedAtMs)
    , ("last_activity_at_ms", JsonValue.ofNat br.lastActivityAtMs) ]

def decBranchRunState (v : JsonValue) : Except DecodeError BranchRunState := do
  let es ← jsonObjectStrict "branch_run_state" v
    [ "branch", "run_id", "changeset_id", "submitted_head", "resweep_submitted_heads",
      "closing_refs", "policy",
      "changes", "ejected_changes", "swept_changes", "last_observed_changed_paths",
      "custody", "phase", "defects", "staged_closures", "verified_upstream_commits",
      "settled_effects", "review_repair_rounds", "verify_repair_rounds",
      "auto_fix_used", "reconcile_attempts", "step_resume_attempts",
      "ci_poll_attempts", "sweeps_completed", "passed_with_override",
      "ci_override_rationale", "step_started_at_ms", "round_started_at_ms",
      "last_activity_at_ms" ]
  let resweepSubmittedHeads ←
    match optField es "resweep_submitted_heads" with
    | none => .ok []
    | some hv => decodeList "branch_run_state.resweep_submitted_heads" (decodeStringWith "commit_sha" CommitSha.parse) hv
  .ok
    { branch := ← decBranchRef (← reqField "branch_run_state" es "branch")
      runId := ← RunId.parse (← reqStr "branch_run_state" es "run_id")
      changeSetId := ← ChangeSetId.parse (← reqStr "branch_run_state" es "changeset_id")
      submittedHead := ← CommitSha.parse (← reqStr "branch_run_state" es "submitted_head")
      resweepSubmittedHeads := resweepSubmittedHeads
      closingRefs := ← reqStrList "branch_run_state" es "closing_refs"
      policy := ← decOpt decTrustedPolicySnapshot (optField es "policy")
      changes := ← reqList "branch_run_state" es "changes" decChangeRecord
      ejectedChanges := ← reqList "branch_run_state" es "ejected_changes" decChangeRecord
      sweptChanges := ← reqList "branch_run_state" es "swept_changes" (decodeStringWith "change_id" ChangeId.parse)
      lastObservedChangedPaths := ← reqStrList "branch_run_state" es "last_observed_changed_paths"
      custody := ← decOpt decWorktreeCustody (optField es "custody")
      phase := ← decSM2Phase (← reqField "branch_run_state" es "phase")
      defects := ← reqList "branch_run_state" es "defects" decChangeDefect
      stagedClosures := ← reqList "branch_run_state" es "staged_closures" decPersistedClosureProposal
      verifiedUpstreamCommits := ← reqList "branch_run_state" es "verified_upstream_commits" (decodeStringWith "commit_sha" CommitSha.parse)
      settledEffects := ← reqList "branch_run_state" es "settled_effects" decIdempotencyKey
      reviewRepairRounds := ← reqNat "branch_run_state" es "review_repair_rounds"
      verifyRepairRounds := ← reqNat "branch_run_state" es "verify_repair_rounds"
      autoFixUsed := ← decAutoFixBudgets (← reqField "branch_run_state" es "auto_fix_used")
      reconcileAttempts := ← reqNat "branch_run_state" es "reconcile_attempts"
      stepResumeAttempts := ← reqNat "branch_run_state" es "step_resume_attempts"
      ciPollAttempts := ← reqNat "branch_run_state" es "ci_poll_attempts"
      sweepsCompleted := ← reqNat "branch_run_state" es "sweeps_completed"
      passedWithOverride := ← reqBool "branch_run_state" es "passed_with_override"
      ciOverrideRationale := ← decOpt (decodeStringWith "rationale" NonVacuousRationale.parse) (optField es "ci_override_rationale")
      stepStartedAtMs := ← reqNat "branch_run_state" es "step_started_at_ms"
      roundStartedAtMs := ← reqNat "branch_run_state" es "round_started_at_ms"
      lastActivityAtMs := ← reqNat "branch_run_state" es "last_activity_at_ms" }

def encKernelState (s : KernelState) : JsonValue :=
  .obj
    [ ("ledger", encRepoLedger s.ledger)
    , ("seq_no", JsonValue.ofNat s.seqNo)
    , ("last_timestamp_ms", JsonValue.ofNat s.lastTimestampMs)
    , ("branch_runs", encList encBranchRunState s.branchRuns) ]

def decKernelState (v : JsonValue) : Except DecodeError KernelState := do
  let es ← jsonObjectStrict "kernel_state" v ["ledger", "seq_no", "last_timestamp_ms", "branch_runs"]
  .ok
    { ledger := ← decRepoLedger (← reqField "kernel_state" es "ledger")
      seqNo := ← reqNat "kernel_state" es "seq_no"
      lastTimestampMs := ← reqNat "kernel_state" es "last_timestamp_ms"
      branchRuns := ← reqList "kernel_state" es "branch_runs" decBranchRunState }

def encodeSnapshot (snap : Snapshot) : JsonValue :=
  .obj
    [ ("schema_version", JsonValue.ofNat snap.schemaVersion)
    , ("repo", .str snap.repo.value)
    , ("snapshot_seq", JsonValue.ofNat snap.snapshotSeq)
    , ("state", encKernelState snap.state) ]

def decodeSnapshot (v : JsonValue) : Except DecodeError Snapshot := do
  let es ← jsonObjectStrict "snapshot" v ["schema_version", "repo", "snapshot_seq", "state"]
  .ok
    { schemaVersion := ← reqNat "snapshot" es "schema_version"
      repo := ← RepoId.parse (← reqStr "snapshot" es "repo")
      snapshotSeq := ← reqNat "snapshot" es "snapshot_seq"
      state := ← decKernelState (← reqField "snapshot" es "state") }

def encHonestLiveness (l : HonestLiveness) : JsonValue :=
  .str l.wireName

def decHonestLiveness (v : JsonValue) : Except DecodeError HonestLiveness :=
  match v with
  | .str "idle" => .ok .idle
  | .str "working" => .ok .working
  | .str "parked" => .ok .parked
  | .str "terminal" => .ok .terminal
  | _ => .error (errMsg "honest_liveness" "unknown liveness value")

def encodeRunStatusView (v : RunStatusView) : JsonValue :=
  .obj
    [ ("repo", .str v.repo.value)
    , ("branch", encOpt encBranchRef v.branch)
    , ("run_id", encOpt (fun r => .str r.value) v.runId)
    , ("changeset_id", encOpt (fun c => .str c.value) v.changeSetId)
    , ("liveness", encHonestLiveness v.liveness)
    , ("parked", .bool v.parked)
    , ("awaiting_agent", .bool v.awaitingAgent)
    , ("has_gate", .bool v.hasGate)
    , ("active_step", encOpt encCheckStep v.activeStep)
    , ("pending_recheck", encList encCheckStep v.pendingRecheck)
    , ("sweeps_completed", JsonValue.ofNat v.sweepsCompleted)
    , ("repair_rounds", JsonValue.ofNat v.repairRounds)
    , ("fix_budget", JsonValue.ofNat v.fixBudget)
    , ("open_defect_count", JsonValue.ofNat v.openDefectCount)
    , ("passed_with_override", .bool v.passedWithOverride)
    , ("step_started_at_ms", encOpt JsonValue.ofNat v.stepStartedAtMs)
    , ("round_started_at_ms", encOpt JsonValue.ofNat v.roundStartedAtMs)
    , ("last_activity_at_ms", encOpt JsonValue.ofNat v.lastActivityAtMs)
    , ("awaiting_effect_key", encOpt encIdempotencyKey v.awaitingEffectKey)
    , ("parking_reasons", encList encParkingReason v.parkingReasons) ]

def decodeRunStatusView (v : JsonValue) : Except DecodeError RunStatusView := do
  let es ← jsonObjectStrict "run_status_view" v
    [ "repo", "branch", "run_id", "changeset_id", "liveness", "parked",
      "awaiting_agent", "has_gate", "active_step", "pending_recheck",
      "sweeps_completed", "repair_rounds", "fix_budget", "open_defect_count",
      "passed_with_override", "step_started_at_ms", "round_started_at_ms",
      "last_activity_at_ms", "awaiting_effect_key", "parking_reasons" ]
  .ok
    { repo := ← RepoId.parse (← reqStr "run_status_view" es "repo")
      branch := ← decOpt decBranchRef (optField es "branch")
      runId := ← decOpt (decodeStringWith "run_id" RunId.parse) (optField es "run_id")
      changeSetId := ← decOpt (decodeStringWith "changeset_id" ChangeSetId.parse) (optField es "changeset_id")
      liveness := ← decHonestLiveness (← reqField "run_status_view" es "liveness")
      parked := ← reqBool "run_status_view" es "parked"
      awaitingAgent := ← reqBool "run_status_view" es "awaiting_agent"
      hasGate := ← reqBool "run_status_view" es "has_gate"
      activeStep := ← decOpt decCheckStep (optField es "active_step")
      pendingRecheck := ← reqList "run_status_view" es "pending_recheck" decCheckStep
      sweepsCompleted := ← reqNat "run_status_view" es "sweeps_completed"
      repairRounds := ← reqNat "run_status_view" es "repair_rounds"
      fixBudget := ← reqNat "run_status_view" es "fix_budget"
      openDefectCount := ← reqNat "run_status_view" es "open_defect_count"
      passedWithOverride := ← reqBool "run_status_view" es "passed_with_override"
      stepStartedAtMs := ← optNat "run_status_view" es "step_started_at_ms"
      roundStartedAtMs := ← optNat "run_status_view" es "round_started_at_ms"
      lastActivityAtMs := ← optNat "run_status_view" es "last_activity_at_ms"
      awaitingEffectKey := ← decOpt decIdempotencyKey (optField es "awaiting_effect_key")
      parkingReasons := ← reqList "run_status_view" es "parking_reasons" decParkingReason }

def encodeFVWindowMetrics (w : FVWindowMetrics) : JsonValue :=
  .obj
    [ ("window_days", JsonValue.ofNat w.windowDays)
    , ("changes_entered", JsonValue.ofNat w.changesEntered)
    , ("confirmed_defects_observed", JsonValue.ofNat w.confirmedDefectsObserved)
    , ("fix_rework_rounds", JsonValue.ofNat w.fixReworkRounds)
    , ("gate_escapes", JsonValue.ofNat w.gateEscapes)
    , ("confirmed_defects_per_1000_changes", JsonValue.ofNat w.confirmedDefectsPer1000Changes)
    , ("fix_rework_per_1000_changes", JsonValue.ofNat w.fixReworkPer1000Changes)
    , ("gate_escapes_per_1000_changes", JsonValue.ofNat w.gateEscapesPer1000Changes) ]

def decodeFVWindowMetrics (v : JsonValue) : Except DecodeError FVWindowMetrics := do
  let es ← jsonObjectStrict "fv_window_metrics" v
    [ "window_days", "changes_entered", "confirmed_defects_observed",
      "fix_rework_rounds", "gate_escapes", "confirmed_defects_per_1000_changes",
      "fix_rework_per_1000_changes", "gate_escapes_per_1000_changes" ]
  .ok
    { windowDays := ← reqNat "fv_window_metrics" es "window_days"
      changesEntered := ← reqNat "fv_window_metrics" es "changes_entered"
      confirmedDefectsObserved := ← reqNat "fv_window_metrics" es "confirmed_defects_observed"
      fixReworkRounds := ← reqNat "fv_window_metrics" es "fix_rework_rounds"
      gateEscapes := ← reqNat "fv_window_metrics" es "gate_escapes"
      confirmedDefectsPer1000Changes := ← reqNat "fv_window_metrics" es "confirmed_defects_per_1000_changes"
      fixReworkPer1000Changes := ← reqNat "fv_window_metrics" es "fix_rework_per_1000_changes"
      gateEscapesPer1000Changes := ← reqNat "fv_window_metrics" es "gate_escapes_per_1000_changes" }

def encodeFVMetricsView (m : FVMetricsView) : JsonValue :=
  .obj
    [ ("repo", .str m.repo.value)
    , ("total_passed_changesets", JsonValue.ofNat m.totalPassedChangeSets)
    , ("pass1_clean_changesets", JsonValue.ofNat m.pass1CleanChangeSets)
    , ("total_changes_observed", JsonValue.ofNat m.totalChangesObserved)
    , ("total_confirmed_defects_observed", JsonValue.ofNat m.totalConfirmedDefectsObserved)
    , ("total_fix_rework_rounds", JsonValue.ofNat m.totalFixReworkRounds)
    , ("total_refuted_false_positives", JsonValue.ofNat m.totalRefutedFalsePositives)
    , ("total_non_blocking_observations", JsonValue.ofNat m.totalNonBlockingObservations)
    , ("false_positive_rule_targets", encList (fun (r?, n) => .obj [("repo", encOpt (fun r => .str r.value) r?), ("count", JsonValue.ofNat n)]) m.falsePositiveRuleTargets)
    , ("standing_eliminated_count", JsonValue.ofNat m.standingEliminatedCount)
    , ("standing_deferred_active_count", JsonValue.ofNat m.standingDeferredActiveCount)
    , ("standing_deferred_expired_count", JsonValue.ofNat m.standingDeferredExpiredCount)
    , ("standing_falsified_count", JsonValue.ofNat m.standingFalsifiedCount)
    , ("standing_accepted_risk_count", JsonValue.ofNat m.standingAcceptedRiskCount)
    , ("gate_escape_count", JsonValue.ofNat m.gateEscapeCount)
    , ("confirmed_defects_per_1000_changes", JsonValue.ofNat m.confirmedDefectsPer1000Changes)
    , ("fix_rework_per_1000_changes", JsonValue.ofNat m.fixReworkPer1000Changes)
    , ("gate_escapes_per_1000_changes", JsonValue.ofNat m.gateEscapesPer1000Changes) ]

def decodeFVMetricsView (v : JsonValue) : Except DecodeError FVMetricsView := do
  let es ← jsonObjectStrict "fv_metrics_view" v
    [ "repo", "total_passed_changesets", "pass1_clean_changesets",
      "total_changes_observed", "total_confirmed_defects_observed",
      "total_fix_rework_rounds", "total_refuted_false_positives",
      "total_non_blocking_observations", "false_positive_rule_targets",
      "standing_eliminated_count", "standing_deferred_active_count",
      "standing_deferred_expired_count", "standing_falsified_count",
      "standing_accepted_risk_count", "gate_escape_count",
      "confirmed_defects_per_1000_changes", "fix_rework_per_1000_changes",
      "gate_escapes_per_1000_changes" ]
  let fpTargets ← reqList "fv_metrics_view" es "false_positive_rule_targets" fun item => do
    let fes ← jsonObjectStrict "fp_target_entry" item ["repo", "count"]
    let r? ← decOpt (decodeStringWith "repo_id" RepoId.parse) (optField fes "repo")
    let cnt ← reqNat "fp_target_entry" fes "count"
    .ok (r?, cnt)
  .ok
    { repo := ← RepoId.parse (← reqStr "fv_metrics_view" es "repo")
      totalPassedChangeSets := ← reqNat "fv_metrics_view" es "total_passed_changesets"
      pass1CleanChangeSets := ← reqNat "fv_metrics_view" es "pass1_clean_changesets"
      totalChangesObserved := ← reqNat "fv_metrics_view" es "total_changes_observed"
      totalConfirmedDefectsObserved := ← reqNat "fv_metrics_view" es "total_confirmed_defects_observed"
      totalFixReworkRounds := ← reqNat "fv_metrics_view" es "total_fix_rework_rounds"
      totalRefutedFalsePositives := ← reqNat "fv_metrics_view" es "total_refuted_false_positives"
      totalNonBlockingObservations := ← reqNat "fv_metrics_view" es "total_non_blocking_observations"
      falsePositiveRuleTargets := fpTargets
      standingEliminatedCount := ← reqNat "fv_metrics_view" es "standing_eliminated_count"
      standingDeferredActiveCount := ← reqNat "fv_metrics_view" es "standing_deferred_active_count"
      standingDeferredExpiredCount := ← reqNat "fv_metrics_view" es "standing_deferred_expired_count"
      standingFalsifiedCount := ← reqNat "fv_metrics_view" es "standing_falsified_count"
      standingAcceptedRiskCount := ← reqNat "fv_metrics_view" es "standing_accepted_risk_count"
      gateEscapeCount := ← reqNat "fv_metrics_view" es "gate_escape_count"
      confirmedDefectsPer1000Changes := ← reqNat "fv_metrics_view" es "confirmed_defects_per_1000_changes"
      fixReworkPer1000Changes := ← reqNat "fv_metrics_view" es "fix_rework_per_1000_changes"
      gateEscapesPer1000Changes := ← reqNat "fv_metrics_view" es "gate_escapes_per_1000_changes" }

def encodeRollingFVMetricsView (r : RollingFVMetricsView) : JsonValue :=
  .obj
    [ ("lifetime", encodeFVMetricsView r.lifetime)
    , ("window_7d", encodeFVWindowMetrics r.window7d)
    , ("window_30d", encodeFVWindowMetrics r.window30d) ]

def decodeRollingFVMetricsView (v : JsonValue) : Except DecodeError RollingFVMetricsView := do
  let es ← jsonObjectStrict "rolling_fv_metrics_view" v ["lifetime", "window_7d", "window_30d"]
  .ok
    { lifetime := ← decodeFVMetricsView (← reqField "rolling_fv_metrics_view" es "lifetime")
      window7d := ← decodeFVWindowMetrics (← reqField "rolling_fv_metrics_view" es "window_7d")
      window30d := ← decodeFVWindowMetrics (← reqField "rolling_fv_metrics_view" es "window_30d") }

def parseAndDecode {α : Type} (boundary : String) (f : JsonValue → Except DecodeError α) (raw : String) :
    Except DecodeError α := do
  match parseJson raw with
  | .error e => .error (errMsg boundary e.format)
  | .ok v => f v

def encodeSnapshotJson (snap : Snapshot) : String :=
  renderJson (encodeSnapshot snap)

def decodeSnapshotJson (raw : String) : Except DecodeError Snapshot :=
  parseAndDecode "snapshot" decodeSnapshot raw

def encodeJournalEntryJson (entry : JournalEntry) (reviewIgnoreHint : List String := []) : String :=
  renderJson (encodeJournalEntry entry reviewIgnoreHint)

def decodeJournalEntryJson (raw : String) : Except DecodeError JournalEntry :=
  parseAndDecode "journal_entry" decodeJournalEntry raw

def encodePersistedEventJson (ev : PersistedEvent) (reviewIgnoreHint : List String := []) : String :=
  renderJson (encodePersistedEvent ev reviewIgnoreHint)

def decodePersistedEventJson (raw : String) : Except DecodeError PersistedEvent :=
  parseAndDecode "persisted_event" decodePersistedEvent raw

def encodePendingEffectJson (p : PendingEffect) : String :=
  renderJson (encodePendingEffect p)

def decodePendingEffectJson (raw : String) : Except DecodeError PendingEffect :=
  parseAndDecode "pending_effect" decodePendingEffect raw

def encodeEffectCommandJson (cmd : EffectCommand) : String :=
  renderJson (encodeEffectCommand cmd)

def decodeEffectCommandJson (raw : String) : Except DecodeError EffectCommand :=
  parseAndDecode "effect_command" decodeEffectCommand raw

def encodeRunStatusViewJson (v : RunStatusView) : String :=
  renderJson (encodeRunStatusView v)

def decodeRunStatusViewJson (raw : String) : Except DecodeError RunStatusView :=
  parseAndDecode "run_status_view" decodeRunStatusView raw

def encodeFVMetricsViewJson (m : FVMetricsView) : String :=
  renderJson (encodeFVMetricsView m)

def decodeFVMetricsViewJson (raw : String) : Except DecodeError FVMetricsView :=
  parseAndDecode "fv_metrics_view" decodeFVMetricsView raw

def encodeRollingFVMetricsViewJson (r : RollingFVMetricsView) : String :=
  renderJson (encodeRollingFVMetricsView r)

def decodeRollingFVMetricsViewJson (raw : String) : Except DecodeError RollingFVMetricsView :=
  parseAndDecode "rolling_fv_metrics_view" decodeRollingFVMetricsView raw

structure V1RepoRow where
  id : String
  workingPath : String
  upstreamUrl : String
  defaultBranch : String
  createdAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1ChangeSetRow where
  id : String
  repoId : String
  branch : String
  defaultBranch : String
  mode : String
  pullRequest : Option String
  createdAt : Nat
  updatedAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1ChangeRow where
  id : String
  repoId : String
  intent : String
  authorsAndFixersJson : String
  activeChangeSetId : Option String
  bundleOrder : Nat
  createdAt : Nat
  updatedAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1RunSweptChangeRow where
  runId : String
  changeSetId : String
  repoId : String
  changeId : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1ChangeDefectRow where
  seq : Nat
  id : String
  repoId : String
  defectClass : String
  defectScope : String
  attributedChangesJson : String
  originRunIdsJson : String
  rootCausesJson : String
  contentKey : String
  repairIntroduced : Bool
  instanceClosureJson : Option String
  systemicClosureJson : Option String
  settled : Bool
  createdAt : Nat
  updatedAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1DefectAttributionRow where
  defectId : String
  changeId : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1TwoPartClosureRow where
  defectId : String
  repoId : String
  defectClass : String
  defectScope : String
  instanceClosureJson : String
  systemicClosureJson : String
  createdAt : Nat
  updatedAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1StandingClosureRow where
  repoId : String
  defectClass : String
  defectScope : String
  state : String
  closureJson : Option String
  seenOccurrencesJson : String
  watermarkJson : Option String
  churnThreshold : Nat
  cleanVerifications : Nat
  lastReopenRationale : Option String
  updatedAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1ChurnWatermarkRow where
  repoId : String
  defectClass : String
  defectScope : String
  acknowledgedCount : Nat
  acknowledgedBy : String
  rationale : String
  updatedAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1GateEscapeRow where
  seq : Nat
  id : String
  repoId : String
  changeSetId : String
  defectClass : String
  defectScope : String
  description : String
  recordedAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1GateEscapeChangeRow where
  escapeId : String
  changeId : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1RunRow where
  id : String
  repoId : String
  branch : String
  headSha : String
  submittedHeadSha : Option String
  status : String
  prUrl : Option String
  prState : Option String
  ciReadyAt : Option Nat
  parkedMs : Nat
  localOnly : Bool
  changeSetId : Option String
  createdAt : Nat
  updatedAt : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1StepResultRow where
  id : String
  runId : String
  stepName : String
  stepOrder : Nat
  status : String
  exitCode : Option Int64
  durationMs : Option Nat
  findingsJson : Option String
  carriedFrom : Option String
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1StepRoundRow where
  stepResultId : String
  round : Nat
  triggerType : String
  findingsJson : Option String
  fixSummary : Option String
  durationMs : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure V1TableCounts where
  domainChangeSets : Nat := 0
  domainChanges : Nat := 0
  domainRunSweptChanges : Nat := 0
  domainChangeDefects : Nat := 0
  domainChangeDefectAttributions : Nat := 0
  domainTwoPartClosures : Nat := 0
  domainStandingClosures : Nat := 0
  domainChurnWatermarks : Nat := 0
  domainGateEscapes : Nat := 0
  domainGateEscapeChanges : Nat := 0
  deriving @[expose] DecidableEq, @[expose] Repr

def V1TableCounts.add (a b : V1TableCounts) : V1TableCounts :=
  { domainChangeSets := a.domainChangeSets + b.domainChangeSets
    domainChanges := a.domainChanges + b.domainChanges
    domainRunSweptChanges := a.domainRunSweptChanges + b.domainRunSweptChanges
    domainChangeDefects := a.domainChangeDefects + b.domainChangeDefects
    domainChangeDefectAttributions := a.domainChangeDefectAttributions + b.domainChangeDefectAttributions
    domainTwoPartClosures := a.domainTwoPartClosures + b.domainTwoPartClosures
    domainStandingClosures := a.domainStandingClosures + b.domainStandingClosures
    domainChurnWatermarks := a.domainChurnWatermarks + b.domainChurnWatermarks
    domainGateEscapes := a.domainGateEscapes + b.domainGateEscapes
    domainGateEscapeChanges := a.domainGateEscapeChanges + b.domainGateEscapeChanges }

def encodeV1TableCounts (c : V1TableCounts) : JsonValue :=
  .obj
    [ ("domain_changesets", JsonValue.ofNat c.domainChangeSets)
    , ("domain_changes", JsonValue.ofNat c.domainChanges)
    , ("domain_run_swept_changes", JsonValue.ofNat c.domainRunSweptChanges)
    , ("domain_change_defects", JsonValue.ofNat c.domainChangeDefects)
    , ("domain_change_defect_attributions", JsonValue.ofNat c.domainChangeDefectAttributions)
    , ("domain_two_part_closures", JsonValue.ofNat c.domainTwoPartClosures)
    , ("domain_standing_closures", JsonValue.ofNat c.domainStandingClosures)
    , ("domain_churn_watermarks", JsonValue.ofNat c.domainChurnWatermarks)
    , ("domain_gate_escapes", JsonValue.ofNat c.domainGateEscapes)
    , ("domain_gate_escape_changes", JsonValue.ofNat c.domainGateEscapeChanges) ]

def decodeV1TableCounts (v : JsonValue) : Except DecodeError V1TableCounts := do
  let es ← jsonObjectStrict "v1_table_counts" v
    [ "domain_changesets", "domain_changes", "domain_run_swept_changes",
      "domain_change_defects", "domain_change_defect_attributions",
      "domain_two_part_closures", "domain_standing_closures",
      "domain_churn_watermarks", "domain_gate_escapes", "domain_gate_escape_changes" ]
  .ok
    { domainChangeSets := ← reqNat "v1_table_counts" es "domain_changesets"
      domainChanges := ← reqNat "v1_table_counts" es "domain_changes"
      domainRunSweptChanges := ← reqNat "v1_table_counts" es "domain_run_swept_changes"
      domainChangeDefects := ← reqNat "v1_table_counts" es "domain_change_defects"
      domainChangeDefectAttributions := ← reqNat "v1_table_counts" es "domain_change_defect_attributions"
      domainTwoPartClosures := ← reqNat "v1_table_counts" es "domain_two_part_closures"
      domainStandingClosures := ← reqNat "v1_table_counts" es "domain_standing_closures"
      domainChurnWatermarks := ← reqNat "v1_table_counts" es "domain_churn_watermarks"
      domainGateEscapes := ← reqNat "v1_table_counts" es "domain_gate_escapes"
      domainGateEscapeChanges := ← reqNat "v1_table_counts" es "domain_gate_escape_changes" }

structure V1PerChangeWindowStats where
  windowDays : Nat
  changesEntered : Nat
  confirmedDefects : Nat
  repairRounds : Nat
  gateEscapes : Nat
  firstPassCleanChanges : Nat
  observedWallDurationChanges : Nat
  totalInGateWallMs : Nat
  avgInGateWallMs : Option Nat
  confirmedDefectsPer1000 : Nat
  fixReworkPer1000 : Nat
  gateEscapesPer1000 : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

def encodeV1PerChangeWindowStats (w : V1PerChangeWindowStats) : JsonValue :=
  .obj
    [ ("window_days", JsonValue.ofNat w.windowDays)
    , ("changes_entered", JsonValue.ofNat w.changesEntered)
    , ("confirmed_defects", JsonValue.ofNat w.confirmedDefects)
    , ("repair_rounds", JsonValue.ofNat w.repairRounds)
    , ("gate_escapes", JsonValue.ofNat w.gateEscapes)
    , ("first_pass_clean_changes", JsonValue.ofNat w.firstPassCleanChanges)
    , ("observed_wall_duration_changes", JsonValue.ofNat w.observedWallDurationChanges)
    , ("total_in_gate_wall_ms", JsonValue.ofNat w.totalInGateWallMs)
    , ("avg_in_gate_wall_ms", encOpt JsonValue.ofNat w.avgInGateWallMs)
    , ("confirmed_defects_per_1000_changes", JsonValue.ofNat w.confirmedDefectsPer1000)
    , ("fix_rework_per_1000_changes", JsonValue.ofNat w.fixReworkPer1000)
    , ("gate_escapes_per_1000_changes", JsonValue.ofNat w.gateEscapesPer1000) ]

def decodeV1PerChangeWindowStats (v : JsonValue) : Except DecodeError V1PerChangeWindowStats := do
  let es ← jsonObjectStrict "v1_per_change_window_stats" v
    [ "window_days", "changes_entered", "confirmed_defects", "repair_rounds",
      "gate_escapes", "first_pass_clean_changes", "observed_wall_duration_changes",
      "total_in_gate_wall_ms", "avg_in_gate_wall_ms",
      "confirmed_defects_per_1000_changes", "fix_rework_per_1000_changes",
      "gate_escapes_per_1000_changes" ]
  .ok
    { windowDays := ← reqNat "v1_per_change_window_stats" es "window_days"
      changesEntered := ← reqNat "v1_per_change_window_stats" es "changes_entered"
      confirmedDefects := ← reqNat "v1_per_change_window_stats" es "confirmed_defects"
      repairRounds := ← reqNat "v1_per_change_window_stats" es "repair_rounds"
      gateEscapes := ← reqNat "v1_per_change_window_stats" es "gate_escapes"
      firstPassCleanChanges := ← reqNat "v1_per_change_window_stats" es "first_pass_clean_changes"
      observedWallDurationChanges := ← reqNat "v1_per_change_window_stats" es "observed_wall_duration_changes"
      totalInGateWallMs := ← reqNat "v1_per_change_window_stats" es "total_in_gate_wall_ms"
      avgInGateWallMs := ← optNat "v1_per_change_window_stats" es "avg_in_gate_wall_ms"
      confirmedDefectsPer1000 := ← reqNat "v1_per_change_window_stats" es "confirmed_defects_per_1000_changes"
      fixReworkPer1000 := ← reqNat "v1_per_change_window_stats" es "fix_rework_per_1000_changes"
      gateEscapesPer1000 := ← reqNat "v1_per_change_window_stats" es "gate_escapes_per_1000_changes" }

structure V1PerChangeFVTelemetry where
  repo : RepoId
  totalChangeSets : Nat
  lifetime : V1PerChangeWindowStats
  window7d : V1PerChangeWindowStats
  window30d : V1PerChangeWindowStats
  deriving @[expose] DecidableEq, @[expose] Repr

def encodeV1PerChangeFVTelemetry (t : V1PerChangeFVTelemetry) : JsonValue :=
  .obj
    [ ("repo", .str t.repo.value)
    , ("total_changesets", JsonValue.ofNat t.totalChangeSets)
    , ("lifetime", encodeV1PerChangeWindowStats t.lifetime)
    , ("window_7d", encodeV1PerChangeWindowStats t.window7d)
    , ("window_30d", encodeV1PerChangeWindowStats t.window30d) ]

def decodeV1PerChangeFVTelemetry (v : JsonValue) : Except DecodeError V1PerChangeFVTelemetry := do
  let es ← jsonObjectStrict "v1_per_change_fv_telemetry" v
    ["repo", "total_changesets", "lifetime", "window_7d", "window_30d"]
  .ok
    { repo := ← RepoId.parse (← reqStr "v1_per_change_fv_telemetry" es "repo")
      totalChangeSets := ← reqNat "v1_per_change_fv_telemetry" es "total_changesets"
      lifetime := ← decodeV1PerChangeWindowStats (← reqField "v1_per_change_fv_telemetry" es "lifetime")
      window7d := ← decodeV1PerChangeWindowStats (← reqField "v1_per_change_fv_telemetry" es "window_7d")
      window30d := ← decodeV1PerChangeWindowStats (← reqField "v1_per_change_fv_telemetry" es "window_30d") }

def encodeV1PerChangeFVTelemetryJson (t : V1PerChangeFVTelemetry) : String :=
  renderJson (encodeV1PerChangeFVTelemetry t)

def decodeV1PerChangeFVTelemetryJson (raw : String) : Except DecodeError V1PerChangeFVTelemetry :=
  parseAndDecode "v1_per_change_fv_telemetry" decodeV1PerChangeFVTelemetry raw

structure V1DatabaseDump where
  repos : List V1RepoRow
  changeSets : List V1ChangeSetRow
  changes : List V1ChangeRow
  runSweptChanges : List V1RunSweptChangeRow
  changeDefects : List V1ChangeDefectRow
  defectAttributions : List V1DefectAttributionRow
  twoPartClosures : List V1TwoPartClosureRow
  standingClosures : List V1StandingClosureRow
  churnWatermarks : List V1ChurnWatermarkRow
  gateEscapes : List V1GateEscapeRow
  gateEscapeChanges : List V1GateEscapeChangeRow
  runs : List V1RunRow
  stepResults : List V1StepResultRow
  stepRounds : List V1StepRoundRow
  droppedYamlBlobCount : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

def V1DatabaseDump.sourceCounts (d : V1DatabaseDump) : V1TableCounts :=
  { domainChangeSets := d.changeSets.length
    domainChanges := d.changes.length
    domainRunSweptChanges := d.runSweptChanges.length
    domainChangeDefects := d.changeDefects.length
    domainChangeDefectAttributions := d.defectAttributions.length
    domainTwoPartClosures := d.twoPartClosures.length
    domainStandingClosures := d.standingClosures.length
    domainChurnWatermarks := d.churnWatermarks.length
    domainGateEscapes := d.gateEscapes.length
    domainGateEscapeChanges := d.gateEscapeChanges.length }

structure V1RepoMigrationPlan where
  repo : RepoId
  rawRepoIds : List String
  ownership : RepoOwnership
  snapshot : Snapshot
  rollingFV : RollingFVMetricsView
  perChangeFV : V1PerChangeFVTelemetry
  tableCounts : V1TableCounts
  changeSets : List V1ChangeSetRow
  changes : List V1ChangeRow
  runSweptChanges : List V1RunSweptChangeRow
  changeDefects : List V1ChangeDefectRow
  defectAttributions : List V1DefectAttributionRow
  twoPartClosures : List V1TwoPartClosureRow
  standingClosures : List V1StandingClosureRow
  churnWatermarks : List V1ChurnWatermarkRow
  gateEscapes : List V1GateEscapeRow
  gateEscapeChanges : List V1GateEscapeChangeRow
  deriving DecidableEq

def normV1Token (s : String) : String :=
  String.ofList ((asciiLower (trimStr s)).toList.map fun c => if c == '_' then '-' else c)

def v1TimestampToMs (ts : Nat) : Nat :=
  if ts >= 100000000000 then ts else ts * 1000

def deriveV1DeterministicSha (hashHex : String → String) (tag : String) : Except DecodeError CommitSha :=
  let h := String.ofList ((hashHex ("vandv-v1-migrated-sha:" ++ tag)).toList.take 40)
  CommitSha.parse h

def parseV1ShaOrDerive (hashHex : String → String) (raw? : Option String) (tag : String) :
    Except DecodeError CommitSha :=
  match raw? with
  | none => deriveV1DeterministicSha hashHex tag
  | some raw =>
    let t := trimStr raw
    if t.isEmpty then deriveV1DeterministicSha hashHex tag
    else CommitSha.parse t

def parseV1Principal (raw : String) : Except DecodeError Principal :=
  match normV1Token raw with
  | "human-owner" | "human" => .ok .humanOwner
  | "authorized-owner-coordinator" | "authorized-owner-agent" | "authorized-coordinator" | "coordinator" =>
    .ok .authorizedOwnerCoordinator
  | "independent-checker" | "checker" => .ok .independentChecker
  | "author-or-fixer" => .ok .authorOrFixer
  | other => .error (.unauthorizedPrincipal other)

def parseV1ResponseOrigin (raw : String) : Except DecodeError ResponseOrigin :=
  match normV1Token raw with
  | "explicit-interactive" | "interactive" | "interactive-cli" | "tui" | "human" | "operator" | "user" =>
    .ok .explicitInteractive
  | "unattended-automation" | "unattended" | "auto" | "auto-fix" | "auto-yes" | "automated" | "axi" =>
    .ok .unattendedAutomation
  | other => .error (.rehydrationError s!"unknown v1 response origin: {other}")

def parseV1AuthorityRecord (repo : RepoId) (actorRaw kindRaw originRaw : String) :
    Except DecodeError PersistedAuthorityRecord := do
  let actor ← ActorId.parse actorRaw
  let principal ← parseV1Principal kindRaw
  let origin ← parseV1ResponseOrigin originRaw
  let wasOwner :=
    match principal with
    | .humanOwner | .authorizedOwnerCoordinator => true
    | .independentChecker | .authorOrFixer => false
  let originWire :=
    match origin with
    | .explicitInteractive => "explicit-interactive"
    | .unattendedAutomation => "unattended-automation"
  decodePersistedAuthority
    { repoId := repo.value
      actorId := actor.value
      principal := principal.wireName
      origin := originWire
      wasOwnerAuthority := wasOwner }

def maxV1LegacyScopeBytes : Nat := 256

def hasV1TraversalSegment (s : String) : Bool :=
  (s.splitOn "/").any fun seg =>
    let norm := String.ofList (seg.toList.map fun c =>
      if c == ',' || c == ';' || c == ' ' || c == '{' || c == '}' ||
         c == '(' || c == ')' || c == '[' || c == ']' || c == ':' then '\n' else c)
    (norm.splitOn "\n").any (fun p => p == "..")

def hasV1UnsafeScopeChar (s : String) : Bool :=
  s.toList.any fun c => isControlChar c || (isUnicodeWhitespace c && c != ' ')

def buildV1LegacySlug (s : String) : String :=
  let rec collapse : List Char → Bool → List Char → List Char
    | [], _, acc => acc.reverse
    | c :: rest, prevDash, acc =>
      let keep := ('a' <= c && c <= 'z') || ('0' <= c && c <= '9')
      if keep then
        collapse rest false (c :: acc)
      else if prevDash || acc.isEmpty then
        collapse rest true acc
      else
        collapse rest true ('-' :: acc)
  let raw := collapse (asciiLower s).toList true []
  let trimmed := (raw.take 48).reverse.dropWhile (· == '-') |>.reverse
  if trimmed.isEmpty then "scope" else String.ofList trimmed

def canonicalizeV1LegacyScope (hashHex : String → String) (t : String) :
    Except DecodeError SpecificScope :=
  let slug := buildV1LegacySlug t
  let h16 := String.ofList ((hashHex ("vandv-v1-legacy-scope:" ++ t)).toList.take 16)
  SpecificScope.parsePackageDir ("v1-legacy-scope/" ++ slug ++ "-" ++ h16) true

def parseV1SpecificScope (hashHex : String → String) (raw : String) :
    Except DecodeError SpecificScope :=
  if hasV1UnsafeScopeChar raw then
    .error (.controlCharacters "defect_scope")
  else
    let t := trimStr raw
    let low := asciiLower t
    if t.isEmpty || low == "repo-wide" || low == "repo_wide" then
      .error (.invalidScope "empty or repo-wide scope cannot parse as SpecificScope")
    else if t.utf8ByteSize > maxV1LegacyScopeBytes then
      .error (.tooLong "defect_scope" t.utf8ByteSize maxV1LegacyScopeBytes)
    else if t.startsWith "/" ||
            (t.splitOn ",").any (fun p => (trimStr p).startsWith "/") ||
            t.toList.contains '\\' ||
            hasV1TraversalSegment t then
      .error (.invalidScope s!"unsafe v1 scope path refused: {raw}")
    else if low.startsWith "file:" then
      let inner := trimStr (String.ofList (t.toList.drop 5))
      if inner.isEmpty || inner.startsWith "/" then
        .error (.invalidScope s!"invalid v1 file scope: {raw}")
      else
        match SpecificScope.parseRepoFile inner true with
        | .ok sc => .ok sc
        | .error _ => canonicalizeV1LegacyScope hashHex t
    else if low.startsWith "dir:" then
      let inner := trimStr (String.ofList (t.toList.drop 4))
      if inner.isEmpty || inner.startsWith "/" then
        .error (.invalidScope s!"invalid v1 dir scope: {raw}")
      else
        match SpecificScope.parsePackageDir inner true with
        | .ok sc => .ok sc
        | .error _ => canonicalizeV1LegacyScope hashHex t
    else if low.startsWith "rule:" then
      let inner := trimStr (String.ofList (t.toList.drop 5))
      if inner.isEmpty then
        .error (.invalidScope s!"invalid v1 rule scope: {raw}")
      else
        match SpecificScope.parseKnownRule t with
        | .ok sc => .ok sc
        | .error _ => canonicalizeV1LegacyScope hashHex t
    else
      let segs := t.splitOn "/"
      let lastSeg := segs.reverse.head?.getD ""
      let direct :=
        if lastSeg.toList.contains '.' && !lastSeg.startsWith "." then
          SpecificScope.parseRepoFile t true
        else
          SpecificScope.parsePackageDir t true
      match direct with
      | .ok sc => .ok sc
      | .error _ => canonicalizeV1LegacyScope hashHex t

def isValidV1RepoPathSegment (seg : String) : Bool :=
  !seg.isEmpty && seg != "." && seg != ".." &&
    seg.toList.all fun c =>
      isAsciiLetter c || isAsciiDigit c || c == '-' || c == '_' || c == '.'

def isValidV1OwnerRepoSlug (slug : String) : Bool :=
  match slug.splitOn "/" with
  | [owner, repo] =>
    !owner.startsWith "-" && !owner.endsWith "-" &&
      isValidV1RepoPathSegment owner && isValidV1RepoPathSegment repo
  | _ => false

def stripV1GitSuffix (s : String) : String :=
  if s.endsWith ".git" && s.length > 4 then
    String.ofList (s.toList.take (s.length - 4))
  else
    s

def stripV1AuthorityUserAndPort (authority : String) : Option String :=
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

def canonicalOwnerRepoFromRemoteUrl (url : String) : Option String :=
  let u := trimStr url
  let uLow := asciiLower u
  if uLow.startsWith "https://" then
    let after := String.ofList (u.toList.drop 8)
    match after.splitOn "/" with
    | [hostPart, owner, repoPart] =>
      match stripV1AuthorityUserAndPort hostPart with
      | none => none
      | some _ =>
        let slug := owner ++ "/" ++ stripV1GitSuffix repoPart
        if isValidV1OwnerRepoSlug slug then some slug else none
    | _ => none
  else if uLow.startsWith "ssh://" then
    let after := String.ofList (u.toList.drop 6)
    match after.splitOn "/" with
    | [hostPart, owner, repoPart] =>
      match stripV1AuthorityUserAndPort hostPart with
      | none => none
      | some _ =>
        let slug := owner ++ "/" ++ stripV1GitSuffix repoPart
        if isValidV1OwnerRepoSlug slug then some slug else none
    | _ => none
  else if VandVShell.Git.isValidScpSshRemote u then
    match u.splitOn ":" with
    | [hostPart, pathPart] =>
      match stripV1AuthorityUserAndPort hostPart with
      | none => none
      | some _ =>
        let trimmedPath :=
          if pathPart.startsWith "/" then (pathPart.dropPrefix "/").toString else pathPart
        match trimmedPath.splitOn "/" with
        | [owner, repoPart] =>
          let slug := owner ++ "/" ++ stripV1GitSuffix repoPart
          if isValidV1OwnerRepoSlug slug then some slug else none
        | _ => none
    | _ => none
  else
    none

def parseV1DefectSource
    (hashHex : String → String)
    (resolveRepo : String → Except DecodeError RepoId)
    (rawRepo rawClass rawScope : String) :
    Except DecodeError DefectSource := do
  let repo ← resolveRepo rawRepo
  let tc := trimStr rawClass
  let cls? ←
    if tc.isEmpty then .ok none
    else .ok (some (← DefectClass.parse (normV1Token tc)))
  if hasV1UnsafeScopeChar rawScope then
    .error (.controlCharacters "defect_scope")
  else
    let ts := trimStr rawScope
    let low := asciiLower ts
    let sc? ←
      if ts.isEmpty || low == "repo-wide" || low == "repo_wide" then .ok none
      else .ok (some (← parseV1SpecificScope hashHex rawScope))
    DefectSource.construct repo cls? sc?

def decodeV1ActorListJson (rawJson : String) : Except DecodeError (NonEmptyList ActorId) := do
  let v ← match parseJson rawJson with
    | .ok val => .ok val
    | .error e => .error (errMsg "v1.authors_and_fixers" e.format)
  match v with
  | .arr [] =>
    let sentinel ← ActorId.parse "v1-unknown-author"
    .ok (NonEmptyList.singleton sentinel)
  | _ => decodeNel "v1.authors_and_fixers" (decodeStringWith "actor_id" ActorId.parse) v

def decodeV1ChangeIdsJson (rawJson : String) : Except DecodeError OccurrenceKey := do
  let v ← match parseJson rawJson with
    | .ok val => .ok val
    | .error e => .error (errMsg "v1.attributed_changes" e.format)
  let nel ← decodeNel "v1.attributed_changes" (decodeStringWith "change_id" ChangeId.parse) v
  .ok (OccurrenceKey.normalize nel)

def decodeV1RunIdsJson (rawJson : String) : Except DecodeError (List RunId) := do
  let v ← match parseJson rawJson with
    | .ok val => .ok val
    | .error e => .error (errMsg "v1.origin_run_ids" e.format)
  decodeList "v1.origin_run_ids" (decodeStringWith "run_id" RunId.parse) v

def decodeV1RootCausesJson (rawJson : String) : Except DecodeError (NonEmptyList RootCause) := do
  let v ← match parseJson rawJson with
    | .ok val => .ok val
    | .error e => .error (errMsg "v1.root_causes" e.format)
  decodeNel "v1.root_causes" (fun item => do
    let es ← jsonObjectStrict "v1.root_cause" item ["stage", "summary"]
    let st ← SDLCStage.parse (asciiLower (trimStr (← reqStr "v1.root_cause" es "stage")))
    RootCause.construct st (← reqStr "v1.root_cause" es "summary")) v

def decodeV1InstanceClosureJson
    (resolveRepo : String → Except DecodeError RepoId)
    (expectedRepo : RepoId)
    (rawJson : String) :
    Except DecodeError InstanceClosure := do
  let v ← match parseJson rawJson with
    | .ok val => .ok val
    | .error e => .error (errMsg "v1.instance_closure" e.format)
  let es ← jsonObjectStrict "v1.instance_closure" v
    ["kind", "repo", "owner_actor", "owner_kind", "owner_origin", "rationale", "attributed_changes"]
  match normV1Token (← reqStr "v1.instance_closure" es "kind") with
  | "fixed-before-landing" => .ok .fixedBeforeLanding
  | "scoped-shipped-exception" =>
    let repo ← resolveRepo (← reqStr "v1.instance_closure" es "repo")
    if repo != expectedRepo then
      .error (.crossRepoAuthority expectedRepo.value repo.value)
    else
      let actorRaw ← reqStr "v1.instance_closure" es "owner_actor"
      let kindRaw ← reqStr "v1.instance_closure" es "owner_kind"
      let origRaw ← reqStr "v1.instance_closure" es "owner_origin"
      let recAuth ← parseV1AuthorityRecord repo actorRaw kindRaw origRaw
      let rat ← NonVacuousRationale.parse (← reqStr "v1.instance_closure" es "rationale")
      let cids ← reqNel "v1.instance_closure" es "attributed_changes" (decodeStringWith "change_id" ChangeId.parse)
      .ok (.scopedShippedException repo recAuth rat (OccurrenceKey.normalize cids))
  | other => .error (errMsg "v1.instance_closure" s!"unknown v1 instance closure kind: {other}")

def parseV1DeferralBounds (rawBounds : List String) (trackingRef? : Option String) :
    Except DecodeError (NonEmptyList DeferralBound) := do
  let parsed ← mapExcept (fun raw =>
    match normV1Token raw with
    | "guard-bloat" => .ok DeferralBound.guardBloat
    | "external-reality-limit" => .ok DeferralBound.externalRealityLimit
    | "proportionality" => .ok DeferralBound.proportionality
    | "pending-cross-repo-landing" =>
      match trackingRef? with
      | none => .error (.invalidTrackingRef "pending-cross-repo-landing requires tracking_ref")
      | some refRaw => do .ok (.pendingCrossRepoLanding (← TrackingRef.parse refRaw))
    | other => .error (errMsg "v1.deferral_bounds" s!"unknown v1 deferral bound: {other}")) rawBounds
  match NonEmptyList.ofList? parsed with
  | some nel => .ok nel
  | none => .error (.emptyCollection "v1.deferral_bounds")

structure DecodedV1SystemicPayload where
  closure : SystemicClosure
  eliminationState? : Option String
  deferralState? : Option String
  acceptanceState? : Option String
  deriving DecidableEq

def decodeV1SystemicClosureJson
    (hashHex : String → String)
    (resolveRepo : String → Except DecodeError RepoId)
    (expectedSource : DefectSource)
    (fallbackShaTag : String)
    (rawJson : String) : Except DecodeError DecodedV1SystemicPayload := do
  let v ← match parseJson rawJson with
    | .ok val => .ok val
    | .error e => .error (errMsg "v1.systemic_closure" e.format)
  let es ← jsonObjectStrict "v1.systemic_closure" v
    [ "kind", "repo", "defect_class", "defect_scope",
      "certifier_actor", "certifier_kind", "certifier_origin",
      "owner_actor", "owner_kind", "owner_origin",
      "elimination_forms", "elimination_state", "landed_commit",
      "deferral_bounds", "deferral_state", "tracking_ref",
      "rationale", "acceptance_state" ]
  let repoRaw ← reqStr "v1.systemic_closure" es "repo"
  let clsRaw := (← optStr "v1.systemic_closure" es "defect_class").getD ""
  let scRaw := (← optStr "v1.systemic_closure" es "defect_scope").getD ""
  let src ← parseV1DefectSource hashHex resolveRepo repoRaw clsRaw scRaw
  if src != expectedSource then
    .error (errMsg "v1.systemic_closure" s!"source mismatch: expected {expectedSource.render}, got {src.render}")
  else
    match normV1Token (← reqStr "v1.systemic_closure" es "kind") with
    | "eliminated-upstream" =>
      let cert ← parseV1AuthorityRecord src.repo
        (← reqStr "v1.systemic_closure" es "certifier_actor")
        (← reqStr "v1.systemic_closure" es "certifier_kind")
        (← reqStr "v1.systemic_closure" es "certifier_origin")
      let rawForms ← reqNel "v1.systemic_closure" es "elimination_forms"
        (decodeStringWith "elimination_form" (fun s => EliminationForm.parse (normV1Token s)))
      let eState ← match (← optStr "v1.systemic_closure" es "elimination_state").map normV1Token with
        | none => .ok none
        | some "valid" => .ok (some "valid")
        | some "active" => .ok (some "active")
        | some "falsified" => .ok (some "falsified")
        | some other => .error (errMsg "v1.systemic_closure" s!"unknown elimination_state '{other}'")
      let sha ← parseV1ShaOrDerive hashHex (← optStr "v1.systemic_closure" es "landed_commit") fallbackShaTag
      .ok { closure := .eliminatedUpstream src rawForms cert sha, eliminationState? := eState, deferralState? := none, acceptanceState? := none }
    | "deferred-within-bounds" =>
      let cert ← parseV1AuthorityRecord src.repo
        (← reqStr "v1.systemic_closure" es "certifier_actor")
        (← reqStr "v1.systemic_closure" es "certifier_kind")
        (← reqStr "v1.systemic_closure" es "certifier_origin")
      let rawBounds ← reqStrList "v1.systemic_closure" es "deferral_bounds"
      let trRef? ← optStr "v1.systemic_closure" es "tracking_ref"
      let bounds ← parseV1DeferralBounds rawBounds trRef?
      let dState ← match (← optStr "v1.systemic_closure" es "deferral_state").map normV1Token with
        | none => .ok none
        | some "active" => .ok (some "active")
        | some "expired" => .ok (some "expired")
        | some other => .error (errMsg "v1.systemic_closure" s!"unknown deferral_state '{other}'")
      .ok { closure := .deferredWithinBounds src bounds cert, eliminationState? := none, deferralState? := dState, acceptanceState? := none }
    | "owner-accepted-risk" =>
      let ownerRec ← parseV1AuthorityRecord src.repo
        (← reqStr "v1.systemic_closure" es "owner_actor")
        (← reqStr "v1.systemic_closure" es "owner_kind")
        (← reqStr "v1.systemic_closure" es "owner_origin")
      let rat ← NonVacuousRationale.parse (← reqStr "v1.systemic_closure" es "rationale")
      let aState ← match (← optStr "v1.systemic_closure" es "acceptance_state").map normV1Token with
        | none => .ok none
        | some "active" => .ok (some "active")
        | some "reopened" => .ok (some "reopened")
        | some other => .error (errMsg "v1.systemic_closure" s!"unknown acceptance_state '{other}'")
      .ok { closure := .ownerAcceptedRisk src ownerRec rat, eliminationState? := none, deferralState? := none, acceptanceState? := aState }
    | other => .error (errMsg "v1.systemic_closure" s!"unknown v1 systemic closure kind: {other}")

def decodeV1OccurrenceSetsJson (rawJson : String) : Except DecodeError (List OccurrenceKey) := do
  let v ← match parseJson rawJson with
    | .ok val => .ok val
    | .error e => .error (errMsg "v1.seen_occurrences" e.format)
  decodeList "v1.seen_occurrences" (fun item => do
    let nel ← decodeNel "v1.seen_occurrence" (decodeStringWith "change_id" ChangeId.parse) item
    .ok (OccurrenceKey.normalize nel)) v

def makeV1OwnerWatermark (source : DefectSource) (ackCount : Nat) (ackByRaw ratRaw : String) :
    Except DecodeError ChurnWatermark := do
  let actor ← ActorId.parse ackByRaw
  let rat ← NonVacuousRationale.parse ratRaw
  let auth ← decodePersistedAuthority
    { repoId := source.repo.value
      actorId := actor.value
      principal := "human-owner"
      origin := "explicit-interactive"
      wasOwnerAuthority := true }
  .ok { source, acknowledgedCount := ackCount, acknowledgedBy := auth, rationale := rat }

def decodeV1WatermarkJson (source : DefectSource) (rawJson : String) :
    Except DecodeError ChurnWatermark := do
  let v ← match parseJson rawJson with
    | .ok val => .ok val
    | .error e => .error (errMsg "v1.churn_watermark" e.format)
  let es ← jsonObjectStrict "v1.churn_watermark" v ["acknowledged_count", "acknowledged_by", "rationale"]
  makeV1OwnerWatermark source
    (← reqNat "v1.churn_watermark" es "acknowledged_count")
    (← reqStr "v1.churn_watermark" es "acknowledged_by")
    (← reqStr "v1.churn_watermark" es "rationale")

def validateV1ChangeSetMode (rawMode : String) (activeCount : Nat) : Except DecodeError Unit :=
  match normV1Token rawMode with
  | "single-implicit" | "single" =>
    if activeCount <= 1 then .ok ()
    else .error (errMsg "v1.changeset.mode" s!"single-implicit changeset has {activeCount} active changes")
  | "manifest-multi-change" | "multi-change" | "manifest" => .ok ()
  | other => .error (errMsg "v1.changeset.mode" s!"unknown v1 changeset mode: {other}")

def v1RunPassedGate (r : V1RunRow) : Bool :=
  if r.localOnly then false
  else
    let prSt := (r.prState.map (fun s => asciiLower (trimStr s))).getD ""
    if prSt == "closed" then false
    else
      match asciiLower (trimStr r.status) with
      | "completed" | "checks_passed" | "checks-passed" => true
      | "running" | "ci_monitor_interrupted" => r.ciReadyAt.isSome
      | _ => false

def v1GateRunMatchesPipelineRun
    (gateRunId pipelineRunId : String)
    (runCsId? : Option String)
    (gateRunCsId : String)
    (exactRunIds : List String) : Bool :=
  let pr := trimStr pipelineRunId
  if pr.isEmpty then false
  else
    let csOk :=
      match runCsId? with
      | some wcs =>
        let tw := trimStr wcs
        tw.isEmpty || gateRunCsId.isEmpty || gateRunCsId == tw
      | none => true
    if !csOk then false
    else if gateRunId == pr then true
    else if exactRunIds.contains gateRunId then false
    else
      let prefixStr := pr ++ "-"
      if !gateRunId.startsWith prefixStr then false
      else
        let rest := (gateRunId.dropPrefix prefixStr).toString
        match rest.splitOn "-" |>.reverse with
        | seqStr :: stagePartsRev =>
          let stage := asciiLower (String.intercalate "-" stagePartsRev.reverse)
          let validSeq :=
            !seqStr.isEmpty && seqStr.toList.all isAsciiDigit && seqStr != "0" && !seqStr.startsWith "0"
          validSeq && (stage == "clean" || stage == "review" || stage == "verify" || stage == "test" ||
            stage == "document" || stage == "lint" || stage == "push")
        | _ => false

def v1RunsForChangeSet (cs : V1ChangeSetRow) (runs : List V1RunRow)
    (swept : List V1RunSweptChangeRow) : List V1RunRow :=
  let csSwept := swept.filter (fun s => s.changeSetId == cs.id)
  let exactRunIds := runs.map (fun r => trimStr r.id)
  runs.filter fun r =>
    r.changeSetId == some cs.id ||
    csSwept.any (fun s => v1GateRunMatchesPipelineRun s.runId r.id r.changeSetId s.changeSetId exactRunIds)

def v1ChangeSetPassedGate
    (cs : V1ChangeSetRow)
    (runs : List V1RunRow)
    (swept : List V1RunSweptChangeRow) : Bool :=
  let csRuns := v1RunsForChangeSet cs runs swept
  let hasPr := match cs.pullRequest with | some p => !(trimStr p).isEmpty | none => false
  if csRuns.isEmpty then
    hasPr
  else if csRuns.any (fun r => v1RunPassedGate r && (r.prState.map (fun s => asciiLower (trimStr s))) == some "merged") then
    true
  else
    let sorted := csRuns.mergeSort fun a b =>
      if a.createdAt != b.createdAt then a.createdAt >= b.createdAt else a.id >= b.id
    match sorted.head? with
    | some latest => v1RunPassedGate latest
    | none => false

def isV1FixRoundTrigger (raw : String) : Bool :=
  let low := asciiLower (trimStr raw)
  low == "auto_fix" || low == "user_fix" || low == "fix" || low == "repair" ||
  low.startsWith "auto_fix" || low.startsWith "user_fix" || low.startsWith "fix_" || low.startsWith "ci_fix"

def v1FindingsJsonHasActionableDefect (raw? : Option String) : Bool :=
  match raw? with
  | none => false
  | some raw =>
    let t := trimStr raw
    if t.isEmpty then false
    else
      match parseJson t with
      | .error _ => false
      | .ok (.obj es) =>
        let items :=
          match jsonFindEntry es "findings" with
          | some (.arr xs) => xs
          | _ =>
            match jsonFindEntry es "items" with
            | some (.arr xs) => xs
            | _ => []
        items.any fun item =>
          match item with
          | .obj ies =>
            let act := match jsonFindEntry ies "action" with | some (.str s) => asciiLower (trimStr s) | _ => ""
            let sev := match jsonFindEntry ies "severity" with | some (.str s) => asciiLower (trimStr s) | _ => ""
            (act != "" && act != "no_op" && act != "no-op") || sev == "error" || sev == "warning"
          | _ => false
      | .ok _ => false

def v1FixSummaryIsDirectEdit (raw? : Option String) : Bool :=
  match raw? with
  | none => false
  | some raw => asciiLower (trimStr raw) == "changes applied"

def v1StepObservedDurationMs (step : V1StepResultRow) (rounds : List V1StepRoundRow) : Option Nat :=
  match step.durationMs with
  | some d => some d
  | none =>
    let pos := rounds.filter (fun r => r.durationMs > 0)
    if pos.isEmpty then none
    else some (pos.foldl (fun acc r => acc + r.durationMs) 0)

structure V1RunTelemetry where
  runId : String
  gateFixRounds : Nat
  pass1HadDefect : Bool
  hasGateWallDuration : Bool
  gateWallMs : Nat
  deriving DecidableEq

def evaluateV1RunTelemetry
    (run : V1RunRow)
    (steps : List V1StepResultRow)
    (allRounds : List V1StepRoundRow) : V1RunTelemetry := Id.run do
  let mut fixRounds : Nat := 0
  let mut pass1Defect : Bool := false
  let mut hasWall : Bool := false
  let mut wallMs : Nat := 0
  for step in steps do
    let isCarried := match step.carriedFrom with | some s => !(trimStr s).isEmpty | none => false
    if !isCarried then
      let sName := asciiLower (trimStr step.stepName)
      let rounds := allRounds.filter (fun r => r.stepResultId == step.id)
      if sName != "ci" then
        match v1StepObservedDurationMs step rounds with
        | some d =>
          wallMs := wallMs + d
          hasWall := true
        | none => pure ()
      let stepFixes := (rounds.filter (fun r => isV1FixRoundTrigger r.triggerType)).length
      let hasFindings :=
        if rounds.isEmpty then v1FindingsJsonHasActionableDefect step.findingsJson
        else rounds.any (fun r => v1FindingsJsonHasActionableDefect r.findingsJson)
      let hasDirectEdit := rounds.any (fun r => v1FixSummaryIsDirectEdit r.fixSummary)
      let nonZeroExit := match step.exitCode with | some c => c != 0 | none => false
      if sName == "review" || sName == "verify" || sName == "test" ||
         sName == "document" || sName == "lint" || sName.startsWith "gate:" then
        fixRounds := fixRounds + stepFixes
        if stepFixes > 0 || hasFindings then
          pass1Defect := true
        if (sName == "document" || sName == "lint") && hasDirectEdit then
          pass1Defect := true
        if (sName == "lint" || sName == "verify" || sName == "test" || sName.startsWith "gate:") && nonZeroExit then
          pass1Defect := true
  if run.parkedMs > 0 then
    wallMs := wallMs + run.parkedMs
    hasWall := true
  { runId := run.id
    gateFixRounds := fixRounds
    pass1HadDefect := pass1Defect
    hasGateWallDuration := hasWall
    gateWallMs := wallMs }

def addNatAssoc (xs : List (ChangeId × Nat)) (k : ChangeId) (delta : Nat) : List (ChangeId × Nat) :=
  if xs.any (fun p => p.1 == k) then
    xs.map fun p => if p.1 == k then (p.1, p.2 + delta) else p
  else
    xs ++ [(k, delta)]

def lookupNatAssoc (xs : List (ChangeId × Nat)) (k : ChangeId) : Nat :=
  (xs.find? (fun p => p.1 == k)).map Prod.snd |>.getD 0

def upsertMaxAssoc (xs : List (ChangeId × Nat)) (k : ChangeId) (v : Nat) : List (ChangeId × Nat) :=
  if xs.any (fun p => p.1 == k) then
    xs.map fun p => if p.1 == k then (p.1, max p.2 v) else p
  else
    xs ++ [(k, v)]

def allocateConserved (acc : List (ChangeId × Nat)) (targets : List ChangeId) (total : Nat) :
    List (ChangeId × Nat) := Id.run do
  let sorted := sortUniqueChanges targets
  if sorted.isEmpty then return acc
  let base := total / sorted.length
  let rem := total % sorted.length
  let mut out := acc
  let mut idx : Nat := 0
  for cid in sorted do
    let share := base + if idx < rem then 1 else 0
    out := addNatAssoc out cid share
    idx := idx + 1
  return out

def computeV1PerChangeWindow
    (windowDays : Nat)
    (boundsMs : Option (Nat × Nat))
    (allChanges : List ChangeId)
    (activityMs : List (ChangeId × Nat))
    (defects : List ChangeDefect)
    (escapes : List GateEscape)
    (repairByChange : List (ChangeId × Nat))
    (wallByChange : List (ChangeId × Nat))
    (hasWallChanges : List ChangeId)
    (defectiveChanges : List ChangeId)
    (pass1DirtyChanges : List ChangeId) : V1PerChangeWindowStats :=
  let winChanges :=
    match boundsMs with
    | none => allChanges
    | some (lo, hi) =>
      allChanges.filter fun cid =>
        let ts := lookupNatAssoc activityMs cid
        ts >= lo && ts <= hi
  let winDefects := defects.filter fun d =>
    d.attributedChanges.changes.toList.any fun cid => winChanges.contains cid
  let winEscapes := escapes.filter fun e =>
    e.attributedChanges.changes.toList.any fun cid => winChanges.contains cid
  let repSum := winChanges.foldl (fun acc cid => acc + lookupNatAssoc repairByChange cid) 0
  let cleanCnt := (winChanges.filter fun cid => !defectiveChanges.contains cid && !pass1DirtyChanges.contains cid).length
  let obsWallChanges := winChanges.filter fun cid => hasWallChanges.contains cid
  let wallSum := obsWallChanges.foldl (fun acc cid => acc + lookupNatAssoc wallByChange cid) 0
  let avgWall? := if obsWallChanges.isEmpty then none else some (wallSum / obsWallChanges.length)
  let nCh := winChanges.length
  { windowDays
    changesEntered := nCh
    confirmedDefects := winDefects.length
    repairRounds := repSum
    gateEscapes := winEscapes.length
    firstPassCleanChanges := cleanCnt
    observedWallDurationChanges := obsWallChanges.length
    totalInGateWallMs := wallSum
    avgInGateWallMs := avgWall?
    confirmedDefectsPer1000 := scaledPer1000 winDefects.length nCh
    fixReworkPer1000 := scaledPer1000 repSum nCh
    gateEscapesPer1000 := scaledPer1000 winEscapes.length nCh }

def computeV1RepoFVTelemetry
    (repo : RepoId)
    (csCount : Nat)
    (changeRows : List V1ChangeRow)
    (decodedChanges : List (ChangeId × Nat))
    (sweptRows : List V1RunSweptChangeRow)
    (defectRows : List (V1ChangeDefectRow × ChangeDefect × List RunId))
    (escapes : List GateEscape)
    (runs : List V1RunRow)
    (stepResults : List V1StepResultRow)
    (stepRounds : List V1StepRoundRow)
    (asOfMs : Nat) : V1PerChangeFVTelemetry := Id.run do
  let allChanges := (decodedChanges.map Prod.fst).eraseDups
  let mut defectiveAll : List ChangeId := []
  for (_, defRec, _) in defectRows do
    for cid in defRec.attributedChanges.changes.toList do
      if allChanges.contains cid && !defectiveAll.contains cid then
        defectiveAll := defectiveAll ++ [cid]
  let exactRunIds := runs.map (fun r => trimStr r.id)
  let mut repairByChange : List (ChangeId × Nat) := []
  let mut wallByChange : List (ChangeId × Nat) := []
  let mut hasWallChanges : List ChangeId := []
  let mut pass1DirtyByRun : List ChangeId := []
  let mut latestRunAt : List (ChangeId × Nat) := []
  let mut matchedChanges : List ChangeId := []
  for run in runs do
    let rSteps := stepResults.filter (fun s => s.runId == run.id)
    let tel := evaluateV1RunTelemetry run rSteps stepRounds
    let mut sweptSet : List ChangeId := []
    let mut defSet : List ChangeId := []
    for sw in sweptRows do
      if v1GateRunMatchesPipelineRun sw.runId run.id run.changeSetId sw.changeSetId exactRunIds then
        match ChangeId.parse sw.changeId with
        | .ok cid =>
          if allChanges.contains cid then
            if !sweptSet.contains cid then
              sweptSet := sweptSet ++ [cid]
            let isDefInGateRun := defectRows.any fun (_, d, originRuns) =>
              (originRuns.any (fun orid =>
                orid.value == sw.runId ||
                v1GateRunMatchesPipelineRun orid.value run.id run.changeSetId sw.changeSetId exactRunIds)) &&
              d.attributedChanges.contains cid
            if isDefInGateRun && !defSet.contains cid then
              defSet := defSet ++ [cid]
        | .error _ => pure ()
    if !sweptSet.isEmpty then
      let runTsMs := v1TimestampToMs run.createdAt
      for cid in sweptSet do
        latestRunAt := upsertMaxAssoc latestRunAt cid runTsMs
        if !matchedChanges.contains cid then
          matchedChanges := matchedChanges ++ [cid]
      if tel.gateFixRounds > 0 then
        let targets := if !defSet.isEmpty then defSet else sweptSet
        repairByChange := allocateConserved repairByChange targets tel.gateFixRounds
      if tel.hasGateWallDuration then
        wallByChange := allocateConserved wallByChange sweptSet tel.gateWallMs
        for cid in sweptSet do
          if !hasWallChanges.contains cid then
            hasWallChanges := hasWallChanges ++ [cid]
      if tel.pass1HadDefect && defSet.isEmpty then
        for cid in sweptSet do
          if !pass1DirtyByRun.contains cid then
            pass1DirtyByRun := pass1DirtyByRun ++ [cid]
  let mut activityMs : List (ChangeId × Nat) := []
  for (cid, createdAt) in decodedChanges do
    let tsMs :=
      if matchedChanges.contains cid then lookupNatAssoc latestRunAt cid
      else v1TimestampToMs createdAt
    activityMs := upsertMaxAssoc activityMs cid tsMs
  let _ := changeRows
  let allDefects := defectRows.map (fun t => t.2.1)
  let cutoff7d := asOfMs - 7 * millisPerDay
  let cutoff30d := asOfMs - 30 * millisPerDay
  let life := computeV1PerChangeWindow 0 none allChanges activityMs allDefects escapes
    repairByChange wallByChange hasWallChanges defectiveAll pass1DirtyByRun
  let w7 := computeV1PerChangeWindow 7 (some (cutoff7d, asOfMs)) allChanges activityMs allDefects escapes
    repairByChange wallByChange hasWallChanges defectiveAll pass1DirtyByRun
  let w30 := computeV1PerChangeWindow 30 (some (cutoff30d, asOfMs)) allChanges activityMs allDefects escapes
    repairByChange wallByChange hasWallChanges defectiveAll pass1DirtyByRun
  { repo, totalChangeSets := csCount, lifetime := life, window7d := w7, window30d := w30 }

def v1WindowToCoreWindow (w : V1PerChangeWindowStats) : FVWindowMetrics :=
  { windowDays := w.windowDays
    changesEntered := w.changesEntered
    confirmedDefectsObserved := w.confirmedDefects
    fixReworkRounds := w.repairRounds
    gateEscapes := w.gateEscapes
    confirmedDefectsPer1000Changes := w.confirmedDefectsPer1000
    fixReworkPer1000Changes := w.fixReworkPer1000
    gateEscapesPer1000Changes := w.gateEscapesPer1000 }

def collectV1OwnerActorsFromDefect (d : ChangeDefect) : List ActorId :=
  let fromIc :=
    match d.instanceClosure with
    | some (.scopedShippedException _ byRec _ _) =>
      if byRec.wasOwnerAuthority then [byRec.actor] else []
    | _ => []
  let fromSc :=
    match d.systemicClosure with
    | some (.ownerAcceptedRisk _ acc _) => if acc.wasOwnerAuthority then [acc.actor] else []
    | some (.eliminatedUpstream _ _ cert _) => if cert.wasOwnerAuthority then [cert.actor] else []
    | some (.deferredWithinBounds _ _ cert) => if cert.wasOwnerAuthority then [cert.actor] else []
    | none => []
  fromIc ++ fromSc

def collectV1OwnerActorsFromSM1 (r : SM1Record) : List ActorId :=
  let fromSt :=
    match r.state with
    | .eliminatedUpstream _ cert _ => if cert.wasOwnerAuthority then [cert.actor] else []
    | .deferredActive _ cert _ => if cert.wasOwnerAuthority then [cert.actor] else []
    | .ownerAcceptedRisk acc _ => if acc.wasOwnerAuthority then [acc.actor] else []
    | .reopenedByOwner p b _ =>
      (if p.wasOwnerAuthority then [p.actor] else []) ++ (if b.wasOwnerAuthority then [b.actor] else [])
    | _ => []
  let fromWm :=
    match r.watermark with
    | some w => if w.acknowledgedBy.wasOwnerAuthority then [w.acknowledgedBy.actor] else []
    | none => []
  fromSt ++ fromWm

def buildV1SM1Record
    (hashHex : String → String)
    (resolveRepo : String → Except DecodeError RepoId)
    (row : V1StandingClosureRow)
    (tableWatermark? : Option V1ChurnWatermarkRow)
    (defectsForSource : List ChangeDefect) : Except DecodeError SM1Record := do
  let source ← parseV1DefectSource hashHex resolveRepo row.repoId row.defectClass row.defectScope
  if hThresh : row.churnThreshold >= 2 then
    let occsRaw ← decodeV1OccurrenceSetsJson row.seenOccurrencesJson
    let occs := occsRaw.eraseDups
    let seenNel ← match NonEmptyList.ofList? occs with
      | some nel => .ok nel
      | none => .error (.emptyCollection s!"v1.standing_closures.seen_occurrences ({source.render})")
    let repCount := (defectsForSource.filter (·.repairIntroduced)).length
    let wmFromJson? ←
      match row.watermarkJson with
      | none => .ok none
      | some wj =>
        if (trimStr wj).isEmpty then .ok none
        else .ok (some (← decodeV1WatermarkJson source wj))
    let wmFromTable? ←
      match tableWatermark? with
      | none => .ok none
      | some tw =>
        .ok (some (← makeV1OwnerWatermark source tw.acknowledgedCount tw.acknowledgedBy tw.rationale))
    let wm? ←
      match wmFromJson?, wmFromTable? with
      | some w1, some w2 =>
        if w1.acknowledgedCount == w2.acknowledgedCount &&
           w1.acknowledgedBy.actor == w2.acknowledgedBy.actor &&
           w1.rationale == w2.rationale then .ok (some w1)
        else .error (errMsg "v1.churn_watermark" s!"standing_closures.watermark_json disagrees with domain_churn_watermarks for {source.render}")
      | some w1, none => .ok (some w1)
      | none, some w2 => .ok (some w2)
      | none, none => .ok none
    let decodedClosure? ←
      match row.closureJson with
      | none => .ok none
      | some cj =>
        if (trimStr cj).isEmpty then .ok none
        else .ok (some (← decodeV1SystemicClosureJson hashHex resolveRepo source s!"sm1:{source.render}" cj))
    let lastOcc := seenNel.toList.reverse.head?.getD seenNel.head
    let sm1State ←
      match normV1Token row.state with
      | "defect-detected" =>
        match decodedClosure? with
        | none => .ok SM1State.defectDetected
        | some _ => .error (errMsg "v1.standing_closure" s!"defect-detected must not carry an active closure_json for {source.render}")
      | "eliminated-upstream" =>
        match decodedClosure? with
        | some { closure := .eliminatedUpstream _ forms cert sha, eliminationState? := st?, .. } =>
          if st? == none || st? == some "valid" || st? == some "active" then
            .ok (.eliminatedUpstream forms cert sha)
          else
            .error (errMsg "v1.standing_closure" s!"eliminated-upstream conflicts with elimination_state for {source.render}")
        | _ => .error (errMsg "v1.standing_closure" s!"eliminated-upstream missing valid eliminated-upstream closure_json for {source.render}")
      | "elimination-falsified" =>
        match decodedClosure? with
        | some { closure := .eliminatedUpstream _ forms _ _, eliminationState? := st?, .. } =>
          if st? == none || st? == some "falsified" then
            .ok (.eliminationFalsified forms lastOcc)
          else
            .error (errMsg "v1.standing_closure" s!"elimination-falsified conflicts with non-falsified elimination_state for {source.render}")
        | _ => .error (errMsg "v1.standing_closure" s!"elimination-falsified missing prior elimination_forms in closure_json for {source.render}")
      | "deferred-active" =>
        match decodedClosure? with
        | some { closure := .deferredWithinBounds _ bounds cert, deferralState? := st?, .. } =>
          if st? == none || st? == some "active" then
            if repCount > 0 && seenNel.length == 1 then
              let totalOccs := seenNel.length + repCount
              let wmCnt := (wm?.map (·.acknowledgedCount)).getD 0
              let unack := totalOccs - wmCnt
              let trig :=
                if unack >= row.churnThreshold then DeferralExpiryTrigger.chronicChurnBreach unack row.churnThreshold
                else DeferralExpiryTrigger.repairIntroducedDefect lastOcc
              .ok (.deferredExpired bounds trig)
            else
              .ok (.deferredActive bounds cert seenNel.head)
          else
            .error (errMsg "v1.standing_closure" s!"deferred-active conflicts with expired deferral_state for {source.render}")
        | _ => .error (errMsg "v1.standing_closure" s!"deferred-active missing valid deferred-within-bounds closure_json for {source.render}")
      | "deferred-expired" =>
        match decodedClosure? with
        | some { closure := .deferredWithinBounds _ bounds _, deferralState? := st?, .. } =>
          if st? == none || st? == some "expired" then
            let totalOccs := seenNel.length + repCount
            let wmCnt := (wm?.map (·.acknowledgedCount)).getD 0
            let unack := totalOccs - wmCnt
            let trig :=
              if unack >= row.churnThreshold then DeferralExpiryTrigger.chronicChurnBreach unack row.churnThreshold
              else if repCount > 0 then DeferralExpiryTrigger.repairIntroducedDefect lastOcc
              else DeferralExpiryTrigger.recurrenceOnDistinctChange lastOcc
            .ok (.deferredExpired bounds trig)
          else
            .error (errMsg "v1.standing_closure" s!"deferred-expired conflicts with active deferral_state for {source.render}")
        | _ => .error (errMsg "v1.standing_closure" s!"deferred-expired missing prior deferral_bounds in closure_json for {source.render}")
      | "owner-accepted-risk" =>
        match decodedClosure? with
        | some { closure := .ownerAcceptedRisk _ acc rat, acceptanceState? := st?, .. } =>
          if st? == none || st? == some "active" then
            .ok (.ownerAcceptedRisk acc rat)
          else
            .error (errMsg "v1.standing_closure" s!"owner-accepted-risk conflicts with reopened acceptance_state for {source.render}")
        | _ => .error (errMsg "v1.standing_closure" s!"owner-accepted-risk missing valid owner-accepted-risk closure_json for {source.render}")
      | "reopened-by-owner" =>
        match decodedClosure?, row.lastReopenRationale with
        | some { closure := .ownerAcceptedRisk _ priorAcc _, acceptanceState? := st?, .. }, some rawReopen =>
          if st? == none || st? == some "reopened" then
            let reopenRat ← NonVacuousRationale.parse rawReopen
            .ok (.reopenedByOwner priorAcc priorAcc reopenRat)
          else
            .error (errMsg "v1.standing_closure" s!"reopened-by-owner conflicts with active acceptance_state for {source.render}")
        | _, _ => .error (errMsg "v1.standing_closure" s!"reopened-by-owner missing prior owner-accepted-risk closure_json or last_reopen_rationale for {source.render}")
      | other => .error (errMsg "v1.standing_closure" s!"unknown v1 SM1 state '{other}' for {source.render}")
    .ok
      { source
        state := sm1State
        seenOccurrences := seenNel
        repairIntroducedCount := repCount
        watermark := wm?
        churnThreshold := row.churnThreshold
        thresholdValid := hThresh }
  else
    .error (.invalidThreshold row.churnThreshold)

def parseStrictCanonicalId {α : Type} (field : String) (parseFn : String → Except DecodeError α)
    (valOf : α → String) (raw : String) : Except DecodeError α := do
  let parsed ← parseFn raw
  if raw != valOf parsed then
    .error (.invalidIdentifier field s!"untrimmed raw identifier '{raw}'")
  else
    .ok parsed

def decodeV1RepoDefects
    (hashHex : String → String)
    (resolveRepo : String → Except DecodeError RepoId)
    (repo : RepoId)
    (defectRows : List V1ChangeDefectRow)
    (attrRows : List V1DefectAttributionRow)
    (tpcRows : List V1TwoPartClosureRow)
    (knownChangeIds : List ChangeId) :
    Except DecodeError (List (V1ChangeDefectRow × ChangeDefect × List RunId)) := do
  let mut out : List (V1ChangeDefectRow × ChangeDefect × List RunId) := []
  let mut parsedDefectIds : List DefectId := []
  for row in defectRows do
    let did ← parseStrictCanonicalId "v1.domain_change_defects.id" DefectId.parse (·.value) row.id
    if parsedDefectIds.contains did then
      return ← .error (.duplicateIdentifier "v1.domain_change_defects" s!"duplicate defect id '{did.value}'")
    parsedDefectIds := parsedDefectIds ++ [did]
  let defectIds := parsedDefectIds.map (·.value)
  for att in attrRows do
    if !defectIds.contains att.defectId then
      return ← .error (errMsg "v1.domain_change_defect_attributions" s!"orphan attribution for unknown defect '{att.defectId}'")
    let cid ← parseStrictCanonicalId "v1.domain_change_defect_attributions.change_id" ChangeId.parse (·.value) att.changeId
    if !knownChangeIds.contains cid then
      return ← .error (errMsg "v1.domain_change_defect_attributions" s!"attribution references unknown change '{att.changeId}'")
  for tpc in tpcRows do
    if !defectIds.contains tpc.defectId then
      return ← .error (errMsg "v1.domain_two_part_closures" s!"orphan two-part closure for unknown defect '{tpc.defectId}'")
  for row in defectRows do
    let did ← parseStrictCanonicalId "v1.domain_change_defects.id" DefectId.parse (·.value) row.id
    let src ← parseV1DefectSource hashHex resolveRepo row.repoId row.defectClass row.defectScope
    if src.repo != repo then
      return ← .error (.crossRepoAuthority repo.value src.repo.value)
    let occ ← decodeV1ChangeIdsJson row.attributedChangesJson
    let rowAttrs := attrRows.filter (fun a => a.defectId == row.id)
    let attrCids ← mapExcept (fun a => ChangeId.parse a.changeId) rowAttrs
    let attrNel ← match NonEmptyList.ofList? attrCids with
      | some nel => .ok nel
      | none => .error (.emptyCollection s!"v1.domain_change_defect_attributions ({row.id})")
    if OccurrenceKey.normalize attrNel != occ then
      return ← .error (errMsg "v1.domain_change_defect_attributions" s!"attribution rows disagree with attributed_changes_json for defect '{row.id}'")
    let originRuns ← decodeV1RunIdsJson row.originRunIdsJson
    let rootCauses ← decodeV1RootCausesJson row.rootCausesJson
    let ckey := trimStr row.contentKey
    if ckey.isEmpty || hasForbiddenControl ckey false then
      return ← .error (.emptyValue s!"v1.domain_change_defects.content_key ({row.id})")
    let icFromDef? ← match row.instanceClosureJson with
      | none => .ok none
      | some s => if (trimStr s).isEmpty then .ok none else .ok (some (← decodeV1InstanceClosureJson resolveRepo repo s))
    let scFromDef? ← match row.systemicClosureJson with
      | none => .ok none
      | some s =>
        if (trimStr s).isEmpty then .ok none
        else .ok (some (← decodeV1SystemicClosureJson hashHex resolveRepo src s!"def:{row.id}" s).closure)
    let (icFinal?, scFinal?) ←
      match tpcRows.find? (fun t => t.defectId == row.id) with
      | none => .ok (icFromDef?, scFromDef?)
      | some tpc =>
        let tpcSrc ← parseV1DefectSource hashHex resolveRepo tpc.repoId tpc.defectClass tpc.defectScope
        if tpcSrc != src then
          .error (errMsg "v1.domain_two_part_closures" s!"two-part closure source mismatch for defect '{row.id}'")
        else
          let icTpc ← decodeV1InstanceClosureJson resolveRepo repo tpc.instanceClosureJson
          let scTpc := (← decodeV1SystemicClosureJson hashHex resolveRepo src s!"def:{row.id}" tpc.systemicClosureJson).closure
          let icOk := match icFromDef? with | none => true | some x => x == icTpc
          let scOk := match scFromDef? with | none => true | some x => x == scTpc
          if !icOk || !scOk then
            .error (errMsg "v1.domain_two_part_closures" s!"two-part closure disagrees with defect row for '{row.id}'")
          else
            .ok (some icTpc, some scTpc)
    if row.settled && (icFinal?.isNone || scFinal?.isNone) then
      return ← .error (errMsg "v1.domain_change_defects" s!"settled defect '{row.id}' is missing required two-part closure")
    let headSha ← deriveV1DeterministicSha hashHex s!"defect-head:{repo.value}:{row.id}"
    let desc := s!"migrated v1 defect {row.id} ({ckey})"
    let defRec : ChangeDefect :=
      { defectId := did
        source := src
        attributedChanges := occ
        rootCauses
        contentKey := ckey
        description := desc
        repairIntroduced := row.repairIntroduced
        detectedAtHead := headSha
        instanceClosure := icFinal?
        systemicClosure := scFinal? }
    out := out ++ [(row, defRec, originRuns)]
  .ok out

def decodeV1RepoGateEscapes
    (hashHex : String → String)
    (resolveRepo : String → Except DecodeError RepoId)
    (repo : RepoId)
    (escapeRows : List V1GateEscapeRow)
    (escChangeRows : List V1GateEscapeChangeRow)
    (knownCsIds : List String)
    (knownChangeIds : List ChangeId) : Except DecodeError (List GateEscape) := do
  let mut parsedEscIds : List DefectId := []
  for row in escapeRows do
    let eid ← parseStrictCanonicalId "v1.domain_gate_escapes.id" DefectId.parse (·.value) row.id
    if parsedEscIds.contains eid then
      return ← .error (.duplicateIdentifier "v1.domain_gate_escapes" s!"duplicate escape id '{eid.value}'")
    parsedEscIds := parsedEscIds ++ [eid]
  let escIds := parsedEscIds.map (·.value)
  for ec in escChangeRows do
    if !escIds.contains ec.escapeId then
      return ← .error (errMsg "v1.domain_gate_escape_changes" s!"orphan gate escape change for unknown escape '{ec.escapeId}'")
    let cid ← parseStrictCanonicalId "v1.domain_gate_escape_changes.change_id" ChangeId.parse (·.value) ec.changeId
    if !knownChangeIds.contains cid then
      return ← .error (errMsg "v1.domain_gate_escape_changes" s!"gate escape references unknown change '{ec.changeId}'")
  let mut out : List GateEscape := []
  for row in escapeRows do
    let eid ← parseStrictCanonicalId "v1.domain_gate_escapes.id" DefectId.parse (·.value) row.id
    let csId ← parseStrictCanonicalId "v1.domain_gate_escapes.changeset_id" ChangeSetId.parse (·.value) row.changeSetId
    if !knownCsIds.contains csId.value then
      return ← .error (errMsg "v1.domain_gate_escapes" s!"gate escape '{row.id}' references unknown changeset '{row.changeSetId}'")
    let src ← parseV1DefectSource hashHex resolveRepo row.repoId row.defectClass row.defectScope
    if src.repo != repo then
      return ← .error (.crossRepoAuthority repo.value src.repo.value)
    let rowChgs := escChangeRows.filter (fun ec => ec.escapeId == row.id)
    let cids ← mapExcept (fun ec => ChangeId.parse ec.changeId) rowChgs
    let nel ← match NonEmptyList.ofList? cids with
      | some n => .ok n
      | none => .error (.emptyCollection s!"v1.domain_gate_escape_changes ({row.id})")
    let desc := trimStr row.description
    if desc.isEmpty || hasForbiddenControl desc true then
      return ← .error (.emptyValue s!"v1.domain_gate_escapes.description ({row.id})")
    out := out ++
      [{ escapeId := eid
         repo
         originChangeSetId := csId
         attributedChanges := OccurrenceKey.normalize nel
         source := src
         description := desc }]
  .ok out

def buildV1BranchRunStates
    (hashHex : String → String)
    (repo : RepoId)
    (csRows : List V1ChangeSetRow)
    (changeRecords : List (V1ChangeRow × ChangeRecord))
    (sweptRows : List V1RunSweptChangeRow)
    (allDefects : List ChangeDefect)
    (sm1s : List SM1Record)
    (runs : List V1RunRow) :
    Except DecodeError (List BranchRunState × List ChangeDefect) := do
  let distinctBranches := (csRows.map (fun cs => BranchRef.stripHeadsPrefix (trimStr cs.branch))).eraseDups
  let mut branchRuns : List BranchRunState := []
  let mut placedDefectIds : List DefectId := []
  let mut usedRunIds : List RunId := []
  for brName in distinctBranches do
    let matching := csRows.filter (fun cs => BranchRef.stripHeadsPrefix (trimStr cs.branch) == brName)
    let sorted := matching.mergeSort fun a b =>
      if a.updatedAt != b.updatedAt then a.updatedAt >= b.updatedAt
      else if a.createdAt != b.createdAt then a.createdAt >= b.createdAt
      else a.id >= b.id
    if let some latestCs := sorted.head? then
      let brRef ← BranchRef.parse latestCs.branch latestCs.defaultBranch
      let csId ← ChangeSetId.parse latestCs.id
      let activePairs :=
        (changeRecords.filter fun (cr, _) => cr.activeChangeSetId == some latestCs.id).mergeSort
          fun a b => if a.1.bundleOrder != b.1.bundleOrder then a.1.bundleOrder <= b.1.bundleOrder else a.1.id <= b.1.id
      let activeRecs := activePairs.map Prod.snd
      validateV1ChangeSetMode latestCs.mode activeRecs.length
      let sweptIdsRaw :=
        ((sweptRows.filter (fun s => s.changeSetId == latestCs.id)).map (·.changeId)).eraseDups
      let sweptCids ← mapExcept ChangeId.parse sweptIdsRaw
      let fallbackRecs :=
        if !activeRecs.isEmpty then activeRecs
        else (changeRecords.filter fun (_, rec) => sweptCids.contains rec.changeId).map Prod.snd
      if !fallbackRecs.isEmpty then
        let csRuns := v1RunsForChangeSet latestCs runs sweptRows
        let latestRun? :=
          (csRuns.mergeSort fun a b => if a.createdAt != b.createdAt then a.createdAt >= b.createdAt else a.id >= b.id).head?
        let rawRunId :=
          match latestRun? with
          | some r => if !usedRunIds.any (fun u => u.value == trimStr r.id) then r.id else s!"v1-migrated-{latestCs.id}"
          | none => s!"v1-migrated-{latestCs.id}"
        let runId ← RunId.parse rawRunId
        usedRunIds := usedRunIds ++ [runId]
        let headSha ←
          parseV1ShaOrDerive hashHex
            (latestRun?.bind fun r =>
              if !(trimStr r.headSha).isEmpty then some r.headSha else r.submittedHeadSha)
            s!"cs-head:{repo.value}:{latestCs.id}"
        let prRef? ← match latestCs.pullRequest with
          | none => .ok none
          | some p => if (trimStr p).isEmpty then .ok none else .ok (some (← PullRequestRef.parse p))
        let effSwept := (fallbackRecs.map (·.changeId) ++ sweptCids).eraseDups
        let brDefects := allDefects.filter fun d =>
          !placedDefectIds.contains d.defectId &&
          d.attributedChanges.changes.toList.all (fun cid => effSwept.contains cid)
        let passed := v1ChangeSetPassedGate latestCs runs sweptRows
        let hasOv := hasActiveShippedException brDefects
        let brPhase ←
          if passed then
            if brDefects.isEmpty && !hasOv then
              .ok (SM2Phase.cleanPass headSha prRef?)
            else
              let allValid := brDefects.all fun d =>
                d.isClosed &&
                match sm1s.find? (fun r => r.source == d.source) with
                | some sm => sm.state != .defectDetected
                | none => false
              if allValid then .ok (SM2Phase.passedWithClosure headSha prRef? hasOv)
              else .error (errMsg "v1.changeset" s!"passed changeset '{latestCs.id}' has unclosed defect or defectDetected SM1 state")
          else
            .ok (SM2Phase.aborted "migrated-v1-non-passed-changeset" headSha)
        placedDefectIds := placedDefectIds ++ (brDefects.map (·.defectId))
        let tsMs := v1TimestampToMs latestCs.updatedAt
        branchRuns := branchRuns ++
          [{ branch := brRef
             runId
             changeSetId := csId
             submittedHead := headSha
             closingRefs := []
             policy := none
             changes := fallbackRecs
             ejectedChanges := []
             sweptChanges := effSwept
             lastObservedChangedPaths := []
             custody := some (.custodyReturned headSha none)
             phase := brPhase
             defects := brDefects
             stagedClosures := []
             verifiedUpstreamCommits := []
             settledEffects := []
             reviewRepairRounds := 0
             verifyRepairRounds := 0
             autoFixUsed := zeroAutoFixBudgets
             reconcileAttempts := 0
             stepResumeAttempts := 0
             ciPollAttempts := 0
             sweepsCompleted := 1
             passedWithOverride := hasOv
             ciOverrideRationale := none
             stepStartedAtMs := tsMs
             roundStartedAtMs := tsMs
             lastActivityAtMs := tsMs }]
  let ejectedDefects := allDefects.filter fun d => !placedDefectIds.contains d.defectId
  .ok (branchRuns, ejectedDefects)

def decodeV1RepoChanges
    (repo : RepoId)
    (csIds : List String)
    (changeRows : List V1ChangeRow) :
    Except String (List (V1ChangeRow × ChangeRecord) × List (ChangeId × NonEmptyList ActorId) × List (ChangeId × Nat)) := do
  let fmtDec (e : DecodeError) : String := s!"v1 decode error ({repo.value}): {reprStr e}"
  let mut seenChIds : List ChangeId := []
  let mut changePairs : List (V1ChangeRow × ChangeRecord) := []
  let mut changeAuthors : List (ChangeId × NonEmptyList ActorId) := []
  let mut changeTimestamps : List (ChangeId × Nat) := []
  for cr in changeRows do
    let cid ← match parseStrictCanonicalId "v1.domain_changes.id" ChangeId.parse (·.value) cr.id with
      | .ok x => .ok x | .error e => .error (fmtDec e)
    if seenChIds.contains cid then
      return ← .error s!"duplicate change id '{cid.value}' in repo '{repo.value}'"
    seenChIds := seenChIds ++ [cid]
    let intent ← match NonVacuousIntent.parse cr.intent with | .ok x => .ok x | .error e => .error (fmtDec e)
    let authors ← match decodeV1ActorListJson cr.authorsAndFixersJson with | .ok x => .ok x | .error e => .error (fmtDec e)
    if let some acs := cr.activeChangeSetId then
      if !(trimStr acs).isEmpty then
        let acsId ← match parseStrictCanonicalId "v1.domain_changes.active_changeset_id" ChangeSetId.parse (·.value) acs with
          | .ok x => .ok x | .error e => .error (fmtDec e)
        if !csIds.contains acsId.value then
          return ← .error s!"change '{cr.id}' references unknown active_changeset_id '{acs}'"
    let recCh : ChangeRecord := { changeId := cid, repo, intent, authorsAndFixers := authors }
    changePairs := changePairs ++ [(cr, recCh)]
    changeAuthors := changeAuthors ++ [(cid, authors)]
    changeTimestamps := changeTimestamps ++ [(cid, cr.createdAt)]
  .ok (changePairs, changeAuthors, changeTimestamps)

def expireV1Deferral
    (bounds : NonEmptyList DeferralBound)
    (seen : NonEmptyList OccurrenceKey)
    (repCount : Nat)
    (wm? : Option ChurnWatermark)
    (threshold : Nat) : SM1State :=
  let totalOccs := seen.length + repCount
  let wmCnt := (wm?.map (·.acknowledgedCount)).getD 0
  let unack := totalOccs - wmCnt
  let lastOcc := seen.toList.reverse.head?.getD seen.head
  let trig :=
    if unack >= threshold then
      DeferralExpiryTrigger.chronicChurnBreach unack threshold
    else if repCount > 0 then
      DeferralExpiryTrigger.repairIntroducedDefect lastOcc
    else
      DeferralExpiryTrigger.recurrenceOnDistinctChange lastOcc
  .deferredExpired bounds trig

def tightenV1DeferredActive
    (bounds : NonEmptyList DeferralBound)
    (cert : PersistedAuthorityRecord)
    (originOcc : OccurrenceKey)
    (seen : NonEmptyList OccurrenceKey)
    (repCount : Nat)
    (wm? : Option ChurnWatermark)
    (threshold : Nat) : SM1State :=
  let totalOccs := seen.length + repCount
  let wmCnt := (wm?.map (·.acknowledgedCount)).getD 0
  let unack := totalOccs - wmCnt
  if seen.toList != [originOcc] || repCount > 0 || unack >= threshold then
    expireV1Deferral bounds seen repCount wm? threshold
  else
    .deferredActive bounds cert originOcc

def isExplicitOwnerAuthority (rec : PersistedAuthorityRecord) : Bool :=
  rec.wasOwnerAuthority && rec.origin == .explicitInteractive

def mergeV1SM1Records
    (existing incoming : SM1Record)
    (existingUpdatedAt incomingUpdatedAt : Nat)
    (defectsForSrc : List ChangeDefect) : SM1Record :=
  let (older, newer) :=
    if incomingUpdatedAt >= existingUpdatedAt then (existing, incoming) else (incoming, existing)
  let mergedSeenList := (older.seenOccurrences.toList ++ newer.seenOccurrences.toList).eraseDups
  let mergedSeen : NonEmptyList OccurrenceKey :=
    { head := older.seenOccurrences.head
      tail := mergedSeenList.filter (· != older.seenOccurrences.head) }
  let mergedRepCount := (defectsForSrc.filter (·.repairIntroduced)).length
  let mergedThreshold := min older.churnThreshold newer.churnThreshold
  let mergedThresholdValid : mergedThreshold >= 2 := by
    simp only [mergedThreshold]
    exact Nat.le_min.mpr ⟨older.thresholdValid, newer.thresholdValid⟩
  let mergedWm? :=
    match newer.watermark, older.watermark with
    | some w1, some w2 => if w2.acknowledgedCount > w1.acknowledgedCount then some w2 else some w1
    | some w1, none => some w1
    | none, some w2 => some w2
    | none, none => none
  let newerDistinctOccs := newer.seenOccurrences.toList.filter fun occ =>
    !older.seenOccurrences.any (fun seen => occurrenceCoveredBy seen occ)
  let newerFalsifyingOcc : OccurrenceKey :=
    newerDistinctOccs.reverse.head?.getD
      (newer.seenOccurrences.toList.reverse.head?.getD newer.seenOccurrences.head)
  let finalState : SM1State :=
    match older.state, newer.state with
    | .defectDetected, .defectDetected => .defectDetected
    | .defectDetected, .deferredActive b c o =>
      tightenV1DeferredActive b c o mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .defectDetected, .deferredExpired b _ =>
      expireV1Deferral b mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .defectDetected, .eliminatedUpstream f c sha => .eliminatedUpstream f c sha
    | .defectDetected, .eliminationFalsified f occ => .eliminationFalsified f occ
    | .defectDetected, .ownerAcceptedRisk a r => .ownerAcceptedRisk a r
    | .defectDetected, .reopenedByOwner p b r => .reopenedByOwner p b r
    | .deferredActive b1 c1 o1, .defectDetected =>
      tightenV1DeferredActive b1 c1 o1 mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .deferredActive _ _ _, .deferredActive b2 c2 o2 =>
      tightenV1DeferredActive b2 c2 o2 mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .deferredActive _ _ _, .deferredExpired b2 _ =>
      expireV1Deferral b2 mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .deferredActive b1 _ _, .eliminatedUpstream f2 c2 sha2 =>
      if !newerDistinctOccs.isEmpty && !isExplicitOwnerAuthority c2 then
        expireV1Deferral b1 mergedSeen mergedRepCount mergedWm? mergedThreshold
      else
        .eliminatedUpstream f2 c2 sha2
    | .deferredActive _ _ _, .eliminationFalsified f2 occ2 => .eliminationFalsified f2 occ2
    | .deferredActive _ _ _, .ownerAcceptedRisk a2 r2 => .ownerAcceptedRisk a2 r2
    | .deferredActive _ _ _, .reopenedByOwner p2 b2 r2 => .reopenedByOwner p2 b2 r2
    | .deferredExpired b1 _, .defectDetected =>
      expireV1Deferral b1 mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .deferredExpired b1 _, .deferredActive _ _ _ =>
      expireV1Deferral b1 mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .deferredExpired _ _, .deferredExpired b2 _ =>
      expireV1Deferral b2 mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .deferredExpired b1 _, .eliminatedUpstream f2 c2 sha2 =>
      if isExplicitOwnerAuthority c2 then .eliminatedUpstream f2 c2 sha2
      else expireV1Deferral b1 mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .deferredExpired _ _, .eliminationFalsified f2 occ2 => .eliminationFalsified f2 occ2
    | .deferredExpired b1 _, .ownerAcceptedRisk a2 r2 =>
      if isExplicitOwnerAuthority a2 then .ownerAcceptedRisk a2 r2
      else expireV1Deferral b1 mergedSeen mergedRepCount mergedWm? mergedThreshold
    | .deferredExpired _ _, .reopenedByOwner p2 b2 r2 => .reopenedByOwner p2 b2 r2
    | .eliminatedUpstream f1 _ _, .defectDetected =>
      .eliminationFalsified f1 newerFalsifyingOcc
    | .eliminatedUpstream f1 _ _, .deferredActive _ _ _ =>
      .eliminationFalsified f1 newerFalsifyingOcc
    | .eliminatedUpstream f1 _ _, .deferredExpired _ _ =>
      .eliminationFalsified f1 newerFalsifyingOcc
    | .eliminatedUpstream f1 _ _, .eliminatedUpstream f2 c2 sha2 =>
      if !newerDistinctOccs.isEmpty && !isExplicitOwnerAuthority c2 then
        .eliminationFalsified f1 newerFalsifyingOcc
      else
        .eliminatedUpstream f2 c2 sha2
    | .eliminatedUpstream _ _ _, .eliminationFalsified f2 occ2 => .eliminationFalsified f2 occ2
    | .eliminatedUpstream f1 _ _, .ownerAcceptedRisk a2 r2 =>
      if isExplicitOwnerAuthority a2 then .ownerAcceptedRisk a2 r2
      else .eliminationFalsified f1 newerFalsifyingOcc
    | .eliminatedUpstream _ _ _, .reopenedByOwner p2 b2 r2 => .reopenedByOwner p2 b2 r2
    | .eliminationFalsified f1 occ1, .defectDetected =>
      .eliminationFalsified f1 (if !newerDistinctOccs.isEmpty then newerFalsifyingOcc else occ1)
    | .eliminationFalsified f1 occ1, .deferredActive _ _ _ =>
      .eliminationFalsified f1 (if !newerDistinctOccs.isEmpty then newerFalsifyingOcc else occ1)
    | .eliminationFalsified f1 occ1, .deferredExpired _ _ =>
      .eliminationFalsified f1 (if !newerDistinctOccs.isEmpty then newerFalsifyingOcc else occ1)
    | .eliminationFalsified f1 occ1, .eliminatedUpstream f2 c2 sha2 =>
      if isExplicitOwnerAuthority c2 then .eliminatedUpstream f2 c2 sha2
      else .eliminationFalsified f1 (if !newerDistinctOccs.isEmpty then newerFalsifyingOcc else occ1)
    | .eliminationFalsified _ _, .eliminationFalsified f2 occ2 => .eliminationFalsified f2 occ2
    | .eliminationFalsified f1 occ1, .ownerAcceptedRisk a2 r2 =>
      if isExplicitOwnerAuthority a2 then .ownerAcceptedRisk a2 r2
      else .eliminationFalsified f1 occ1
    | .eliminationFalsified _ _, .reopenedByOwner p2 b2 r2 => .reopenedByOwner p2 b2 r2
    | .ownerAcceptedRisk a1 r1, .defectDetected => .ownerAcceptedRisk a1 r1
    | .ownerAcceptedRisk a1 r1, .deferredActive _ _ _ => .ownerAcceptedRisk a1 r1
    | .ownerAcceptedRisk a1 r1, .deferredExpired _ _ => .ownerAcceptedRisk a1 r1
    | .ownerAcceptedRisk a1 r1, .eliminatedUpstream f2 c2 sha2 =>
      if isExplicitOwnerAuthority c2 then .eliminatedUpstream f2 c2 sha2
      else .ownerAcceptedRisk a1 r1
    | .ownerAcceptedRisk _ _, .eliminationFalsified f2 occ2 => .eliminationFalsified f2 occ2
    | .ownerAcceptedRisk _ _, .ownerAcceptedRisk a2 r2 => .ownerAcceptedRisk a2 r2
    | .ownerAcceptedRisk _ _, .reopenedByOwner p2 b2 r2 => .reopenedByOwner p2 b2 r2
    | .reopenedByOwner p1 b1 r1, .defectDetected => .reopenedByOwner p1 b1 r1
    | .reopenedByOwner p1 b1 r1, .deferredActive _ _ _ => .reopenedByOwner p1 b1 r1
    | .reopenedByOwner p1 b1 r1, .deferredExpired _ _ => .reopenedByOwner p1 b1 r1
    | .reopenedByOwner p1 b1 r1, .eliminatedUpstream f2 c2 sha2 =>
      if isExplicitOwnerAuthority c2 then .eliminatedUpstream f2 c2 sha2
      else .reopenedByOwner p1 b1 r1
    | .reopenedByOwner _ _ _, .eliminationFalsified f2 occ2 => .eliminationFalsified f2 occ2
    | .reopenedByOwner p1 b1 r1, .ownerAcceptedRisk a2 r2 =>
      if isExplicitOwnerAuthority a2 then .ownerAcceptedRisk a2 r2
      else .reopenedByOwner p1 b1 r1
    | .reopenedByOwner _ _ _, .reopenedByOwner p2 b2 r2 => .reopenedByOwner p2 b2 r2
  { source := newer.source
    state := finalState
    seenOccurrences := mergedSeen
    repairIntroducedCount := mergedRepCount
    watermark := mergedWm?
    churnThreshold := mergedThreshold
    thresholdValid := mergedThresholdValid }

def foldUnsettledV1DefectIntoSM1
    (r : SM1Record)
    (standingUpdatedAt : Nat)
    (d : ChangeDefect)
    (defectUpdatedAt : Nat)
    (defsForSrc : List ChangeDefect) : SM1Record :=
  let alreadyCovered := sm1CoversOccurrence r d.attributedChanges
  let seen' : NonEmptyList OccurrenceKey :=
    if alreadyCovered then
      r.seenOccurrences
    else if defectUpdatedAt < standingUpdatedAt then
      { head := d.attributedChanges, tail := r.seenOccurrences.toList }
    else
      r.seenOccurrences.appendList [d.attributedChanges]
  let repCount' := max r.repairIntroducedCount ((defsForSrc.filter (·.repairIntroduced)).length)
  let postStandingRecurrence :=
    (!alreadyCovered && defectUpdatedAt >= standingUpdatedAt) ||
    (d.repairIntroduced && defectUpdatedAt > standingUpdatedAt)
  let state' :=
    match r.state with
    | .deferredActive bounds cert originOcc =>
      tightenV1DeferredActive bounds cert originOcc seen' repCount' r.watermark r.churnThreshold
    | .deferredExpired bounds _ =>
      if postStandingRecurrence then
        expireV1Deferral bounds seen' repCount' r.watermark r.churnThreshold
      else
        r.state
    | .eliminatedUpstream forms _ _ =>
      if postStandingRecurrence then
        .eliminationFalsified forms d.attributedChanges
      else
        r.state
    | other => other
  { r with
    state := state'
    seenOccurrences := seen'
    repairIntroducedCount := repCount' }

def buildV1RepoSM1List
    (hashHex : String → String)
    (resolveRepo : String → Except DecodeError RepoId)
    (repo : RepoId)
    (standingRows : List V1StandingClosureRow)
    (wmRows : List V1ChurnWatermarkRow)
    (allDefectsWithTs : List (ChangeDefect × Nat)) : Except String (List SM1Record) := do
  let fmtDec (e : DecodeError) : String := s!"v1 decode error ({repo.value}): {reprStr e}"
  let allDefects := allDefectsWithTs.map Prod.fst
  let sortedStanding := standingRows.mergeSort fun a b => a.updatedAt <= b.updatedAt
  let mut sm1Entries : List (SM1Record × Nat) := []
  let mut matchedWmKeys : List (String × String × String) := []
  for sr in sortedStanding do
    let wmMatch? := wmRows.find? fun w =>
      w.repoId == sr.repoId && w.defectClass == sr.defectClass && w.defectScope == sr.defectScope
    if wmMatch?.isSome then
      matchedWmKeys := matchedWmKeys ++ [(sr.repoId, sr.defectClass, sr.defectScope)]
    let src ← match parseV1DefectSource hashHex resolveRepo sr.repoId sr.defectClass sr.defectScope with
      | .ok s => .ok s | .error e => .error (fmtDec e)
    let defsForSrc := allDefects.filter (fun d => d.source == src)
    let sm1 ← match buildV1SM1Record hashHex resolveRepo sr wmMatch? defsForSrc with
      | .ok r => .ok r | .error e => .error (fmtDec e)
    if sm1Entries.any (fun p => p.1.source == sm1.source) then
      sm1Entries := sm1Entries.map fun (cur, curTs) =>
        if cur.source == sm1.source then
          (mergeV1SM1Records cur sm1 curTs sr.updatedAt defsForSrc, max curTs sr.updatedAt)
        else
          (cur, curTs)
    else
      sm1Entries := sm1Entries ++ [(sm1, sr.updatedAt)]
  for wm in wmRows do
    if !matchedWmKeys.contains (wm.repoId, wm.defectClass, wm.defectScope) then
      return ← .error s!"orphan domain_churn_watermarks row without standing closure for '{wm.repoId}/{wm.defectClass}/{wm.defectScope}'"
  let sortedDefects := allDefectsWithTs.mergeSort fun a b => a.2 <= b.2
  for (d, defectUpdatedAt) in sortedDefects do
    if sm1Entries.any (fun p => p.1.source == d.source) then
      if d.systemicClosure.isNone then
        let defsForSrc := allDefects.filter (fun x => x.source == d.source)
        sm1Entries := sm1Entries.map fun (r, standingUpdatedAt) =>
          if r.source == d.source then
            (foldUnsettledV1DefectIntoSM1 r standingUpdatedAt d defectUpdatedAt defsForSrc, standingUpdatedAt)
          else
            (r, standingUpdatedAt)
    else
      if d.systemicClosure.isSome then
        return ← .error s!"defect '{d.defectId.value}' has systemic closure without standing closure record"
      else
        sm1Entries := sm1Entries ++
          [({ source := d.source
              state := .defectDetected
              seenOccurrences := NonEmptyList.singleton d.attributedChanges
              repairIntroducedCount := if d.repairIntroduced then 1 else 0
              watermark := none
              churnThreshold := defaultChronicChurnThreshold
              thresholdValid := by decide }, defectUpdatedAt)]
  .ok (sm1Entries.map Prod.fst)

def validateAllV1ChangeSetRows
    (csRows : List V1ChangeSetRow)
    (changePairs : List (V1ChangeRow × ChangeRecord)) : Except DecodeError Unit := do
  let mut seenPrs : List PullRequestRef := []
  for cs in csRows do
    let _ ← ChangeSetId.parse cs.id
    let _ ← BranchRef.parse cs.branch cs.defaultBranch
    let activeCount := (changePairs.filter fun (cr, _) => cr.activeChangeSetId == some cs.id).length
    validateV1ChangeSetMode cs.mode activeCount
    match cs.pullRequest with
    | none => pure ()
    | some rawPr =>
      let trimmed := trimStr rawPr
      if !trimmed.isEmpty then
        let prRef ← PullRequestRef.parse trimmed
        if seenPrs.contains prRef then
          return ← .error (.duplicateIdentifier "v1.domain_changesets.pull_request" s!"duplicate pull_request '{prRef.value}'")
        seenPrs := seenPrs ++ [prRef]
  .ok ()

def computeV1PassedChangeSets
    (repo : RepoId)
    (csRows : List V1ChangeSetRow)
    (changePairs : List (V1ChangeRow × ChangeRecord))
    (allDefects : List ChangeDefect)
    (repoRuns : List V1RunRow)
    (sweptRows : List V1RunSweptChangeRow)
    (stepResults : List V1StepResultRow)
    (stepRounds : List V1StepRoundRow) : Except String (List ChangeSetId × Nat) := do
  let fmtDec (e : DecodeError) : String := s!"v1 decode error ({repo.value}): {reprStr e}"
  let mut passedCsIds : List ChangeSetId := []
  let mut pass1CleanCs : Nat := 0
  for cs in csRows do
    if v1ChangeSetPassedGate cs repoRuns sweptRows then
      let csid ← match ChangeSetId.parse cs.id with | .ok x => .ok x | .error e => .error (fmtDec e)
      passedCsIds := passedCsIds ++ [csid]
      let activeCids :=
        (changePairs.filter fun (cr, _) => cr.activeChangeSetId == some cs.id).map (fun p => p.2.changeId)
      let sweptIdsRaw :=
        ((sweptRows.filter (fun s => s.changeSetId == cs.id)).map (·.changeId)).eraseDups
      let sweptCids ← match mapExcept ChangeId.parse sweptIdsRaw with
        | .ok xs => .ok xs | .error e => .error (fmtDec e)
      let csChangeIds := (activeCids ++ sweptCids).eraseDups
      let hadDef := allDefects.any fun d =>
        d.attributedChanges.changes.toList.any (fun cid => csChangeIds.contains cid)
      let csRuns := v1RunsForChangeSet cs repoRuns sweptRows
      let hadRunPass1Defect := csRuns.any fun r =>
        let rSteps := stepResults.filter (fun s => s.runId == r.id)
        (evaluateV1RunTelemetry r rSteps stepRounds).pass1HadDefect
      if !hadDef && !hadRunPass1Defect then
        pass1CleanCs := pass1CleanCs + 1
  .ok (passedCsIds, pass1CleanCs)

def resolveV1RepoIdViaRepos (repos : List V1RepoRow) (rawRepo : String) :
    Except DecodeError RepoId := do
  let parsedRaw ← parseStrictCanonicalId "v1.repo_id" RepoId.parse (·.value) rawRepo
  match repos.find? (fun r => r.id == rawRepo) with
  | some row =>
    match canonicalOwnerRepoFromRemoteUrl row.upstreamUrl with
    | some slug =>
      match RepoId.parse slug with
      | .ok canonical => .ok canonical
      | .error _ => .ok parsedRaw
    | none => .ok parsedRaw
  | none => .ok parsedRaw

def buildV1RepoMigrationPlan
    (hashHex : String → String)
    (dump : V1DatabaseDump)
    (repo : RepoId)
    (rawRepoIds : List String)
    (extraOwners : List ActorId)
    (fallbackOwner : ActorId)
    (asOfMs : Nat) : Except String V1RepoMigrationPlan := do
  let fmtDec (e : DecodeError) : String := s!"v1 decode error ({repo.value}): {reprStr e}"
  let resolveRepo (raw : String) : Except DecodeError RepoId := do
    if rawRepoIds.contains raw then
      .ok repo
    else
      resolveV1RepoIdViaRepos dump.repos raw
  let csRows := dump.changeSets.filter (fun r => rawRepoIds.contains r.repoId)
  let changeRows := dump.changes.filter (fun r => rawRepoIds.contains r.repoId)
  let sweptRows := dump.runSweptChanges.filter (fun r => rawRepoIds.contains r.repoId)
  let defectRows := dump.changeDefects.filter (fun r => rawRepoIds.contains r.repoId)
  let defectIds := defectRows.map (·.id)
  let attrRows := dump.defectAttributions.filter (fun r => defectIds.contains r.defectId)
  let tpcRows := dump.twoPartClosures.filter (fun r => rawRepoIds.contains r.repoId)
  let standingRows := dump.standingClosures.filter (fun r => rawRepoIds.contains r.repoId)
  let wmRows := dump.churnWatermarks.filter (fun r => rawRepoIds.contains r.repoId)
  let escRows := dump.gateEscapes.filter (fun r => rawRepoIds.contains r.repoId)
  let escIds := escRows.map (·.id)
  let escChgRows := dump.gateEscapeChanges.filter (fun r => escIds.contains r.escapeId)
  let repoRuns := dump.runs.filter (fun r => rawRepoIds.contains r.repoId)
  let mut parsedCsIds : List ChangeSetId := []
  for cs in csRows do
    let csid ← match parseStrictCanonicalId "v1.domain_changesets.id" ChangeSetId.parse (·.value) cs.id with
      | .ok x => .ok x | .error e => .error (fmtDec e)
    if parsedCsIds.contains csid then
      return ← .error s!"duplicate changeset id '{csid.value}' in repo '{repo.value}'"
    parsedCsIds := parsedCsIds ++ [csid]
  let csIds := parsedCsIds.map (·.value)
  let (changePairs, changeAuthors, changeTimestamps) ← decodeV1RepoChanges repo csIds changeRows
  match validateAllV1ChangeSetRows csRows changePairs with
  | .ok () => pure ()
  | .error e => return ← .error (fmtDec e)
  let knownChangeIds := changeAuthors.map Prod.fst
  for sw in sweptRows do
    let swCsId ← match parseStrictCanonicalId "v1.domain_run_swept_changes.changeset_id" ChangeSetId.parse (·.value) sw.changeSetId with
      | .ok x => .ok x | .error e => .error (fmtDec e)
    if !csIds.contains swCsId.value then
      return ← .error s!"domain_run_swept_changes references unknown changeset '{sw.changeSetId}'"
    let _ ← match parseStrictCanonicalId "v1.domain_run_swept_changes.run_id" RunId.parse (·.value) sw.runId with
      | .ok x => .ok x | .error e => .error (fmtDec e)
    let cid ← match parseStrictCanonicalId "v1.domain_run_swept_changes.change_id" ChangeId.parse (·.value) sw.changeId with
      | .ok x => .ok x | .error e => .error (fmtDec e)
    if !knownChangeIds.contains cid then
      return ← .error s!"domain_run_swept_changes references unknown change '{sw.changeId}'"
  let decodedDefects ← match decodeV1RepoDefects hashHex resolveRepo repo defectRows attrRows tpcRows knownChangeIds with
    | .ok xs => .ok xs | .error e => .error (fmtDec e)
  let allDefects := decodedDefects.map (fun t => t.2.1)
  let allDefectsWithTs := decodedDefects.map (fun t => (t.2.1, t.1.updatedAt))
  let sm1s ← buildV1RepoSM1List hashHex resolveRepo repo standingRows wmRows allDefectsWithTs
  let escapes ← match decodeV1RepoGateEscapes hashHex resolveRepo repo escRows escChgRows csIds knownChangeIds with
    | .ok xs => .ok xs | .error e => .error (fmtDec e)
  let (branchRuns, ejectedDefects) ←
    match buildV1BranchRunStates hashHex repo csRows changePairs sweptRows allDefects sm1s repoRuns with
    | .ok pair => .ok pair | .error e => .error (fmtDec e)
  let (passedCsIds, pass1CleanCs) ←
    computeV1PassedChangeSets repo csRows changePairs allDefects repoRuns sweptRows
      dump.stepResults dump.stepRounds
  let perChangeFV :=
    computeV1RepoFVTelemetry repo csRows.length changeRows changeTimestamps sweptRows
      decodedDefects escapes repoRuns dump.stepResults dump.stepRounds asOfMs
  let derivedOwnersRaw :=
    (allDefects.flatMap collectV1OwnerActorsFromDefect ++
     sm1s.flatMap collectV1OwnerActorsFromSM1 ++ extraOwners).eraseDups
  let ownersNel := (NonEmptyList.ofList? derivedOwnersRaw).getD (NonEmptyList.singleton fallbackOwner)
  let ownership : RepoOwnership := { repo, owners := ownersNel, humanOnlyGovernance := false }
  let ledger : RepoLedger :=
    { repo, ownership, sm1 := sm1s, changeAuthors, ejectedDefects
      passedChangeSets := passedCsIds, gateEscapes := escapes
      totalPassedChangeSets := passedCsIds.length, pass1CleanChangeSets := pass1CleanCs
      totalConfirmedDefectsObserved := allDefects.length
      totalFixReworkRounds := perChangeFV.lifetime.repairRounds
      totalRefutedFalsePositives := 0, totalNonBlockingObservations := 0, falsePositiveRuleTargets := [] }
  let maxTs :=
    (csRows.map (fun r => v1TimestampToMs r.updatedAt) ++
     changeRows.map (fun r => v1TimestampToMs r.updatedAt) ++
     defectRows.map (fun r => v1TimestampToMs r.updatedAt) ++
     standingRows.map (fun r => v1TimestampToMs r.updatedAt) ++
     escRows.map (fun r => v1TimestampToMs r.recordedAt)).foldl max 0
  let snap : Snapshot := takeSnapshot { ledger, seqNo := 0, lastTimestampMs := maxTs, branchRuns }
  let validSnap ← match validatePersistedSnapshot ownership snap with
    | .ok s => .ok s
    | .error err => .error s!"validatePersistedSnapshot rejected migrated repo '{repo.value}': {reprStr err}"
  let rollingFV : RollingFVMetricsView :=
    { lifetime := projectFVMetrics validSnap.state
      window7d := v1WindowToCoreWindow perChangeFV.window7d
      window30d := v1WindowToCoreWindow perChangeFV.window30d }
  let tableCounts : V1TableCounts :=
    { domainChangeSets := csRows.length, domainChanges := changeRows.length
      domainRunSweptChanges := sweptRows.length, domainChangeDefects := defectRows.length
      domainChangeDefectAttributions := attrRows.length, domainTwoPartClosures := tpcRows.length
      domainStandingClosures := standingRows.length, domainChurnWatermarks := wmRows.length
      domainGateEscapes := escRows.length, domainGateEscapeChanges := escChgRows.length }
  .ok
    { repo, rawRepoIds, ownership, snapshot := validSnap, rollingFV, perChangeFV, tableCounts
      changeSets := csRows, changes := changeRows, runSweptChanges := sweptRows
      changeDefects := defectRows, defectAttributions := attrRows, twoPartClosures := tpcRows
      standingClosures := standingRows, churnWatermarks := wmRows
      gateEscapes := escRows, gateEscapeChanges := escChgRows }

def collectGroupedV1RepoIds (dump : V1DatabaseDump) : Except String (List (RepoId × List String)) := do
  let defectRepoIds := dump.changeDefects.map (·.repoId)
  let defectIds := dump.changeDefects.map (·.id)
  for att in dump.defectAttributions do
    if !defectIds.contains att.defectId then
      return ← .error s!"orphan domain_change_defect_attributions row for unknown defect '{att.defectId}'"
  let escIds := dump.gateEscapes.map (·.id)
  for ec in dump.gateEscapeChanges do
    if !escIds.contains ec.escapeId then
      return ← .error s!"orphan domain_gate_escape_changes row for unknown escape '{ec.escapeId}'"
  let allRaw :=
    (dump.changeSets.map (·.repoId) ++
     dump.changes.map (·.repoId) ++
     dump.runSweptChanges.map (·.repoId) ++
     defectRepoIds ++
     dump.twoPartClosures.map (·.repoId) ++
     dump.standingClosures.map (·.repoId) ++
     dump.churnWatermarks.map (·.repoId) ++
     dump.gateEscapes.map (·.repoId)).eraseDups
  let mut groups : List (RepoId × List String) := []
  for rawRepo in allRaw do
    let canonical ← match resolveV1RepoIdViaRepos dump.repos rawRepo with
      | .error e => return ← .error s!"v1 decode error ({rawRepo}): {reprStr e}"
      | .ok r => .ok r
    if groups.any (fun p => p.1 == canonical) then
      groups := groups.map fun (cid, raws) =>
        if cid == canonical then (cid, (raws ++ [rawRepo]).eraseDups) else (cid, raws)
    else
      groups := groups ++ [(canonical, [rawRepo])]
  let sorted :=
    (groups.map fun (cid, raws) => (cid, raws.mergeSort (· <= ·))).mergeSort
      fun a b => a.1.value <= b.1.value
  .ok sorted

end VandVShell.Store.Codec
