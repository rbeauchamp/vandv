module

public import VandVShell.Driver.Types

open VandVCore

public section

namespace VandVShell.Driver

def formatIntentsBlock (intents : List (ChangeId × NonVacuousIntent)) : String :=
  String.intercalate "\n" (intents.map fun (cid, intent) => s!"- {cid.value}: {intent.text}")

def formatPathListBlock (paths : List String) : String :=
  if paths.isEmpty then "(none)"
  else String.intercalate "\n" (paths.map fun p => s!"- {p}")

def formatPathInstructionsBlock (rules : List PathInstructionRule) : String :=
  if rules.isEmpty then "(none)"
  else
    String.intercalate "\n" (rules.map fun r => s!"- [{r.glob}] {r.instructions}")

def formatDefectsBlock (defects : List ChangeDefect) : String :=
  let openDefs := defects.filter fun d => !d.isClosed
  if openDefs.isEmpty then "(none)"
  else
    String.intercalate "\n" (openDefs.map fun d =>
      s!"- defect_id={d.defectId.value} source={d.source.render} changes={d.attributedChanges.render}: {d.description}")

def formatCommandRecordsBlock (recs : List CommandExecRecord) : String :=
  if recs.isEmpty then "(no commands executed)"
  else
    String.intercalate "\n\n" (recs.map fun r =>
      s!"command: {r.command}\nexit_code: {r.exitCode}\ntimed_out: {r.timedOut}\nadmitted: {r.admitted}\nstdout:\n{r.stdoutSummary}\nstderr:\n{r.stderrSummary}")

def allDefectClasses : List DefectClass :=
  [ .overloadedBooleanState, .missingExhaustiveness, .vacuousAssertion,
    .unvalidatedBoundaryInput, .adhocMultipassScanner, .mirrorOracleTest,
    .missingWriteBoundaryClear, .uninhabitedFixture, .concurrencyRace,
    .proofHoleOrVacuousSpec, .unsafeOrTypeEscape, .shellOrCommandInjection,
    .unpinnedOrTrustBoundaryDrift ]

theorem allDefectClasses_complete (c : DefectClass) :
    allDefectClasses.contains c = true := by
  cases c <;> rfl

def allKnownRuleIds : List KnownRuleId :=
  [ .goVet, .staticcheck, .exhaustive, .leanNoSorry, .leanAuditPurity,
    .leanNoComments, .regulaStandardLogical, .shellcheck, .hygieneBoundary,
    .trustedConfigBoundary, .protectedPathBoundary, .neutralizationBoundary,
    .pushSafetyBoundary, .verifyClaimContract, .reviewCoverageContract,
    .docFactualAccuracy ]

theorem allKnownRuleIds_complete (r : KnownRuleId) :
    allKnownRuleIds.contains r = true := by
  cases r <;> rfl

def promptKnownRuleIds : List KnownRuleId :=
  allKnownRuleIds.filter fun r => !isCatchAllUnclassifiedRule r

theorem promptKnownRuleIds_excludes_catchAll (r : KnownRuleId)
    (h : isCatchAllUnclassifiedRule r = true) :
    promptKnownRuleIds.contains r = false := by
  cases r <;> simp [isCatchAllUnclassifiedRule, promptKnownRuleIds, allKnownRuleIds] at h ⊢

def allSDLCStages : List SDLCStage :=
  [ .intent, .spec, .design, .code, .check, .instruction ]

theorem allSDLCStages_complete (s : SDLCStage) :
    allSDLCStages.contains s = true := by
  cases s <;> rfl

def allEliminationForms : List EliminationForm :=
  [ .deletedSurface, .unrepresentableType, .intentSpecContract,
    .formalProof, .deterministicCheck, .ownedVersionedContract,
    .failClosedEdge ]

theorem allEliminationForms_complete (f : EliminationForm) :
    allEliminationForms.contains f = true := by
  cases f <;> rfl

inductive DeferralBoundKind where
  | guardBloat
  | externalRealityLimit
  | proportionality
  | pendingCrossRepoLanding
  deriving @[expose] Repr, @[expose] DecidableEq

namespace DeferralBoundKind

def wireName : DeferralBoundKind → String
  | .guardBloat => "guard-bloat"
  | .externalRealityLimit => "external-reality-limit"
  | .proportionality => "proportionality"
  | .pendingCrossRepoLanding => "pending-cross-repo-landing"

def parse (raw : String) : Except DecodeError DeferralBoundKind :=
  match asciiLower (trimStr raw) with
  | "guard-bloat" => .ok .guardBloat
  | "external-reality-limit" => .ok .externalRealityLimit
  | "proportionality" => .ok .proportionality
  | "pending-cross-repo-landing" => .ok .pendingCrossRepoLanding
  | other => .error (.schemaViolation "rca.bound.kind" s!"unknown deferral bound kind: {other}")

theorem parse_wireName (k : DeferralBoundKind) : parse k.wireName = .ok k := by
  cases k <;> rfl

end DeferralBoundKind

def deferralBoundKindOf : DeferralBound → DeferralBoundKind
  | .guardBloat => .guardBloat
  | .externalRealityLimit => .externalRealityLimit
  | .proportionality => .proportionality
  | .pendingCrossRepoLanding _ => .pendingCrossRepoLanding

def allDeferralBoundKinds : List DeferralBoundKind :=
  [ .guardBloat, .externalRealityLimit, .proportionality, .pendingCrossRepoLanding ]

theorem allDeferralBoundKinds_complete (b : DeferralBound) :
    allDeferralBoundKinds.contains (deferralBoundKindOf b) = true := by
  cases b <;> rfl

def allSM1StandingKinds : List SM1StandingKind :=
  [ .absent, .detected, .eliminated, .falsified,
    .activeDeferral, .expiredDeferral, .acceptedRisk, .reopenedRisk ]

theorem allSM1StandingKinds_complete (k : SM1StandingKind) :
    allSM1StandingKinds.contains k = true := by
  cases k <;> rfl

def renderDeferralBoundSummary : DeferralBound → String
  | .guardBloat => "guard-bloat"
  | .externalRealityLimit => "external-reality-limit"
  | .proportionality => "proportionality"
  | .pendingCrossRepoLanding tr => s!"pending-cross-repo-landing({tr.value})"

def renderExpiryTriggerSummary : DeferralExpiryTrigger → String
  | .recurrenceOnDistinctChange occ => s!"recurrence({occ.render})"
  | .repairIntroducedDefect occ => s!"repair-introduced({occ.render})"
  | .chronicChurnBreach n t => s!"chronic-churn({n}>={t})"

def formatSM1StandingLine (sm : SM1StandingView) : String :=
  let formsStr := String.intercalate ", " (sm.forms.map EliminationForm.wireName)
  let boundsStr := String.intercalate ", " (sm.bounds.map renderDeferralBoundSummary)
  let threshStr := match sm.churnThreshold with | some t => toString t | none => "none"
  let commitPart := match sm.landedCommit with | some sha => s!" landed_commit={sha.value}" | none => ""
  let trigPart := match sm.expiryTrigger with | some tr => s!" expiry_trigger={renderExpiryTriggerSummary tr}" | none => ""
  s!"  sm1_state={sm.kind.wireName} forms=[{formsStr}]{commitPart} bounds=[{boundsStr}]{trigPart} occurrences={sm.totalDistinctOccurrences} churn={sm.unacknowledgedChurn}/{threshStr} chronic_churn={sm.chronicChurnActive} requires_owner_resolution={sm.requiresOwnerResolution}"

def formatRcaDefectsBlock (sm1s : List SM1Record) (defects : List ChangeDefect) : String :=
  let openDefs := defects.filter fun d => !d.isClosed
  if openDefs.isEmpty then "(none)"
  else
    String.intercalate "\n" (openDefs.map fun d =>
      let sm := projectSM1Standing sm1s d.source
      s!"- defect_id={d.defectId.value} source={d.source.render} changes={d.attributedChanges.render} repair_introduced={d.repairIntroduced}: {d.description}\n" ++
      formatSM1StandingLine sm)

private def formatQuotedAlternatives (vals : List String) : String :=
  String.intercalate "|" (vals.map fun v => "\"" ++ v ++ "\"")

def readOnlyDocumentRulesSpec : String :=
  "Rules: This is a read-only check and does NOT edit repository files; always set \"auto_edit_kind\": null and \"modified_paths\": [] " ++
  "(never claim non-empty \"modified_paths\" or \"auto_edit_kind\": \"document-factual-defect\" in a read-only turn). " ++
  "Report ALL confirmed factual documentation defects found in this pass inside \"findings\" (0 if clean, or >= 1 \"confirmed-defect\" findings); emitting >= 1 \"confirmed-defect\" with \"auto_edit_kind\": null and \"modified_paths\": [] cleanly routes all defects to RCA and independent in-gate repair in one cycle.\n"

def docOrLintRulesSpec (editKind : String) : String :=
  "Rules: Report ALL confirmed defects found in this pass inside \"findings\" (>= 0 \"confirmed-defect\" findings when \"auto_edit_kind\" is null); " ++
  "\"modified_paths\" MUST be [] when \"auto_edit_kind\" is null; " ++
  "when \"auto_edit_kind\" is \"" ++ editKind ++ "\", \"modified_paths\" MUST be non-empty and \"findings\" MUST include >= 1 \"confirmed-defect\" finding.\n"

def rcaProposalSchemaSpec : String :=
  let formVals := formatQuotedAlternatives (allEliminationForms.map EliminationForm.wireName)
  let boundKindVals := formatQuotedAlternatives (allDeferralBoundKinds.map DeferralBoundKind.wireName)
  let standingVals := formatQuotedAlternatives (allSM1StandingKinds.map SM1StandingKind.wireName)
  "Element schema for each item in \"proposals\" (non-empty array, one proposal per open defect, no duplicate \"defect_id\", strict keys ONLY; NO extra keys such as \"churn_ack\"):\n" ++
  "{\"defect_id\": \"<open-defect-id>\", \"instance_action\": \"fixed-before-landing\"|\"scoped-shipped-exception\", \"instance_rationale\": null|\"<non-vacuous-rationale>\", \"systemic_action\": \"keep-standing\"|\"eliminated-upstream\"|\"deferred-within-bounds\"|\"owner-accepted-risk\", \"forms\": [...], \"landed_commit\": null|\"<sha40>\", \"bounds\": [...], \"systemic_rationale\": null|\"<non-vacuous-rationale>\", \"fixer_actor\": null|\"<configured-fixer-actor>\"}\n" ++
  "- \"instance_action\": use \"fixed-before-landing\" (\"instance_rationale\": null; \"fixer_actor\": null to use configured_fixer_actor, or exact configured_fixer_actor; any other actor string is rejected) to dispatch independent in-gate repair; \"scoped-shipped-exception\" requires non-vacuous \"instance_rationale\" and \"fixer_actor\": null (parks for explicit Owner approval).\n" ++
  "- \"eliminated-upstream\": requires non-empty \"forms\" array of strings from " ++ formVals ++ " (never prose reminders) and required 40-hex \"landed_commit\" SHA of the landed structural elimination commit (set \"bounds\": [], \"systemic_rationale\": null).\n" ++
  "- \"deferred-within-bounds\": requires non-empty \"bounds\" array of strict objects {\"kind\": " ++ boundKindVals ++ ", \"tracking_ref\": null|\"<non-empty-non-placeholder-token>\"} (NEVER bare strings; \"tracking_ref\" is REQUIRED and non-placeholder for \"pending-cross-repo-landing\", and null for all other kinds; set \"forms\": [], \"landed_commit\": null, \"systemic_rationale\": null).\n" ++
  "- \"owner-accepted-risk\": requires non-vacuous \"systemic_rationale\" (set \"forms\": [], \"landed_commit\": null, \"bounds\": []; parks for explicit Owner approval).\n" ++
  "- \"keep-standing\": set \"forms\": [], \"landed_commit\": null, \"bounds\": [], \"systemic_rationale\": null.\n" ++
  "- SM1 legality rules (standing states: " ++ standingVals ++ "):\n" ++
  "  - \"keep-standing\" is valid ONLY when the defect source already has an active, non-reserved standing closure (\"eliminated-upstream\", \"deferred-active\" covering this occurrence without recurrence/churn, or \"owner-accepted-risk\") with chronic_churn=false and requires_owner_resolution=false. MUST NEVER emit \"keep-standing\" when sm1_state is \"none\" or \"defect-detected\" (core rejects it fail-closed as missing-two-part-closure and parks the run at repair_rounds 0 instead of running repair).\n" ++
  "  - For first-time non-reserved defects (sm1_state \"none\" or \"defect-detected\", requires_owner_resolution=false, chronic_churn=false): use \"instance_action\": \"fixed-before-landing\", \"fixer_actor\": null, and either \"eliminated-upstream\" (only if the structural fix commit is already landed) or \"deferred-within-bounds\" (with valid \"bounds\" objects) so the gate dispatches independent repair.\n" ++
  "  - Reserved Owner states (\"deferred-expired\", \"elimination-falsified\", \"reopened-by-owner\") and sources with requires_owner_resolution=true or chronic_churn=true cannot be deferred or satisfied by \"keep-standing\" and ALWAYS park fail-closed for explicit Owner intervention.\n"

def verifyClaimSchemaSpec : String :=
  "Element schema for each item in \"claims\" (strict keys ONLY; NO extra keys such as \"id\"):\n" ++
  "{\"status\": \"pass\"|\"fail\"|\"machine-checked\"|\"argued\"|\"assumed\"|\"open\", \"live\": true|false, \"evidence_or_reason\": \"<non-empty>\", \"tracked_by\": null|\"<repo-relative-blob-path>\"}\n" ++
  "- \"pass\" and \"fail\" require \"live\": true and \"tracked_by\": null.\n" ++
  "- \"machine-checked\", \"argued\", and \"assumed\" require \"live\": false and \"tracked_by\": null.\n" ++
  "- \"open\" requires \"live\": false and optional \"tracked_by\" regular blob path existing at head_sha (or null).\n" ++
  "- Never use \"untested\" as a claim status.\n" ++
  "- \"verdict\": \"go\" requires a non-empty \"claims\" array containing at least 1 primary-evidence claim (\"pass\", \"machine-checked\", or \"argued\"), zero \"fail\" claims, and zero \"confirmed-defect\" findings; \"verdict\": \"no-go\" requires at least 1 \"confirmed-defect\" finding; \"verdict\": \"inconclusive\" requires zero \"fail\" claims and \"inconclusive_reason\" to be null or non-empty; \"verdict\": \"no-surface\" cannot contain live \"pass\"/\"fail\" claims or \"confirmed-defect\" findings; both \"go\" and \"no-surface\" are refused when tests_as_evidence is \"forbid\" and unexpected_tests_detected is true.\n"

def gateFindingSchemaSpec : String :=
  let defectClassVals := formatQuotedAlternatives (allDefectClasses.map DefectClass.wireName)
  let knownRuleVals := formatQuotedAlternatives (promptKnownRuleIds.map KnownRuleId.wireName)
  let stageVals := formatQuotedAlternatives (allSDLCStages.map SDLCStage.wireName)
  "Element schema for each item in \"findings\" (strict keys ONLY; never set \"carries_risk_accept\": true or \"carries_closure\": true):\n" ++
  "- Common required keys: \"finding_id\" (strict non-empty token), \"run_id\" (exact run_id), \"category\" (\"confirmed-defect\"|\"refuted-false-positive\"|\"non-blocking-observation\"|\"infrastructure-flake\"), \"description\" (non-empty).\n" ++
  "- \"confirmed-defect\": also include \"defect_class\" (null or one of " ++ defectClassVals ++ "), " ++
  "\"scope\" (null or strict {\"kind\": \"repo-file\"|\"package-dir\"|\"known-rule\", \"value\": \"<non-empty>\"}, where \"repo-file\"/\"package-dir\" \"value\" MUST be a canonical repo-relative path existing in the repo tree at head_sha and never a synthetic scope, and \"known-rule\" \"value\" MUST be one of " ++ knownRuleVals ++ "; at least one of \"defect_class\" or \"scope\" MUST be non-null; scope file-specific documentation findings with {\"kind\": \"repo-file\", \"value\": \"<canonical-path>\"} or {\"kind\": \"package-dir\", \"value\": \"<canonical-dir>\"} when spanning one doc directory, never pairing \"defect_class\": null with catch-all rule:doc-factual-accuracy), " ++
  "\"attributed_changes\" (non-empty array of change IDs from Owner intents), \"root_causes\" (non-empty array of strict {\"stage\": " ++ stageVals ++ ", \"summary\": \"<non-empty>\"}), \"content_key\" (non-empty), and \"repair_introduced\" (true|false); omit \"rule_fix_target_repo\" and \"flake_source\".\n" ++
  "- \"non-blocking-observation\": include ONLY \"finding_id\", \"run_id\", \"category\", and \"description\".\n" ++
  "- \"refuted-false-positive\": include ONLY \"finding_id\", \"run_id\", \"category\", \"description\", and optional \"rule_fix_target_repo\" (null|\"<repo-id>\").\n" ++
  "- \"infrastructure-flake\": include ONLY \"finding_id\", \"run_id\", \"category\", \"description\", and required \"flake_source\" (\"<non-empty>\").\n"

def buildReviewPrompt
    (policy : TrustedPolicySnapshot)
    (spec : AgentInvocationSpec)
    (allChangedPaths : List String) : String :=
  let reviewable := computeTrustedReviewablePaths policy allChangedPaths
  let matchedRules := matchPathInstructions policy allChangedPaths
  "Perform an independent read-only Verification and Validation review.\n" ++
  s!"head_sha: {spec.headSha.value}\n" ++
  s!"run_id: {spec.runId.value}\n" ++
  "Owner intents:\n" ++ formatIntentsBlock spec.changeIntents ++ "\n" ++
  "All changed paths (unfiltered):\n" ++ formatPathListBlock allChangedPaths ++ "\n" ++
  "Required reviewable paths (must all appear in reviewed_paths):\n" ++ formatPathListBlock reviewable ++ "\n" ++
  "Matched path instructions:\n" ++ formatPathInstructionsBlock matchedRules ++ "\n" ++
  "Scope file-specific documentation findings with {\"kind\": \"repo-file\", \"value\": \"<canonical-path>\"} (or {\"kind\": \"package-dir\", \"value\": \"<canonical-dir>\"} when spanning one doc directory); never emit an unclassified finding with catch-all rule:doc-factual-accuracy.\n" ++
  "Respond with ONLY a strict JSON object: {\"head_sha\": \"<sha40>\", \"reviewed_paths\": [...], \"findings\": [...]}.\n" ++
  gateFindingSchemaSpec

def buildDocumentPrompt
    (spec : AgentInvocationSpec)
    (allChangedPaths : List String)
    (docInstructions : Option String) : String :=
  let instr := docInstructions.getD "(none)"
  "Perform an independent read-only factual documentation check.\n" ++
  s!"head_sha: {spec.headSha.value}\n" ++
  s!"run_id: {spec.runId.value}\n" ++
  "Owner intents:\n" ++ formatIntentsBlock spec.changeIntents ++ "\n" ++
  "Changed paths:\n" ++ formatPathListBlock allChangedPaths ++ "\n" ++
  "Document instructions:\n" ++ instr ++ "\n" ++
  "Scope every file-specific documentation finding with {\"kind\": \"repo-file\", \"value\": \"<canonical-path>\"} (or {\"kind\": \"package-dir\", \"value\": \"<canonical-dir>\"} when spanning one doc directory); never emit an unclassified finding with catch-all rule:doc-factual-accuracy.\n" ++
  "Respond with ONLY a strict JSON object: {\"head_sha\": \"<sha40>\", \"findings\": [...], \"auto_edit_kind\": null, \"modified_paths\": []}.\n" ++
  readOnlyDocumentRulesSpec ++
  gateFindingSchemaSpec

def buildVerifyPrompt
    (policy : TrustedPolicySnapshot)
    (spec : AgentInvocationSpec)
    (allChangedPaths : List String)
    (verifyInstructions : Option String)
    (cmdRecords : List CommandExecRecord)
    (unexpectedTestsDetected : Bool) : String :=
  let instr := verifyInstructions.getD "(none)"
  let taeLabel := match policy.testsAsEvidence with | .allow => "allow" | .forbid _ _ => "forbid"
  let noSurfLabel := match policy.noSurface with | .park => "park" | .proceed => "proceed"
  let openLabel := match policy.openClaims with | .allow => "allow" | .park => "park"
  "Perform an independent read-only verification judgment resting on primary evidence.\n" ++
  s!"head_sha: {spec.headSha.value}\n" ++
  s!"run_id: {spec.runId.value}\n" ++
  s!"tests_as_evidence: {taeLabel}\n" ++
  s!"unexpected_tests_detected: {unexpectedTestsDetected}\n" ++
  s!"no_surface_policy: {noSurfLabel}\n" ++
  s!"no_surface_fast_path_allowed: {spec.fastPathAllowed}\n" ++
  s!"open_claims_policy: {openLabel}\n" ++
  "Owner intents:\n" ++ formatIntentsBlock spec.changeIntents ++ "\n" ++
  "Changed paths:\n" ++ formatPathListBlock allChangedPaths ++ "\n" ++
  "Verify instructions:\n" ++ instr ++ "\n" ++
  "Primary command outputs:\n" ++ formatCommandRecordsBlock cmdRecords ++ "\n" ++
  "Never emit synthetic verdict scopes (verify/test-verdict, verify/test-command, verify/general).\n" ++
  "Respond with ONLY a strict JSON object: {\"head_sha\": \"<sha40>\", \"verdict\": \"go\"|\"no-go\"|\"inconclusive\"|\"no-surface\", \"inconclusive_reason\": null|\"...\", \"claims\": [...], \"findings\": [...]}.\n" ++
  verifyClaimSchemaSpec ++
  gateFindingSchemaSpec

def buildLintPrompt
    (spec : AgentInvocationSpec)
    (allChangedPaths : List String)
    (lintCmdRecords : List CommandExecRecord)
    (modifiedPaths : List String := []) : String :=
  "Perform an independent read-only lint classification.\n" ++
  s!"head_sha: {spec.headSha.value}\n" ++
  s!"run_id: {spec.runId.value}\n" ++
  "Owner intents:\n" ++ formatIntentsBlock spec.changeIntents ++ "\n" ++
  "Changed paths:\n" ++ formatPathListBlock allChangedPaths ++ "\n" ++
  "Auto-modified paths:\n" ++ formatPathListBlock modifiedPaths ++ "\n" ++
  "Lint command outputs:\n" ++ formatCommandRecordsBlock lintCmdRecords ++ "\n" ++
  "Respond with ONLY a strict JSON object: {\"head_sha\": \"<sha40>\", \"findings\": [...], \"auto_edit_kind\": null|\"lint-factual-defect\", \"modified_paths\": [...]}.\n" ++
  docOrLintRulesSpec "lint-factual-defect" ++
  gateFindingSchemaSpec

def buildRcaPrompt
    (spec : AgentInvocationSpec)
    (defects : List ChangeDefect)
    (sm1s : List SM1Record := [])
    (defaultFixer? : Option ActorId := none) : String :=
  let fixerLine :=
    match defaultFixer? with
    | some fx => s!"configured_fixer_actor: {fx.value}\n"
    | none => ""
  "Perform first-principles root-cause analysis and propose Two-Part Closure for every open defect.\n" ++
  s!"head_sha: {spec.headSha.value}\n" ++
  s!"run_id: {spec.runId.value}\n" ++
  fixerLine ++
  "Owner intents:\n" ++ formatIntentsBlock spec.changeIntents ++ "\n" ++
  "Open confirmed defects:\n" ++ formatRcaDefectsBlock sm1s defects ++ "\n" ++
  "Respond with ONLY a strict JSON object: {\"proposals\": [{\"defect_id\": \"...\", \"instance_action\": \"fixed-before-landing\"|\"scoped-shipped-exception\", \"instance_rationale\": null|\"...\", \"systemic_action\": \"keep-standing\"|\"eliminated-upstream\"|\"deferred-within-bounds\"|\"owner-accepted-risk\", \"forms\": [...], \"landed_commit\": null|\"<sha40>\", \"bounds\": [...], \"systemic_rationale\": null|\"...\", \"fixer_actor\": null|\"...\"}]}.\n" ++
  rcaProposalSchemaSpec

def buildFixerPrompt
    (step : CheckStep)
    (fixerActor : ActorId)
    (headSha : CommitSha)
    (defects : List ChangeDefect)
    (intents : List (ChangeId × NonVacuousIntent)) : String :=
  "Apply an independent repair commit to resolve the confirmed defects.\n" ++
  s!"step: {checkStepWireName step}\n" ++
  s!"fixer_actor: {fixerActor.value}\n" ++
  s!"head_sha: {headSha.value}\n" ++
  "Owner intents:\n" ++ formatIntentsBlock intents ++ "\n" ++
  "Confirmed defects to fix:\n" ++ formatDefectsBlock defects ++ "\n"

private def decodeDeferralBoundJson (v : JsonValue) : Except DecodeError DeferralBound := do
  let es ← jsonObjectStrict "rca.bound" v ["kind", "tracking_ref"]
  let kind ← DeferralBoundKind.parse (← jsonReqString es "kind" "rca.bound.kind")
  let trOpt ← jsonOptString es "tracking_ref" "rca.bound.tracking_ref"
  match kind with
  | .guardBloat =>
    if trOpt.isSome then .error (.schemaViolation "rca.bound.tracking_ref" "guard-bloat does not accept tracking_ref")
    else .ok .guardBloat
  | .externalRealityLimit =>
    if trOpt.isSome then .error (.schemaViolation "rca.bound.tracking_ref" "external-reality-limit does not accept tracking_ref")
    else .ok .externalRealityLimit
  | .proportionality =>
    if trOpt.isSome then .error (.schemaViolation "rca.bound.tracking_ref" "proportionality does not accept tracking_ref")
    else .ok .proportionality
  | .pendingCrossRepoLanding =>
    match trOpt with
    | some rawRef => .ok (.pendingCrossRepoLanding (← TrackingRef.parse rawRef))
    | none => .error (.emptyValue "rca.bound.tracking_ref")

private def decodeRcaSingleProposal
    (state : KernelState)
    (br : BranchRunState)
    (checkerActor : ActorId)
    (defaultFixer : ActorId)
    (v : JsonValue) : Except DecodeError ClosureProposal := do
  let es ← jsonObjectStrict "rca.proposal" v
    [ "defect_id", "instance_action", "instance_rationale", "systemic_action",
      "forms", "landed_commit", "bounds", "systemic_rationale", "fixer_actor" ]
  let defectId ← DefectId.parse (← jsonReqString es "defect_id" "rca.proposal.defect_id")
  let instRaw ← jsonReqString es "instance_action" "rca.proposal.instance_action"
  let instRat? ← jsonOptString es "instance_rationale" "rca.proposal.instance_rationale"
  let instanceAction : InstanceProposal ←
    match asciiLower (trimStr instRaw) with
    | "fixed-before-landing" => .ok .fixedBeforeLanding
    | "scoped-shipped-exception" =>
      match instRat? with
      | some r => .ok (.requestScopedShippedException (← NonVacuousRationale.parse r))
      | none => .error (.emptyValue "rca.proposal.instance_rationale")
    | other => .error (.schemaViolation "rca.proposal.instance_action" s!"unknown instance_action: {other}")
  let sysRaw ← jsonReqString es "systemic_action" "rca.proposal.systemic_action"
  let sysRat? ← jsonOptString es "systemic_rationale" "rca.proposal.systemic_rationale"
  let systemicAction : SystemicProposal ←
    match asciiLower (trimStr sysRaw) with
    | "keep-standing" => .ok .keepStanding
    | "eliminated-upstream" =>
      let formStrs ← jsonOptStringArray es "forms" "rca.proposal.forms"
      let parsedForms ← mapExcept EliminationForm.parse formStrs
      let formsNel ← match NonEmptyList.ofList? parsedForms with
        | some nel => .ok nel
        | none => .error (.emptyCollection "rca.proposal.forms")
      match ← jsonOptString es "landed_commit" "rca.proposal.landed_commit" with
      | some rawSha => .ok (.proposeEliminatedUpstream formsNel (← CommitSha.parse rawSha))
      | none => .error (.emptyValue "rca.proposal.landed_commit")
    | "deferred-within-bounds" =>
      match jsonFindEntry es "bounds" with
      | some (.arr boundVals) =>
        let parsedBounds ← mapExcept decodeDeferralBoundJson boundVals
        match NonEmptyList.ofList? parsedBounds with
        | some nel => .ok (.proposeDeferredWithinBounds nel)
        | none => .error (.emptyCollection "rca.proposal.bounds")
      | _ => .error (.schemaViolation "rca.proposal.bounds" "expected JSON array for 'bounds'")
    | "owner-accepted-risk" =>
      match sysRat? with
      | some r => .ok (.requestOwnerAcceptedRisk (← NonVacuousRationale.parse r))
      | none => .error (.emptyValue "rca.proposal.systemic_rationale")
    | other => .error (.schemaViolation "rca.proposal.systemic_action" s!"unknown systemic_action: {other}")
  let rawFixer? ← jsonOptString es "fixer_actor" "rca.proposal.fixer_actor"
  let fixerActor? : Option ActorId ←
    match instanceAction with
    | .fixedBeforeLanding =>
      match rawFixer? with
      | none => .ok (some defaultFixer)
      | some rawFx =>
        let parsedFx ← ActorId.parse rawFx
        if parsedFx != defaultFixer then
          .error (.schemaViolation "rca.proposal.fixer_actor"
            s!"untrusted fixer_actor '{parsedFx.value}' does not match configured fixer '{defaultFixer.value}'")
        else
          .ok (some defaultFixer)
    | .requestScopedShippedException _ =>
      match rawFixer? with
      | none => .ok none
      | some rawFx =>
        .error (.schemaViolation "rca.proposal.fixer_actor"
          s!"unexpected fixer_actor '{rawFx}' for scoped-shipped-exception")
  let sourceWide : Bool :=
    match systemicAction with
    | .keepStanding => false
    | _ => true
  let baseAuthors :=
    match br.defects.find? (fun d => d.defectId == defectId) with
    | some d =>
      let occAuthors := activeAuthorsForOccurrence state.ledger br d.attributedChanges
      if sourceWide then
        (activeAuthorsForSourceAcrossRuns state.branchRuns state.ledger br br.defects d.source ++ occAuthors).eraseDups
      else
        occAuthors
    | none => allActiveAuthorsForRun state.ledger br
  let certAuthors :=
    match fixerActor? with
    | some fx => (fx :: baseAuthors).eraseDups
    | none => baseAuthors
  let checkerProof ← AuthorityProof.mintIndependentChecker
    state.ledger.repo checkerActor .independentChecker .unattendedAutomation certAuthors
  .ok
    { defectId := defectId
      instanceAction := instanceAction
      systemicAction := systemicAction
      certifier := .independentChecker checkerProof
      fixerActor := fixerActor?
      churnAck := none }

def decodeRcaProposalsJson
    (state : KernelState)
    (br : BranchRunState)
    (checkerActor : ActorId)
    (defaultFixer : ActorId)
    (payload : BoundaryPayload) : Except DecodeError (NonEmptyList ClosureProposal) := do
  let val ← parseBoundaryJson "rca_output" payload
  let es ← jsonObjectStrict "rca_output" val ["proposals"]
  match jsonFindEntry es "proposals" with
  | some (.arr items) =>
    let decoded ← mapExcept (decodeRcaSingleProposal state br checkerActor defaultFixer) items
    match NonEmptyList.ofList? decoded with
    | some nel => .ok nel
    | none => .error (.emptyCollection "rca_output.proposals")
  | _ => .error (.schemaViolation "rca_output.proposals" "expected JSON array for 'proposals'")

structure PRNarrativeDraft where
  headSha : CommitSha
  title : Option String := none
  summary : String
  authorNarrative : String
  verificationSummary : String
  riskSummary : String
  deriving DecidableEq

def formatVerifyClaimLine : VerifyClaimStatus → String
  | .pass ev => s!"- [pass, live=true] {ev}"
  | .fail ev => s!"- [fail, live=true] {ev}"
  | .machineChecked ev => s!"- [machine-checked, live=false] {ev}"
  | .argued ev => s!"- [argued, live=false] {ev}"
  | .assumed r => s!"- [assumed, live=false] {r}"
  | .openClaim r none => s!"- [open, live=false] {r}"
  | .openClaim r (some path) => s!"- [open, live=false, tracked_by={path.value}] {r}"

def formatVerifyVerdictLabel : VerifyVerdict → String
  | .go _ _ => "go"
  | .noGo _ => "no-go"
  | .inconclusive r => s!"inconclusive ({r})"
  | .noSurface _ => "no-surface"

def formatVerifyEvidenceBlock (verEv? : Option VerifyEvidenceSnapshot) : String :=
  match verEv? with
  | none => "(no verify step claims recorded for this head)"
  | some ev =>
    let verdictLine := s!"verdict: {formatVerifyVerdictLabel ev.report.verdict}"
    let claims := ev.report.verdict.claims
    let claimsLines :=
      if claims.isEmpty then "(none)"
      else String.intercalate "\n" (claims.map formatVerifyClaimLine)
    let cmdLines :=
      if ev.cmdRecords.isEmpty then "(no commands recorded in memory)"
      else
        String.intercalate "\n" (ev.cmdRecords.map fun r =>
          s!"- command=`{r.command}` exit_code={r.exitCode} timed_out={r.timedOut} admitted={r.admitted}")
    verdictLine ++ "\nRecorded claims:\n" ++ claimsLines ++ "\nRecorded verify commands:\n" ++ cmdLines

def formatSettledDefectsBlock (defects : List ChangeDefect) : String :=
  if defects.isEmpty then
    "(none; pass-1 clean)"
  else
    String.intercalate "\n" (defects.map fun d =>
      let inst := (d.instanceClosure.map Store.Codec.formatInstanceClosureSummary).getD "open"
      let sys := (d.systemicClosure.map Store.Codec.formatSystemicClosureSummary).getD "open"
      let causes := String.intercalate "; " (d.rootCauses.toList.map fun rc =>
        s!"{rc.stage.wireName}: {rc.summary}")
      s!"- source={d.source.render} description={d.description} | root_causes=[{causes}] | instance={inst} | systemic={sys}")

def buildPRNarrativePrompt
    (headSha : CommitSha)
    (baseSha : CommitSha)
    (branchName : String)
    (baseBranchName : String)
    (changedPaths : List String)
    (diffStat : String)
    (changeIntents : List (ChangeId × NonVacuousIntent))
    (verifyEvidence? : Option VerifyEvidenceSnapshot)
    (settledDefects : List ChangeDefect)
    (closingRefs : List String)
    (trustedTemplate? : Option String)
    (requiredHeadings : List String)
    (headCommitSubject? : Option String := none)
    (titleOverride? : Option String := none) : String :=
  let closingBlock :=
    if closingRefs.isEmpty then "(none)"
    else String.intercalate ", " closingRefs
  let headingsBlock :=
    if requiredHeadings.isEmpty then "(none)"
    else String.intercalate "\n" (requiredHeadings.map fun h => s!"- {h}")
  let templateBlock :=
    match trustedTemplate? with
    | some tpl => tpl
    | none => "(none; write a concise, grounded single-line GFM PR narrative without fabricating template sections)"
  let headSubjectLine :=
    s!"head_commit_subject: {headCommitSubject?.getD "(none)"}\n"
  let overrideLine :=
    match titleOverride? with
    | some ov => s!"explicit_title_override: {ov}\n"
    | none => ""
  "Draft a read-only pull request narrative strictly grounded in validated gate artifacts.\n" ++
  s!"head_sha: {headSha.value}\n" ++
  s!"base_sha: {baseSha.value}\n" ++
  s!"branch: {branchName}\n" ++
  s!"base_branch: {baseBranchName}\n" ++
  headSubjectLine ++
  overrideLine ++
  "Owner intents:\n" ++ formatIntentsBlock changeIntents ++ "\n" ++
  "Changed paths:\n" ++ formatPathListBlock changedPaths ++ "\n" ++
  "Diff stat:\n" ++ diffStat ++ "\n" ++
  "Recorded verification evidence:\n" ++ formatVerifyEvidenceBlock verifyEvidence? ++ "\n" ++
  "Settled Two-Part Closures for this run:\n" ++ formatSettledDefectsBlock settledDefects ++ "\n" ++
  "Required closing references: " ++ closingBlock ++ "\n" ++
  "Required template H1 headings (exact text and order):\n" ++ headingsBlock ++ "\n" ++
  "Trusted PR template:\n" ++ templateBlock ++ "\n" ++
  "Strict grounding and public-hygiene rules:\n" ++
  "- Ground every claim strictly in the validated head_sha diff, Owner intents, recorded verification claims/commands, and settled closures above.\n" ++
  "- NEVER fabricate checks, test runs, proofs, benchmarks, or file paths.\n" ++
  "- NEVER include manual sign-off claims or checked self-review boxes (such as '- [x]' or '* [x]').\n" ++
  "- Write pure GitHub Flavored Markdown with every paragraph and every list item on a single line (no hard-wrapped prose lines, no raw HTML tags, and no HTML comments outside fenced code blocks).\n" ++
  "- Include a brief, factual AI-assistance disclosure noting the scope of AI assistance and the primary verification performed, with ZERO AI co-author trailers.\n" ++
  "- NEVER include machine-local home paths, ULIDs, internal run IDs, local custody ledger terms, credentials, or reserved vandv-appendix/vandv-attestation markers.\n" ++
  "- Synthesize a concise single-line \"title\" (<= 72 characters, never starting with a Markdown '#' heading marker or ending in an unclosed delimiter/clause); when head_commit_subject, intents, or the repository use Conventional Commits (type(scope): summary or type: summary), emit a valid Conventional Commit PR title.\n" ++
  "- When required template H1 headings are listed above, include every heading verbatim in exact order, populate substantive sections from the primary evidence (never leave all sections as blank 'None.' stubs), and for genuinely inapplicable sections write one factual line stating so and why.\n" ++
  "Respond with ONLY a strict JSON object: {\"head_sha\": \"<sha40>\", \"title\": \"<non-empty single-line PR title <= 72 chars>\", \"summary\": \"<non-empty single-line summary>\", \"author_narrative\": \"<non-empty GFM markdown>\", \"verification_summary\": \"<non-empty grounded verification summary>\", \"risk_summary\": \"<non-empty grounded risk summary>\"}.\n"

private def requireNonEmptyNarrativeField
    (entries : List (String × JsonValue))
    (key field : String)
    (allowNewlines : Bool) : Except DecodeError String := do
  let raw ← jsonReqString entries key field
  let trimmed := trimStr raw
  if trimmed.isEmpty then
    throw (.emptyValue field)
  if hasForbiddenControl trimmed allowNewlines then
    throw (.controlCharacters field)
  if !allowNewlines && (trimmed.toList.contains '\n' || trimmed.toList.contains '\r') then
    throw (.schemaViolation field s!"'{field}' must be single-line")
  .ok trimmed

def decodePRNarrativeDraftJson
    (expectedHead : CommitSha)
    (payload : BoundaryPayload) : Except DecodeError PRNarrativeDraft := do
  let val ← parseBoundaryJson "pr_narrative_output" payload
  let es ← jsonObjectStrict "pr_narrative_output" val
    ["head_sha", "title", "summary", "author_narrative", "verification_summary", "risk_summary"]
  let sha ← CommitSha.parse (← jsonReqString es "head_sha" "pr_narrative_output.head_sha")
  if sha != expectedHead then
    throw (.schemaViolation "pr_narrative_output.head_sha"
      s!"head_sha mismatch: expected {expectedHead.value}, got {sha.value}")
  let rawTitle? ← jsonOptString es "title" "pr_narrative_output.title"
  let title? ←
    match rawTitle? with
    | none => .ok none
    | some rawTitle =>
      let validated ← decodePRNarrativeDraftTitle "pr_narrative_output.title" rawTitle
      .ok (some validated)
  let summary ← requireNonEmptyNarrativeField es "summary" "pr_narrative_output.summary" false
  let authorNarrative ← requireNonEmptyNarrativeField es "author_narrative" "pr_narrative_output.author_narrative" true
  let verificationSummary ← requireNonEmptyNarrativeField es "verification_summary" "pr_narrative_output.verification_summary" true
  let riskSummary ← requireNonEmptyNarrativeField es "risk_summary" "pr_narrative_output.risk_summary" true
  .ok
    { headSha := sha
      title := title?
      summary := summary
      authorNarrative := authorNarrative
      verificationSummary := verificationSummary
      riskSummary := riskSummary }

end VandVShell.Driver
