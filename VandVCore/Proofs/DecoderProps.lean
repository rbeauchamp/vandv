module

public import VandVCore.Decoders
import VandVCore.Proofs.CodecProps

namespace VandVCore

public section

theorem occurrenceKey_always_nodup (k : OccurrenceKey) : k.toList.Nodup :=
  OccurrenceKey.nodup k

theorem occurrenceKey_idempotent (k : OccurrenceKey) :
    OccurrenceKey.normalize k.changes = k :=
  OccurrenceKey.normalize_idempotent k

theorem occurrenceKey_order_and_dup_invariant (a b : ChangeId) :
    OccurrenceKey.normalize ⟨b, [a, b]⟩ = OccurrenceKey.normalize ⟨a, [b]⟩ := by
  apply OccurrenceKey.normalize_eq_of_mem_iff
  intro c
  simp only [NonEmptyList.toList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

theorem neutralization_fails_closed_on_unsafe_probes
    (probe : RawAgentNeutralizationProbe)
    (hDis : probe.disableProjectSettings = true)
    (hUnsafe :
      (∃ st fx, probe.turnKind = .fixerRepair st fx) ∨
      probe.isResumedSession = true ∨
      probe.usesCheckoutOverlay = true ∨
      probe.hasIsolatedEmptyCwd = false ∨
      probe.cwdInsideTargetRepo = true ∨
      probe.ancestorHasWorkspaceMarker = true ∨
      probe.detectedAncestorMarkers ≠ [] ∨
      probe.hasNonAllowlistedFlag = true ∨
      (trimStr probe.targetWorktreeRel).isEmpty = true) :
    ∃ err, decideAgentNeutralization probe = .error err :=
  decideAgentNeutralization_disable_rejects_unsafe probe hDis hUnsafe

theorem neutralization_rejects_every_forbidden_workspace_marker
    (raw : RawNeutralizationEnvProbe) (marker : String)
    (hDis : raw.disableProjectSettings = true)
    (hMarker : marker ∈ forbiddenWorkspaceMarkers)
    (hPresent : marker ∈ raw.ancestorEntries) :
    ∃ err, decodeAgentNeutralizationProbe raw = .error err := by
  unfold decodeAgentNeutralizationProbe
  apply decideAgentNeutralization_disable_rejects_unsafe
  · exact hDis
  · have hTrimMarker : trimStr marker = marker := by
      simp only [forbiddenWorkspaceMarkers, List.mem_cons, List.not_mem_nil, or_false] at hMarker
      rcases hMarker with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hInFiltered :
        marker ∈ (raw.ancestorEntries.map trimStr).filter (fun e => forbiddenWorkspaceMarkers.contains e) := by
      rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [List.mem_map]
        exact ⟨marker, hPresent, hTrimMarker⟩
      · exact List.contains_iff_mem.mpr hMarker
    have hNotNil :
        detectForbiddenWorkspaceMarkers raw.ancestorEntries ≠ [] := by
      intro hNil
      unfold detectForbiddenWorkspaceMarkers at hNil
      have hSub := List.mem_eraseDups.mpr hInFiltered
      rw [hNil] at hSub
      cases hSub
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hNotNil))))))

theorem neutralization_positive_isolated_readOnly
    (raw : RawNeutralizationEnvProbe)
    (hDis : raw.disableProjectSettings = true)
    (hReadOnly : ∀ st fx, raw.turnKind ≠ .fixerRepair st fx)
    (hIso : raw.hasIsolatedEmptyCwd = true)
    (hOut : raw.cwdInsideTargetRepo = false)
    (hNoEntries : raw.ancestorEntries = [])
    (hNoOv : raw.usesCheckoutOverlay = false)
    (hNoRes : raw.isResumedSession = false)
    (hNoFlag : raw.hasNonAllowlistedFlag = false)
    (hRelNe : (trimStr raw.targetWorktreeRel).isEmpty = false)
    (hRelCtrl : hasForbiddenControl (trimStr raw.targetWorktreeRel) false = false) :
    ∃ dec, decodeAgentNeutralizationProbe raw = .ok dec ∧
      dec.kind = .isolatedEmptyTempCwd (trimStr raw.targetWorktreeRel) raw.allowlistedFlags := by
  unfold decodeAgentNeutralizationProbe
  have hDet : detectForbiddenWorkspaceMarkers raw.ancestorEntries = [] := by
    simp [hNoEntries, detectForbiddenWorkspaceMarkers]
  rw [hDet]
  exact decideAgentNeutralization_isolated_ok
    { disableProjectSettings := raw.disableProjectSettings
      turnKind := raw.turnKind
      hasIsolatedEmptyCwd := raw.hasIsolatedEmptyCwd
      cwdInsideTargetRepo := raw.cwdInsideTargetRepo
      ancestorHasWorkspaceMarker := false
      detectedAncestorMarkers := []
      usesCheckoutOverlay := raw.usesCheckoutOverlay
      isResumedSession := raw.isResumedSession
      hasNonAllowlistedFlag := raw.hasNonAllowlistedFlag
      targetWorktreeRel := raw.targetWorktreeRel
      allowlistedFlags := raw.allowlistedFlags }
    hDis hReadOnly hNoRes hNoOv hIso hOut rfl rfl hNoFlag hRelNe hRelCtrl

theorem reviewStepReport_always_covers_trusted_reviewable (r : ReviewStepReport) :
    r.trustedReviewablePaths.all (fun p => r.reviewedPaths.contains p) = true :=
  r.coverageComplete

theorem reviewStepReport_rejects_empty_changed_paths
    (policy : TrustedPolicySnapshot) (headSha : CommitSha)
    (reviewedPaths : List String) (findings : List GateFinding) :
    ReviewStepReport.construct policy headSha reviewedPaths ["", "   "] findings =
      .error (.emptyCollection "review.all_changed_paths") :=
  ReviewStepReport.construct_rejects_empty_changed policy headSha reviewedPaths ["", "   "] findings (by decide)

theorem all_boundary_decoders_reject_unreadable
    (ctx : RepoConfigTrustContext)
    (policy : TrustedPolicySnapshot)
    (branch : BranchRef)
    (allChangedPaths : List String)
    (pathExists trackedExists : String → Bool)
    (detail : String) :
    decodeRepoConfigYaml ctx (.unreadable detail) = .error (.unreadablePayload "repo_config" detail) ∧
    decodeGlobalConfigYaml (.unreadable detail) = .error (.unreadablePayload "global_config" detail) ∧
    decodeForgePRListJson branch (.unreadable detail) = .error (.unreadablePayload "forge_pr_list" detail) ∧
    decodeForgeCIStatusJson policy (.unreadable detail) = .error (.unreadablePayload "forge_ci_status" detail) ∧
    decodeReviewOutputJson policy allChangedPaths pathExists (.unreadable detail) =
      .error (.unreadablePayload "review_output" detail) ∧
    decodeDocumentOutputJson policy pathExists (.unreadable detail) =
      .error (.unreadablePayload "document_output" detail) ∧
    decodeVerifyOutputJson policy false pathExists trackedExists (.unreadable detail) =
      .error (.unreadablePayload "verify_output" detail) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem gitCleanliness_unreadable_distinct_from_exact_empty
    (raw : RawGitStatusPayload)
    (hUnreadable : raw.readable = false) :
    decodeGitCleanliness raw =
      .error (.unreadablePayload "git_status" "unreadable git status output cannot be treated as clean") ∧
    decodeGitCleanliness
      { readable := true
        hasInProgressGitOp := false
        porcelainEntries := []
        hasUntracked := false
        hasAssumeUnchangedOrSkipWorktree := false
        hasDirtySubmodule := false } = .ok .clean ∧
    decodeGitCleanliness
      { readable := true
        hasInProgressGitOp := true
        porcelainEntries := []
        hasUntracked := false
        hasAssumeUnchangedOrSkipWorktree := false
        hasDirtySubmodule := false } = .ok .inProgressGitOp := by
  refine ⟨?_, rfl, rfl⟩
  unfold decodeGitCleanliness
  simp [hUnreadable]

theorem repoConfigYaml_untrusted_source_rejected
    (ctx : RepoConfigTrustContext) (raw : String)
    (hUntrusted : ctx.fromTrustedDefaultBranch = false) :
    decodeRepoConfigYaml ctx (.content raw) = .error .untrustedPolicySource := by
  unfold decodeRepoConfigYaml
  simp [hUntrusted]

theorem repoConfigEntries_allowRepoCommands_false_strips
    (ctx : RepoConfigTrustContext) (entries : List (String × YamlValue)) (cfg : DecodedRepoConfig)
    (hTrusted : ctx.fromTrustedDefaultBranch = true)
    (hNotEnabled : decodeYamlOptionalBool entries "allow_repo_commands" "allow_repo_commands" false = .ok false)
    (hOk : decodeRepoConfigEntries ctx entries = .ok cfg) :
    cfg.policy.commands = ⟨none, none, none, none⟩ ∧
    (match cfg.policy.testsAsEvidence with
      | .allow => True
      | .forbid cmd _ => cmd = none) := by
  unfold decodeRepoConfigEntries at hOk
  split at hOk
  · cases hOk
  · rw [hNotEnabled] at hOk
    dsimp only at hOk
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
                              · rw [hTrusted] at hOk
                                split at hOk
                                · cases hOk
                                · rename_i policy hConstruct
                                  cases hOk
                                  exact TrustedPolicySnapshot.construct_allowRepoCommands_false_strips
                                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ policy hConstruct

theorem repoConfigYaml_default_strips_commands_and_list_command
    (ctx : RepoConfigTrustContext) (cfg : DecodedRepoConfig)
    (hTrusted : ctx.fromTrustedDefaultBranch = true)
    (hOk :
      decodeRepoConfigYaml ctx
        (.content
          "commands:\n  verify: \"make check\"\n  lint: \"lake lint\"\nverify:\n  tests_as_evidence:\n    policy: forbid\n    list_command: \"list-tests\"\n") =
        .ok cfg) :
    cfg.policy.commands = ⟨none, none, none, none⟩ ∧
    (match cfg.policy.testsAsEvidence with
      | .allow => True
      | .forbid cmd _ => cmd = none) := by
  unfold decodeRepoConfigYaml at hOk
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
  have hParse :
      parseYaml
        "commands:\n  verify: \"make check\"\n  lint: \"lake lint\"\nverify:\n  tests_as_evidence:\n    policy: forbid\n    list_command: \"list-tests\"\n" =
      .ok (.map
        [ ("commands", .map [("verify", .str "make check"), ("lint", .str "lake lint")]),
          ("verify", .map [("tests_as_evidence", .map [("policy", .str "forbid"), ("list_command", .str "list-tests")])]) ]) := rfl
  rw [hParse] at hOk
  exact repoConfigEntries_allowRepoCommands_false_strips ctx _ cfg hTrusted rfl hOk

theorem repoConfigYaml_rejects_legacy_test_section
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "test:\n  no_surface: park\n") =
      .error (.unknownConfigKey "test"
        "legacy v1 'test.*' key is removed in vandv; run 'vandv migrate config' to migrate to 'verify.*'") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_legacy_commands_test
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "commands:\n  test: \"make test\"\n") =
      .error (.unknownConfigKey "commands.test"
        "legacy v1 'commands.test' key is removed in vandv; run 'vandv migrate config' to rename it to 'commands.verify'") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_legacy_auto_fix_test
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "auto_fix:\n  test: 2\n") =
      .error (.unknownConfigKey "auto_fix.test"
        "legacy v1 'auto_fix.test' key is removed in vandv; run 'vandv migrate config' to rename it to 'auto_fix.verify'") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_legacy_lint_covered_by_test
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "lint:\n  covered_by_test: true\n") =
      .error (.unknownConfigKey "lint.covered_by_test"
        "legacy v1 'lint.covered_by_test' key is removed in vandv; run 'vandv migrate config' to rename it to 'lint.covered_by_verify'") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_legacy_build_outputs
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "build_outputs:\n  - dist\n") =
      .error (.unknownConfigKey "build_outputs"
        "legacy v1 'build_outputs' (buildseed) is retired in vandv; run 'vandv migrate config' or move caching into 'commands.prepare'") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_legacy_daemon_key
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "daemon_connect_timeout: \"3s\"\n") =
      .error (.unknownConfigKey "daemon_connect_timeout"
        "legacy v1 daemon/IPC key 'daemon_connect_timeout' is retired in zero-daemon vandv; run 'vandv migrate config' to remove it") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_legacy_ci_release_after_checks_pass
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "ci:\n  release_after_checks_pass: true\n") =
      .error (.unknownConfigKey "ci.release_after_checks_pass"
        "legacy v1 'ci.release_after_checks_pass' is retired because vandv always exits cleanly at checks-passed; run 'vandv migrate config'") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_unknown_key
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "unknown_knob: true\n") =
      .error (.unknownConfigKey "unknown_knob"
        "unknown .vandv.yaml key 'unknown_knob' rejected fail-closed; run 'vandv migrate config' if migrating from v1") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_non_regular_blob_pr_template
    (ctx : RepoConfigTrustContext)
    (hTrusted : ctx.fromTrustedDefaultBranch = true)
    (hNotBlob : ctx.prTemplateRegularBlob = false) :
    decodeRepoConfigYaml ctx (.content "pr:\n  template: .github/pull_request_template.md\n") =
      .error (.invalidBlobPath
        "pr.template '.github/pull_request_template.md' is not a verified regular blob on the trusted default branch") := by
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hParse :
      parseYaml "pr:\n  template: .github/pull_request_template.md\n" =
      .ok (.map [("pr", .map [("template", .str ".github/pull_request_template.md")])]) := rfl
  rw [hParse]
  unfold decodeRepoConfigEntries
  simp only [hNotBlob, checkYamlAllowedKeys, allExcept, repoConfigAllowedTopKeys,
    decodeYamlOptionalBool, decodeYamlOptionalStringSeq, decodeYamlCommandsSection,
    decodeYamlReviewSection, decodeYamlDocumentSection, decodeYamlVerifySection,
    decodeYamlLintSection, decodeYamlPrSection, decodeYamlOptionalNonEmptyString,
    yamlFindEntry]
  rfl

theorem globalConfigYaml_rejects_retired_daemon_ipc_jev :
    decodeGlobalConfigYaml (.content "daemon_connect_timeout: \"3s\"\n") =
      .error (.unknownConfigKey "daemon_connect_timeout"
        "retired daemon/IPC key 'daemon_connect_timeout' is forbidden in zero-daemon vandv; remove it or run 'vandv migrate config'") ∧
    decodeGlobalConfigYaml (.content "ipc_socket: \"/tmp/v.sock\"\n") =
      .error (.unknownConfigKey "ipc_socket"
        "retired daemon/IPC key 'ipc_socket' is forbidden in zero-daemon vandv; remove it or run 'vandv migrate config'") ∧
    decodeGlobalConfigYaml (.content "jev:\n  review_assist: false\n") =
      .error (.unknownConfigKey "jev"
        "retired 'jev' configuration is forbidden in vandv; remove it or run 'vandv migrate config'") ∧
    decodeGlobalConfigYaml (.content "intent:\n  enabled: true\n") =
      .error (.unknownConfigKey "intent.enabled"
        "retired transcript-intent key 'intent.enabled' is forbidden in vandv; only 'intent.publish_intent' is supported") ∧
    decodeGlobalConfigYaml (.content "agent: claude\n") =
      .error (.schemaViolation "agent"
        "unsupported or retired harness 'claude' (expected 'auto' or 'antigravity')") :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem globalConfigYaml_accepts_canonical :
    decodeGlobalConfigYaml
      (.content
        "agent: antigravity\nagent_config:\n  antigravity:\n    model: pinned-model\nintent:\n  publish_intent: false\nheavy_work:\n  memory_reserve: 8GiB\n  default_timeout: 30m\nproviders:\n  github:\n    draft_pull_requests: true\n") =
      .ok
        { harness := .antigravity
          antigravity :=
            { model := some "pinned-model"
              effort := none
              pathOverride := none
              argsOverride := [] }
          publishIntent := false
          logLevel := "info"
          heavyWork := { memoryReserveMiB := some 8192, defaultTimeoutSec := some 1800 }
          autoFixDefaults := defaultAutoFixBudgets
          reviewMaxFixRounds := 3
          verifyMaxFixRounds := 3
          rebaseStrategy := .rebase
          githubDraftPullRequests := true } := rfl

theorem verifyOutputJson_rejects_prose_wrapped_bare_json
    (policy : TrustedPolicySnapshot) (pathExists trackedExists : String → Bool) :
    ∃ detail,
      decodeVerifyOutputJson policy false pathExists trackedExists
        (.content "Result: {}") =
        .error (.schemaViolation "verify_output" detail) :=
  ⟨_, rfl⟩

theorem verifyClaim_rejects_untested :
    decodeVerifyClaim
      { status := "untested"
        live := false
        evidenceOrReason := "not executed yet"
        trackedBy := none
        trackedByBlobExistsAtHead := false } =
      .error (.verifyVerdictClaimMismatch
        "untested claim rejected to correction turn, never silently converted to open") := rfl

theorem verifyOutput_rejects_noGo_without_confirmed_defect
    (policy : TrustedPolicySnapshot) (headShaRaw : String) (sha : CommitSha)
    (hSha : CommitSha.parse headShaRaw = .ok sha) :
    decodeVerifyOutput policy
      { readable := true
        headSha := headShaRaw
        verdict := "no-go"
        inconclusiveReason := none
        claims :=
          [ { status := "fail"
              live := true
              evidenceOrReason := "command failed with exit 1"
              trackedBy := none
              trackedByBlobExistsAtHead := false } ]
        findings := []
        unexpectedTestsDetected := false } =
      .error .verifyNoGoMissingConcreteDefect := by
  unfold decodeVerifyOutput
  rw [hSha]
  rfl

theorem verifyOutput_rejects_go_without_primary_evidence
    (policy : TrustedPolicySnapshot) (headShaRaw : String) (sha : CommitSha)
    (hSha : CommitSha.parse headShaRaw = .ok sha) :
    decodeVerifyOutput policy
      { readable := true
        headSha := headShaRaw
        verdict := "go"
        inconclusiveReason := none
        claims :=
          [ { status := "assumed"
              live := false
              evidenceOrReason := "assumed without primary evidence"
              trackedBy := none
              trackedByBlobExistsAtHead := false } ]
        findings := []
        unexpectedTestsDetected := false } =
      .error (.verifyVerdictClaimMismatch
        "go verdict requires at least one primary-evidence claim (pass, machineChecked, or argued)") := by
  unfold decodeVerifyOutput
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSha, mapExcept]
  have hClaim :
      decodeVerifyClaim
        { status := "assumed"
          live := false
          evidenceOrReason := "assumed without primary evidence"
          trackedBy := none
          trackedByBlobExistsAtHead := false } =
      .ok (.assumed "assumed without primary evidence") := rfl
  rw [hClaim]
  have hGo := VerifyVerdict.mkGo_rejects_without_primary
    (NonEmptyList.singleton (.assumed "assumed without primary evidence")) rfl
  have hVer : asciiLower (trimStr "go") = "go" := rfl
  cases policy.testsAsEvidence with
  | allow =>
    simp only [hVer, VerifyClaimStatus.isFail,
      List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      NonEmptyList.ofList?, Bool.false_and]
    rw [show ({ head := VerifyClaimStatus.assumed "assumed without primary evidence", tail := [] } :
      NonEmptyList VerifyClaimStatus) = NonEmptyList.singleton (.assumed "assumed without primary evidence") from rfl]
    rw [hGo]
  | forbid _ _ =>
    simp only [hVer, VerifyClaimStatus.isFail,
      List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      NonEmptyList.ofList?, Bool.and_false]
    rw [show ({ head := VerifyClaimStatus.assumed "assumed without primary evidence", tail := [] } :
      NonEmptyList VerifyClaimStatus) = NonEmptyList.singleton (.assumed "assumed without primary evidence") from rfl]
    rw [hGo]

theorem documentOutputJson_rejects_factual_auto_edit_without_defect
    (policy : TrustedPolicySnapshot) (pathExists : String → Bool)
    (headShaRaw : String) (sha : CommitSha)
    (hSha : CommitSha.parse headShaRaw = .ok sha) :
    let payloadObj : JsonValue :=
      .obj
        [ ("head_sha", .str headShaRaw),
          ("findings", .arr []),
          ("auto_edit_kind", .str "document-factual-defect"),
          ("modified_paths", .arr [.str "README.md"]) ]
    decodeDocumentOutputJson policy pathExists (.content (renderJson payloadObj)) =
      .error (.schemaViolation "document_output"
        "factual pass-1 auto-edit must emit at least one confirmed-defect finding") := by
  intro payloadObj
  have hJson : parseJson (renderJson payloadObj) = .ok payloadObj := by
    apply parseJson_renderJson payloadObj 128
    · refine ⟨by simp [List.map_cons, List.map_nil, List.nodup_cons], trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
    · simp [payloadObj, JsonValue.depth, JsonValue.depthEntries, JsonValue.depthList]
  unfold decodeDocumentOutputJson parseBoundaryJson
  dsimp only
  rw [hJson]
  change
    decodeDocumentOutput policy
      { readable := true
        headSha := headShaRaw
        findings := []
        autoEditKind := some "document-factual-defect"
        modifiedPaths := ["README.md"] } = _
  unfold decodeDocumentOutput
  rw [hSha]
  rfl

theorem forgeCIStatus_empty_checks_and_empty_app_safety
    (policy : TrustedPolicySnapshot) (headShaRaw : String) (sha : CommitSha)
    (hSha : CommitSha.parse headShaRaw = .ok sha) :
    (policy.noCi = false → decodeForgeCIStatus policy headShaRaw [] = .ok (.emptyChecksRefused sha)) ∧
    (policy.noCi = true → decodeForgeCIStatus policy headShaRaw [] = .ok (.noCiConfigured sha)) ∧
    decodeForgeCIStatus policy headShaRaw
      [{ name := "ci/build", appName := "", status := "failure", isReviewBotApp := true }] =
      .ok (.checksFailed sha (NonEmptyList.singleton "ci/build")) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hNoCi
    unfold decodeForgeCIStatus
    simp [hSha, hNoCi]
  · intro hNoCi
    unfold decodeForgeCIStatus
    simp [hSha, hNoCi]
  · unfold decodeForgeCIStatus
    rw [hSha]
    rfl

theorem prePushSafetyPlan_rejects_recovery_anchor_only
    (raw : RawPrePushSafetyFacts) (sha : CommitSha)
    (hNoAnc : raw.isAncestorOfTarget = false)
    (hNoTree : raw.hasIdenticalTreePreserved = false)
    (hNoExact : raw.isExactSubmittedOrLastPushedHead = false)
    (hParse : CommitSha.parse raw.proposedHeadSha = .ok sha)
    (hNoExp : raw.expectedRemoteHeadSha = none)
    (hClean : decodeGitCleanliness raw.gitStatus = .ok .clean) :
    decodePrePushSafetyPlan raw = .error .missingContainmentEvidence := by
  unfold decodePrePushSafetyPlan
  simp only [hParse, hNoExp, hClean, hNoAnc, hNoTree, hNoExact, Bool.false_eq_true, ↓reduceIte]
  exact PrePushSafetyPlan.construct_missing_containment_rejected sha none raw.archiveRef .clean

theorem decodePersistedAuthority_rejects_invalid_combinations
    (repoRaw actorRaw : String) (repo : RepoId) (actor : ActorId)
    (hRepo : RepoId.parse repoRaw = .ok repo)
    (hActor : ActorId.parse actorRaw = .ok actor) :
    decodePersistedAuthority
      { repoId := repoRaw
        actorId := actorRaw
        principal := "human-owner"
        origin := "unattended-automation"
        wasOwnerAuthority := true } =
      .error (.rehydrationError
        "corrupt persisted authority record: invalid principal/origin/owner-authority combination") ∧
    decodePersistedAuthority
      { repoId := repoRaw
        actorId := actorRaw
        principal := "independent-checker"
        origin := "explicit-interactive"
        wasOwnerAuthority := true } =
      .error (.rehydrationError
        "corrupt persisted authority record: invalid principal/origin/owner-authority combination") := by
  constructor
  · unfold decodePersistedAuthority
    rw [hRepo, hActor]
    rfl
  · unfold decodePersistedAuthority
    rw [hRepo, hActor]
    rfl

theorem eraseOwnerDecision_preserves_audit_record (o : OwnerAuthorityProof) :
    (eraseOwnerDecision (.approveCleanNoSurface o)).authorityRecord = o.toAuditRecord ∧
    (eraseOwnerDecision (.retryParkedStep o)).authorityRecord = o.toAuditRecord ∧
    (eraseOwnerDecision (.retryCleanup o)).authorityRecord = o.toAuditRecord ∧
    ∀ r, (eraseOwnerDecision (.abortRun o r)).authorityRecord = o.toAuditRecord :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem validatePersistedSnapshot_rejects_wrong_schema_version
    (expectedOwnership : RepoOwnership) (snap : Snapshot)
    (hBadVer : snap.schemaVersion ≠ currentSchemaVersion) :
    ∃ err, validatePersistedSnapshot expectedOwnership snap = .error err := by
  unfold validatePersistedSnapshot
  have hNe : (snap.schemaVersion != currentSchemaVersion) = true := by
    simp [hBadVer]
  simp [hNe]

theorem validatePersistedSnapshot_rejects_ownership_mismatch
    (expectedOwnership : RepoOwnership) (snap : Snapshot)
    (hMismatch : snap.state.ledger.ownership ≠ expectedOwnership) :
    ∃ err, validatePersistedSnapshot expectedOwnership snap = .error err := by
  unfold validatePersistedSnapshot
  by_cases hVer : (snap.schemaVersion != currentSchemaVersion) = true
  · exact ⟨_, by simp [hVer]; rfl⟩
  · by_cases hRepo : (snap.repo != expectedOwnership.repo) = true
    · exact ⟨_, by simp [hVer, hRepo]; rfl⟩
    · by_cases hLedRepo : (snap.state.ledger.repo != expectedOwnership.repo) = true
      · exact ⟨_, by simp [hVer, hRepo, hLedRepo]; rfl⟩
      · have hOwnNe : (snap.state.ledger.ownership != expectedOwnership) = true := by
          simp [hMismatch]
        exact ⟨_, by simp [hVer, hRepo, hLedRepo, hOwnNe]; rfl⟩

private theorem eraseDups_pair_length_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    ([a, b].eraseDups.length != [a, b].length) = false := by
  have hNe : (b == a) = false := beq_false_of_ne (Ne.symm h)
  unfold List.eraseDups List.eraseDupsBy
  simp [List.eraseDupsBy.loop, hNe]

theorem validatePersistedSnapshot_rejects_cross_branch_coordinator_conflict
    (repo : RepoId) (alice bob : ActorId) (ch1 ch2 : ChangeId)
    (cs1 cs2 : ChangeSetId) (run1 run2 : RunId)
    (br1 br2 : BranchRef) (head1 head2 : CommitSha)
    (def1 def2 : DefectId) (intent1 intent2 : NonVacuousIntent)
    (rat : NonVacuousRationale) (rc : RootCause)
    (hCh1NeCh2 : ch1 ≠ ch2)
    (hBr1NeBr2 : br1.branch ≠ br2.branch)
    (hRun1NeRun2 : run1 ≠ run2) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let aliceHuman : PersistedAuthorityRecord :=
      { repo := repo, actor := alice, principal := .humanOwner, origin := .explicitInteractive, wasOwnerAuthority := true }
    let aliceCoord : PersistedAuthorityRecord :=
      { repo := repo, actor := alice, principal := .authorizedOwnerCoordinator, origin := .explicitInteractive, wasOwnerAuthority := true }
    let occ1 := OccurrenceKey.singleton ch1
    let occ2 := OccurrenceKey.singleton ch2
    let d1 : ChangeDefect :=
      { defectId := def1
        source := src
        attributedChanges := occ1
        rootCauses := NonEmptyList.singleton rc
        contentKey := "k1"
        description := "branch 1 defect"
        repairIntroduced := false
        detectedAtHead := head1
        instanceClosure := some .fixedBeforeLanding
        systemicClosure := some (.ownerAcceptedRisk src aliceHuman rat) }
    let d2 : ChangeDefect :=
      { defectId := def2
        source := src
        attributedChanges := occ2
        rootCauses := NonEmptyList.singleton rc
        contentKey := "k2"
        description := "branch 2 defect"
        repairIntroduced := false
        detectedAtHead := head2
        instanceClosure := some .fixedBeforeLanding
        systemicClosure := some (.ownerAcceptedRisk src aliceCoord rat) }
    let runState1 : BranchRunState :=
      { branch := br1
        runId := run1
        changeSetId := cs1
        submittedHead := head1
        closingRefs := []
        policy := none
        changes := [{ changeId := ch1, repo := repo, intent := intent1, authorsAndFixers := NonEmptyList.singleton alice }]
        ejectedChanges := []
        sweptChanges := [ch1]
        lastObservedChangedPaths := []
        custody := none
        phase := .passedWithClosure head1 none false
        defects := [d1]
        stagedClosures := []
        verifiedUpstreamCommits := []
        settledEffects := []
        reviewRepairRounds := 0
        verifyRepairRounds := 0
        autoFixUsed := defaultAutoFixBudgets
        reconcileAttempts := 0
        stepResumeAttempts := 0
        ciPollAttempts := 0
        sweepsCompleted := 1
        passedWithOverride := false
        ciOverrideRationale := none
        stepStartedAtMs := 0
        roundStartedAtMs := 0
        lastActivityAtMs := 0 }
    let runState2 : BranchRunState :=
      { branch := br2
        runId := run2
        changeSetId := cs2
        submittedHead := head2
        closingRefs := []
        policy := none
        changes := [{ changeId := ch2, repo := repo, intent := intent2, authorsAndFixers := NonEmptyList.singleton bob }]
        ejectedChanges := []
        sweptChanges := [ch2]
        lastObservedChangedPaths := []
        custody := none
        phase := .passedWithClosure head2 none false
        defects := [d2]
        stagedClosures := []
        verifiedUpstreamCommits := []
        settledEffects := []
        reviewRepairRounds := 0
        verifyRepairRounds := 0
        autoFixUsed := defaultAutoFixBudgets
        reconcileAttempts := 0
        stepResumeAttempts := 0
        ciPollAttempts := 0
        sweepsCompleted := 1
        passedWithOverride := false
        ciOverrideRationale := none
        stepStartedAtMs := 0
        roundStartedAtMs := 0
        lastActivityAtMs := 0 }
    let sm1Rec : SM1Record :=
      { source := src
        state := .ownerAcceptedRisk aliceCoord rat
        seenOccurrences := ⟨occ1, [occ2]⟩
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let snap : Snapshot :=
      { schemaVersion := currentSchemaVersion
        repo := repo
        snapshotSeq := 13
        state :=
          { ledger :=
              { repo := repo
                ownership := ownership
                sm1 := [sm1Rec]
                changeAuthors := [(ch1, NonEmptyList.singleton alice), (ch2, NonEmptyList.singleton bob)]
                ejectedDefects := []
                passedChangeSets := [cs1, cs2]
                gateEscapes := []
                totalPassedChangeSets := 2
                pass1CleanChangeSets := 0
                totalConfirmedDefectsObserved := 2
                totalRefutedFalsePositives := 0
                totalNonBlockingObservations := 0
                falsePositiveRuleTargets := [] }
            seqNo := 13
            lastTimestampMs := 1300
            branchRuns := [runState1, runState2] } }
    validatePersistedSnapshot ownership snap =
      .error (.persistedAuthorityInvalid "sm1.ownerAcceptedRisk.acceptedBy: coordinator author/fixer conflict") := by
  intro ownership src aliceHuman aliceCoord occ1 occ2 d1 d2 runState1 runState2 sm1Rec snap
  have hOcc1ContainsCh1 : occ1.contains ch1 = true := by
    unfold OccurrenceKey.contains
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.contains, NonEmptyList.singleton]
  have hBrNames : ([br1.branch, br2.branch].eraseDups.length != [br1.branch, br2.branch].length) = false :=
    eraseDups_pair_length_eq hBr1NeBr2
  have hRunIds : ([run1, run2].eraseDups.length != [run1, run2].length) = false :=
    eraseDups_pair_length_eq hRun1NeRun2
  have hAuthorKeys : ([ch1, ch2].eraseDups.length != [ch1, ch2].length) = false :=
    eraseDups_pair_length_eq hCh1NeCh2
  have hAliceInOwners : ownership.hasOwner alice = true := by
    simp [ownership, RepoOwnership.hasOwner, NonEmptyList.contains]
  have hAliceInAcc :
      (defectsAuthorsForSource snap snap.state.ledger src (fun d =>
        match d.systemicClosure with
        | some (.ownerAcceptedRisk _ acc _) => acc.actor == aliceCoord.actor
        | _ => false)).contains alice = true := by
    apply List.contains_iff_mem.mpr
    unfold defectsAuthorsForSource
    rw [List.mem_eraseDups]
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨runState1, List.mem_cons_self .., ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨d1, ?_, ?_⟩
    · rw [List.mem_filter]
      exact ⟨List.mem_cons_self .., by simp [d1, aliceHuman, aliceCoord]⟩
    · unfold lookupLedgerAuthors
      rw [List.mem_eraseDups]
      apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_flatMap.mpr
      refine ⟨(ch1, NonEmptyList.singleton alice), ?_, List.mem_cons_self ..⟩
      rw [List.mem_filter]
      exact ⟨List.mem_cons_self .., hOcc1ContainsCh1⟩
  have hSM1Err :
      validateSnapshotSM1Record snap snap.state.ledger sm1Rec =
        .error (.persistedAuthorityInvalid "sm1.ownerAcceptedRisk.acceptedBy: coordinator author/fixer conflict") := by
    unfold validateSnapshotSM1Record
    have hRepoEq : (sm1Rec.source.repo != snap.state.ledger.repo) = false := by simp [sm1Rec, src, snap]
    have hActorRepoEq : (aliceCoord.repo != ownership.repo) = false := by simp [aliceCoord, ownership]
    simp only [sm1Rec, hRepoEq, Bool.false_eq_true, ↓reduceIte]
    change
      (match validateSnapshotAuthority ownership aliceCoord true
          (defectsAuthorsForSource snap snap.state.ledger src (fun d =>
            match d.systemicClosure with
            | some (.ownerAcceptedRisk _ acc _) => acc.actor == aliceCoord.actor
            | _ => false))
          false "sm1.ownerAcceptedRisk.acceptedBy" with
      | Except.error err => Except.error err
      | Except.ok () => Except.ok ()) = _
    unfold validateSnapshotAuthority
    simp only [hActorRepoEq, Bool.false_eq_true, ↓reduceIte, aliceCoord, hAliceInOwners,
      Bool.not_true, ownership, hAliceInAcc]
    rfl
  have hNonTermEmpty :
      (snap.state.branchRuns.filter fun br => !br.phase.isTerminal) = [] := by
    simp [snap, runState1, runState2, SM2Phase.isTerminal]
  have hSm1One :
      ([src].eraseDups.length != [src].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hCheck1 : (snap.schemaVersion != currentSchemaVersion) = false := by simp [snap]
  have hCheck2 : (snap.repo != ownership.repo) = false := by simp [snap, ownership]
  have hCheck3 : (snap.state.ledger.repo != ownership.repo) = false := by simp [snap, ownership]
  have hCheck4 : (snap.state.ledger.ownership != ownership) = false := by simp [snap]
  have hCheck5 : (snap.state.seqNo != snap.snapshotSeq) = false := by simp [snap]
  have hMapBr : snap.state.branchRuns.map (·.branch.branch) = [br1.branch, br2.branch] := rfl
  have hMapRun : snap.state.branchRuns.map (·.runId) = [run1, run2] := rfl
  have hMapAuth : snap.state.ledger.changeAuthors.map (·.1) = [ch1, ch2] := rfl
  have hMapSm1 : snap.state.ledger.sm1.map (·.source) = [src] := rfl
  have hAllSm1 :
      allExcept (validateSnapshotSM1Record snap snap.state.ledger) snap.state.ledger.sm1 =
        .error (.persistedAuthorityInvalid "sm1.ownerAcceptedRisk.acceptedBy: coordinator author/fixer conflict") := by
    have hList : snap.state.ledger.sm1 = [sm1Rec] := rfl
    rw [hList]
    unfold allExcept
    rw [hSM1Err]
  unfold validatePersistedSnapshot
  dsimp only
  simp only [hCheck1, hCheck2, hCheck3, hCheck4, hCheck5, hMapBr, hBrNames, hMapRun, hRunIds,
    hNonTermEmpty, List.flatMap_nil, List.eraseDups_nil, List.length_nil, bne_self_eq_false,
    hMapAuth, hAuthorKeys, hMapSm1, hSm1One, hAllSm1, Bool.false_eq_true, ↓reduceIte]

theorem validatePersistedSnapshot_rejects_unswept_defect
    (ledger : RepoLedger) (br : BranchRunState) (brAllChanges : List ChangeRecord)
    (d : ChangeDefect) (cid : ChangeId)
    (hAttr : cid ∈ d.attributedChanges.changes.toList)
    (hNotSwept : br.sweptChanges.contains cid = false) :
    ∃ err, validateSnapshotBranchDefect ledger br brAllChanges d = .error err := by
  unfold validateSnapshotBranchDefect
  have hFail :
      ∀ xs : List ChangeId, cid ∈ xs →
        ∃ err, allExcept
          (fun c =>
            if br.sweptChanges.contains c then .ok ()
            else .error (RehydrationError.invalidSnapshotState
              s!"defect {d.defectId.value} attributed to unswept change {c.value} in snapshot"))
          xs = .error err := by
    intro xs hMem
    induction xs with
    | nil => cases hMem
    | cons x rest ih =>
      simp only [allExcept]
      cases hMem with
      | head =>
        simp only [hNotSwept, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl⟩
      | tail _ hTail =>
        cases hCur : br.sweptChanges.contains x with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
        | true =>
          simp only [↓reduceIte]
          exact ih hTail
  obtain ⟨err, hErr⟩ := hFail d.attributedChanges.changes.toList hAttr
  rw [hErr]
  exact ⟨err, rfl⟩

theorem validatePersistedSnapshot_rejects_unclosed_defect_in_publish_phase
    (ledger : RepoLedger) (br : BranchRunState) (d : ChangeDefect) (expectedOverride : Bool)
    (hReq : requiresClosedDefectsForPhase br.phase = true)
    (hMem : d ∈ br.defects)
    (hOpen : d.isClosed = false) :
    ∃ err, validateSnapshotPhaseConsistency ledger br expectedOverride = .error err := by
  unfold validateSnapshotPhaseConsistency
  simp only [hReq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hStaged : br.stagedClosures.isEmpty = true
  · simp only [hStaged, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hFail :
        ∀ ds : List ChangeDefect, d ∈ ds →
          ∃ err, allExcept
            (fun x =>
              if !x.isClosed then
                .error (RehydrationError.invalidSnapshotState
                  s!"unclosed defect {x.defectId.value} forbidden in publish/CI/terminal phase")
              else if !ledger.sm1.any (fun r => r.source == x.source) then
                .error (RehydrationError.invalidSnapshotState
                  s!"missing SM1 record for {x.source.render} in publish/CI/terminal phase")
              else
                .ok ())
            ds = .error err := by
      intro ds hIn
      induction ds with
      | nil => cases hIn
      | cons x rest ih =>
        simp only [allExcept]
        cases hIn with
        | head =>
          simp only [hOpen, Bool.not_false, ↓reduceIte]
          exact ⟨_, rfl⟩
        | tail _ hTail =>
          cases hX : x.isClosed with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨_, rfl⟩
          | true =>
            cases hSm : ledger.sm1.any (fun r => r.source == x.source) with
            | false =>
              simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, rfl⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ih hTail
    obtain ⟨err, hErr⟩ := hFail br.defects hMem
    rw [hErr]
    exact ⟨err, rfl⟩
  · have hNotEmpty : (!br.stagedClosures.isEmpty) = true := by
      cases hE : br.stagedClosures.isEmpty
      · rfl
      · exact absurd hE hStaged
    simp only [hNotEmpty, ↓reduceIte]
    exact ⟨_, rfl⟩

theorem validatePersistedSnapshot_rejects_cross_branch_watermark_conflict
    (repo : RepoId) (alice bob : ActorId) (ch1 ch2 : ChangeId)
    (cs1 cs2 : ChangeSetId) (run1 run2 : RunId)
    (br1 br2 : BranchRef) (head1 head2 : CommitSha)
    (def1 : DefectId) (intent1 intent2 : NonVacuousIntent)
    (rat : NonVacuousRationale) (rc : RootCause)
    (hCh1NeCh2 : ch1 ≠ ch2)
    (hBr1NeBr2 : br1.branch ≠ br2.branch)
    (hRun1NeRun2 : run1 ≠ run2) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let aliceHuman : PersistedAuthorityRecord :=
      { repo := repo, actor := alice, principal := .humanOwner, origin := .explicitInteractive, wasOwnerAuthority := true }
    let aliceCoord : PersistedAuthorityRecord :=
      { repo := repo, actor := alice, principal := .authorizedOwnerCoordinator, origin := .explicitInteractive, wasOwnerAuthority := true }
    let occ1 := OccurrenceKey.singleton ch1
    let occ2 := OccurrenceKey.singleton ch2
    let d1 : ChangeDefect :=
      { defectId := def1
        source := src
        attributedChanges := occ1
        rootCauses := NonEmptyList.singleton rc
        contentKey := "k1"
        description := "branch 1 defect"
        repairIntroduced := false
        detectedAtHead := head1
        instanceClosure := some .fixedBeforeLanding
        systemicClosure := some (.ownerAcceptedRisk src aliceHuman rat) }
    let runState1 : BranchRunState :=
      { branch := br1
        runId := run1
        changeSetId := cs1
        submittedHead := head1
        closingRefs := []
        policy := none
        changes := [{ changeId := ch1, repo := repo, intent := intent1, authorsAndFixers := NonEmptyList.singleton alice }]
        ejectedChanges := []
        sweptChanges := [ch1]
        lastObservedChangedPaths := []
        custody := none
        phase := .passedWithClosure head1 none false
        defects := [d1]
        stagedClosures := []
        verifiedUpstreamCommits := []
        settledEffects := []
        reviewRepairRounds := 0
        verifyRepairRounds := 0
        autoFixUsed := defaultAutoFixBudgets
        reconcileAttempts := 0
        stepResumeAttempts := 0
        ciPollAttempts := 0
        sweepsCompleted := 1
        passedWithOverride := false
        ciOverrideRationale := none
        stepStartedAtMs := 0
        roundStartedAtMs := 0
        lastActivityAtMs := 0 }
    let runState2 : BranchRunState :=
      { branch := br2
        runId := run2
        changeSetId := cs2
        submittedHead := head2
        closingRefs := []
        policy := none
        changes := [{ changeId := ch2, repo := repo, intent := intent2, authorsAndFixers := NonEmptyList.singleton bob }]
        ejectedChanges := []
        sweptChanges := [ch2]
        lastObservedChangedPaths := []
        custody := none
        phase := .sweeping .review [.review, .document, .verify, .lint] head2
        defects := []
        stagedClosures := []
        verifiedUpstreamCommits := []
        settledEffects := []
        reviewRepairRounds := 0
        verifyRepairRounds := 0
        autoFixUsed := defaultAutoFixBudgets
        reconcileAttempts := 0
        stepResumeAttempts := 0
        ciPollAttempts := 0
        sweepsCompleted := 0
        passedWithOverride := false
        ciOverrideRationale := none
        stepStartedAtMs := 0
        roundStartedAtMs := 0
        lastActivityAtMs := 0 }
    let wm : ChurnWatermark :=
      { source := src
        acknowledgedCount := 1
        acknowledgedBy := aliceCoord
        rationale := rat }
    let sm1Rec : SM1Record :=
      { source := src
        state := .defectDetected
        seenOccurrences := ⟨occ1, [occ2]⟩
        repairIntroducedCount := 0
        watermark := some wm
        churnThreshold := 3
        thresholdValid := by decide }
    let snap : Snapshot :=
      { schemaVersion := currentSchemaVersion
        repo := repo
        snapshotSeq := 14
        state :=
          { ledger :=
              { repo := repo
                ownership := ownership
                sm1 := [sm1Rec]
                changeAuthors := [(ch1, NonEmptyList.singleton alice), (ch2, NonEmptyList.singleton bob)]
                ejectedDefects := []
                passedChangeSets := [cs1]
                gateEscapes := []
                totalPassedChangeSets := 1
                pass1CleanChangeSets := 0
                totalConfirmedDefectsObserved := 2
                totalRefutedFalsePositives := 0
                totalNonBlockingObservations := 0
                falsePositiveRuleTargets := [] }
            seqNo := 14
            lastTimestampMs := 1400
            branchRuns := [runState1, runState2] } }
    validatePersistedSnapshot ownership snap =
      .error (.persistedAuthorityInvalid "sm1.watermark.acknowledgedBy: coordinator author/fixer conflict") := by
  intro ownership src aliceHuman aliceCoord occ1 occ2 d1 runState1 runState2 wm sm1Rec snap
  have hOcc1ContainsCh1 : occ1.contains ch1 = true := by
    unfold OccurrenceKey.contains
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.contains, NonEmptyList.singleton]
  have hBrNames : ([br1.branch, br2.branch].eraseDups.length != [br1.branch, br2.branch].length) = false :=
    eraseDups_pair_length_eq hBr1NeBr2
  have hRunIds : ([run1, run2].eraseDups.length != [run1, run2].length) = false :=
    eraseDups_pair_length_eq hRun1NeRun2
  have hAuthorKeys : ([ch1, ch2].eraseDups.length != [ch1, ch2].length) = false :=
    eraseDups_pair_length_eq hCh1NeCh2
  have hAliceInOwners : ownership.hasOwner alice = true := by
    simp [ownership, RepoOwnership.hasOwner, NonEmptyList.contains]
  have hSM1Err :
      validateSnapshotSM1Record snap snap.state.ledger sm1Rec =
        .error (.persistedAuthorityInvalid "sm1.watermark.acknowledgedBy: coordinator author/fixer conflict") := by
    unfold validateSnapshotSM1Record
    have hRepoEq : (sm1Rec.source.repo != snap.state.ledger.repo) = false := by simp [sm1Rec, src, snap]
    have hWmSrcEq : (wm.source != sm1Rec.source) = false := by simp [wm, sm1Rec]
    have hWmCntOk : ¬ (wm.acknowledgedCount > sm1Rec.totalDistinctOccurrences) := by
      simp [wm, sm1Rec, SM1Record.totalDistinctOccurrences, NonEmptyList.length]
    have hActorRepoEq : (aliceCoord.repo != ownership.repo) = false := by simp [aliceCoord, ownership]
    simp only [sm1Rec, hRepoEq, hWmSrcEq, hWmCntOk, Bool.false_eq_true, ↓reduceIte]
    have hOwnEq : snap.state.ledger.ownership = ownership := rfl
    rw [hOwnEq]
    unfold validateSnapshotAuthority
    simp only [wm, aliceCoord, ownership, hActorRepoEq, Bool.false_eq_true, ↓reduceIte,
      hAliceInOwners, Bool.not_true]
    split
    · rfl
    · rename_i hNot
      exfalso
      apply hNot
      apply List.contains_iff_mem.mpr
      unfold defectsAuthorsForSource
      rw [List.mem_eraseDups]
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_flatMap.mpr
      refine ⟨runState1, List.mem_cons_self .., ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨d1, ?_, ?_⟩
      · rw [List.mem_filter]
        exact ⟨List.mem_cons_self .., by simp [d1, aliceHuman]⟩
      · unfold lookupLedgerAuthors
        rw [List.mem_eraseDups]
        apply List.mem_append.mpr
        apply Or.inl
        apply List.mem_flatMap.mpr
        refine ⟨(ch1, NonEmptyList.singleton alice), ?_, List.mem_cons_self ..⟩
        rw [List.mem_filter]
        exact ⟨List.mem_cons_self .., hOcc1ContainsCh1⟩
  have hNonTermOne :
      (snap.state.branchRuns.filter fun br => !br.phase.isTerminal) = [runState2] := by
    simp [snap, runState1, runState2, SM2Phase.isTerminal]
  have hCh2One :
      ([ch2].eraseDups.length != [ch2].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hSm1One :
      ([src].eraseDups.length != [src].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hCheck1 : (snap.schemaVersion != currentSchemaVersion) = false := by simp [snap]
  have hCheck2 : (snap.repo != ownership.repo) = false := by simp [snap, ownership]
  have hCheck3 : (snap.state.ledger.repo != ownership.repo) = false := by simp [snap, ownership]
  have hCheck4 : (snap.state.ledger.ownership != ownership) = false := by simp [snap]
  have hCheck5 : (snap.state.seqNo != snap.snapshotSeq) = false := by simp [snap]
  have hMapBr : snap.state.branchRuns.map (·.branch.branch) = [br1.branch, br2.branch] := rfl
  have hMapRun : snap.state.branchRuns.map (·.runId) = [run1, run2] := rfl
  have hMapAuth : snap.state.ledger.changeAuthors.map (·.1) = [ch1, ch2] := rfl
  have hMapSm1 : snap.state.ledger.sm1.map (·.source) = [src] := rfl
  have hAllSm1 :
      allExcept (validateSnapshotSM1Record snap snap.state.ledger) snap.state.ledger.sm1 =
        .error (.persistedAuthorityInvalid "sm1.watermark.acknowledgedBy: coordinator author/fixer conflict") := by
    have hList : snap.state.ledger.sm1 = [sm1Rec] := rfl
    rw [hList]
    unfold allExcept
    rw [hSM1Err]
  unfold validatePersistedSnapshot
  dsimp only
  simp only [hCheck1, hCheck2, hCheck3, hCheck4, hCheck5, hMapBr, hBrNames, hMapRun, hRunIds,
    hNonTermOne, runState2, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, hCh2One, hMapAuth, hAuthorKeys, hMapSm1, hSm1One, hAllSm1,
    Bool.false_eq_true, ↓reduceIte]

end

end VandVCore
