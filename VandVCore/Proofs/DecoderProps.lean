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
      (trimStr probe.targetWorktreeRel).isEmpty = true ∨
      hasForbiddenControl (trimStr probe.targetWorktreeRel) false = true) :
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
    have hInLower : asciiLower marker ∈ forbiddenWorkspaceMarkersLower := by
      unfold forbiddenWorkspaceMarkersLower
      exact List.mem_map_of_mem hMarker
    have hInFiltered :
        marker ∈ (raw.ancestorEntries.map trimStr).filter
          (fun e => forbiddenWorkspaceMarkersLower.contains (asciiLower e)) := by
      rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [List.mem_map]
        exact ⟨marker, hPresent, hTrimMarker⟩
      · exact List.contains_iff_mem.mpr hInLower
    have hNotNil :
        detectForbiddenWorkspaceMarkers raw.ancestorEntries ≠ [] := by
      intro hNil
      unfold detectForbiddenWorkspaceMarkers at hNil
      have hSub := List.mem_eraseDups.mpr hInFiltered
      rw [hNil] at hSub
      cases hSub
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hNotNil))))))

theorem neutralization_rejects_case_variant_workspace_markers
    (raw : RawNeutralizationEnvProbe) (variant : String)
    (hDis : raw.disableProjectSettings = true)
    (hVariant : variant ∈ ["agents.md", ".GIT", "gemini.md", ".Agents", "_AGENT"])
    (hPresent : variant ∈ raw.ancestorEntries) :
    ∃ err, decodeAgentNeutralizationProbe raw = .error err := by
  unfold decodeAgentNeutralizationProbe
  apply decideAgentNeutralization_disable_rejects_unsafe
  · exact hDis
  · have hTrimAndHit :
        trimStr variant = variant ∧ forbiddenWorkspaceMarkersLower.contains (asciiLower variant) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hVariant
      rcases hVariant with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hInFiltered :
        variant ∈ (raw.ancestorEntries.map trimStr).filter
          (fun e => forbiddenWorkspaceMarkersLower.contains (asciiLower e)) := by
      rw [List.mem_filter]
      refine ⟨?_, hTrimAndHit.2⟩
      rw [List.mem_map]
      exact ⟨variant, hPresent, hTrimAndHit.1⟩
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

theorem repoConfigYaml_rejects_deleted_auto_fix_ci
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "auto_fix:\n  ci: 3\n") =
      .error (.unknownConfigKey "auto_fix.ci"
        "retired key 'auto_fix.ci' is removed in vandv (blocking forge CI always parks fail-closed as forgeCIBlocking); run 'vandv migrate config' to remove it") := by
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

theorem repoConfigYaml_default_prTemplateRegularBlob_fails_closed
    (repo : RepoId) (defaultBranch : String) (sha : CommitSha) (digest : PolicyDigest) :
    let ctx : RepoConfigTrustContext :=
      { fromTrustedDefaultBranch := true
        repo := repo
        trustedDefaultBranch := defaultBranch
        trustedCommitSha := sha
        configDigest := digest }
    decodeRepoConfigYaml ctx (.content "pr:\n  template: .github/pull_request_template.md\n") =
      .error (.invalidBlobPath
        "pr.template '.github/pull_request_template.md' is not a verified regular blob on the trusted default branch") ∧
    decodeYamlPrSection [("pr", .map [("appendix", .str "minimal")])] ctx.prTemplateRegularBlob =
      .ok { templatePath := none, baseBranchOverride := none, publishIntent := true, minimalAppendix := true } := by
  intro ctx
  exact ⟨repoConfigYaml_rejects_non_regular_blob_pr_template ctx rfl rfl, rfl⟩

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

theorem globalConfigYaml_rejects_deleted_unwired_keys :
    decodeGlobalConfigYaml (.content "log_level: debug\n") =
      .error (.unknownConfigKey "log_level"
        "retired global key 'log_level' is removed in vandv; remove it or run 'vandv migrate config'") ∧
    decodeGlobalConfigYaml (.content "auto_fix:\n  review: 1\n") =
      .error (.unknownConfigKey "auto_fix"
        "retired global policy-overlap key 'auto_fix' is removed in vandv; configure 'auto_fix' in trusted default-branch .vandv.yaml or run 'vandv migrate config'") ∧
    decodeGlobalConfigYaml (.content "review:\n  max_fix_rounds: 5\n") =
      .error (.unknownConfigKey "review"
        "retired global policy-overlap key 'review' is removed in vandv; configure 'review' in trusted default-branch .vandv.yaml or run 'vandv migrate config'") ∧
    decodeGlobalConfigYaml (.content "verify:\n  max_fix_rounds: 5\n") =
      .error (.unknownConfigKey "verify"
        "retired global policy-overlap key 'verify' is removed in vandv; configure 'verify' in trusted default-branch .vandv.yaml or run 'vandv migrate config'") ∧
    decodeGlobalConfigYaml (.content "rebase:\n  strategy: merge\n") =
      .error (.unknownConfigKey "rebase"
        "retired global policy-overlap key 'rebase' is removed in vandv; configure 'rebase' in trusted default-branch .vandv.yaml or run 'vandv migrate config'") :=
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
          heavyWork := { memoryReserveMiB := some 8192, defaultTimeoutSec := some 1800 }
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

theorem documentOutput_rejects_deterministic_format_with_confirmed_defect
    (policy : TrustedPolicySnapshot)
    (headShaRaw : String) (sha : CommitSha)
    (rf : RawGateFinding) (cf : ConfirmedDefectFinding) (rest : List RawGateFinding)
    (restDecoded : List GateFinding)
    (hSha : CommitSha.parse headShaRaw = .ok sha)
    (hDec : mapExcept (decodeGateFinding policy.repo) (rf :: rest) = .ok (.confirmedDefect cf :: restDecoded)) :
    decodeDocumentOutput policy
      { readable := true
        headSha := headShaRaw
        findings := rf :: rest
        autoEditKind := some "deterministic-mechanical-format"
        modifiedPaths := ["src/app.lean"] } =
      .error (.schemaViolation "document_output"
        "deterministic mechanical format cannot emit confirmed-defect findings") := by
  unfold decodeDocumentOutput
  rw [hSha]
  dsimp only
  rw [hDec]
  rfl

theorem documentOutput_accepts_multiple_confirmed_defects
    (policy : TrustedPolicySnapshot)
    (headShaRaw : String) (sha : CommitSha)
    (rf1 rf2 : RawGateFinding) (cf1 cf2 : ConfirmedDefectFinding)
    (hSha : CommitSha.parse headShaRaw = .ok sha)
    (hDec : mapExcept (decodeGateFinding policy.repo) [rf1, rf2] = .ok [.confirmedDefect cf1, .confirmedDefect cf2]) :
    decodeDocumentOutput policy
      { readable := true
        headSha := headShaRaw
        findings := [rf1, rf2]
        autoEditKind := none
        modifiedPaths := [] } =
      .ok { headSha := sha
            findings := [.confirmedDefect cf1, .confirmedDefect cf2]
            autoEditKind := none
            modifiedPaths := [] } ∧
    decodeDocumentOutput policy
      { readable := true
        headSha := headShaRaw
        findings := [rf1, rf2]
        autoEditKind := some "document-factual-defect"
        modifiedPaths := ["README.md"] } =
      .ok { headSha := sha
            findings := [.confirmedDefect cf1, .confirmedDefect cf2]
            autoEditKind := some .documentFactualDefect
            modifiedPaths := ["README.md"] } ∧
    decodeDocumentOutput policy
      { readable := true
        headSha := headShaRaw
        findings := [rf1, rf2]
        autoEditKind := some "lint-factual-defect"
        modifiedPaths := ["src/app.lean"] } =
      .ok { headSha := sha
            findings := [.confirmedDefect cf1, .confirmedDefect cf2]
            autoEditKind := some .lintFactualDefect
            modifiedPaths := ["src/app.lean"] } := by
  refine ⟨?_, ?_, ?_⟩
  · unfold decodeDocumentOutput; rw [hSha]; dsimp only; rw [hDec]; rfl
  · unfold decodeDocumentOutput; rw [hSha]; dsimp only; rw [hDec]; rfl
  · unfold decodeDocumentOutput; rw [hSha]; dsimp only; rw [hDec]; rfl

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

theorem preEntryContainment_noRemoteBranch_contained
    (raw : RawPreEntryContainmentFacts) (sub : CommitSha)
    (hSub : CommitSha.parse raw.submittedHeadSha = .ok sub)
    (hNoRem : raw.remoteHeadSha = none) :
    decodePreEntryContainment raw = .ok (.contained .noRemoteBranch) := by
  unfold decodePreEntryContainment
  simp [hSub, hNoRem]

theorem preEntryContainment_valid_conditions_never_diverge
    (raw : RawPreEntryContainmentFacts) (sub rem : CommitSha) (remRaw : String)
    (hSub : CommitSha.parse raw.submittedHeadSha = .ok sub)
    (hRemSome : raw.remoteHeadSha = some remRaw)
    (hRem : CommitSha.parse remRaw = .ok rem)
    (hCond :
      rem = sub ∨
      raw.remoteIsAncestorOfSubmitted = true ∨
      raw.remoteIsAncestorOfDefaultBase = true ∨
      raw.hasIdenticalTree = true) :
    ∃ reason, decodePreEntryContainment raw = .ok (.contained reason) := by
  unfold decodePreEntryContainment
  simp only [hSub, hRemSome, hRem]
  by_cases hEq : (rem == sub) = true
  · exact ⟨.exactMatch, by simp [hEq]⟩
  · by_cases hAncSub : raw.remoteIsAncestorOfSubmitted = true
    · exact ⟨.remoteAncestorOfSubmitted, by simp [hEq, hAncSub]⟩
    · by_cases hAncBase : raw.remoteIsAncestorOfDefaultBase = true
      · exact ⟨.remoteAncestorOfDefaultBase, by simp [hEq, hAncSub, hAncBase]⟩
      · by_cases hTree : raw.hasIdenticalTree = true
        · exact ⟨.identicalTree, by simp [hEq, hAncSub, hAncBase, hTree]⟩
        · rcases hCond with rfl | h1 | h2 | h3
          · exfalso
            exact hEq (by simp)
          · exact absurd h1 hAncSub
          · exact absurd h2 hAncBase
          · exact absurd h3 hTree

theorem preEntryContainment_diverged_iff
    (raw : RawPreEntryContainmentFacts) (sub rem : CommitSha) (remRaw : String)
    (hSub : CommitSha.parse raw.submittedHeadSha = .ok sub)
    (hRemSome : raw.remoteHeadSha = some remRaw)
    (hRem : CommitSha.parse remRaw = .ok rem) :
    decodePreEntryContainment raw = .ok (.diverged sub rem) ↔
      (rem ≠ sub ∧
       raw.remoteIsAncestorOfSubmitted = false ∧
       raw.remoteIsAncestorOfDefaultBase = false ∧
       raw.hasIdenticalTree = false) := by
  unfold decodePreEntryContainment
  simp only [hSub, hRemSome, hRem]
  constructor
  · intro hDiv
    by_cases hEq : (rem == sub) = true
    · simp [hEq] at hDiv
    · by_cases hAncSub : raw.remoteIsAncestorOfSubmitted = true
      · simp [hEq, hAncSub] at hDiv
      · by_cases hAncBase : raw.remoteIsAncestorOfDefaultBase = true
        · simp [hEq, hAncSub, hAncBase] at hDiv
        · by_cases hTree : raw.hasIdenticalTree = true
          · simp [hEq, hAncSub, hAncBase, hTree] at hDiv
          · refine ⟨?_, ?_, ?_, ?_⟩
            · intro hSame
              exact hEq (by simp [hSame])
            · cases hA : raw.remoteIsAncestorOfSubmitted <;> simp_all
            · cases hB : raw.remoteIsAncestorOfDefaultBase <;> simp_all
            · cases hT : raw.hasIdenticalTree <;> simp_all
  · rintro ⟨hNe, hAncSub, hAncBase, hTree⟩
    have hBeqFalse : (rem == sub) = false := beq_false_of_ne hNe
    simp [hBeqFalse, hAncSub, hAncBase, hTree]

theorem preEntryContainment_rejects_invalid_shas
    (raw : RawPreEntryContainmentFacts) :
    (∀ err, CommitSha.parse raw.submittedHeadSha = .error err →
      decodePreEntryContainment raw = .error err) ∧
    (∀ sub remRaw err,
      CommitSha.parse raw.submittedHeadSha = .ok sub →
      raw.remoteHeadSha = some remRaw →
      CommitSha.parse remRaw = .error err →
      decodePreEntryContainment raw = .error err) := by
  constructor
  · intro err hSub
    unfold decodePreEntryContainment
    simp [hSub]
  · intro sub remRaw err hSub hSome hRem
    unfold decodePreEntryContainment
    simp [hSub, hSome, hRem]

theorem decodePrePushSafetyPlanForRun_accepted_and_fail_closed
    (proposedHead remoteHead : CommitSha)
    (acceptedSubmittedHeads : List CommitSha)
    (lastPushedHead : Option CommitSha)
    (archiveRef : String)
    (gitStatus : RawGitStatusPayload)
    (hClean : decodeGitCleanliness gitStatus = .ok .clean) :
    (remoteHead ∈ acceptedSubmittedHeads →
      isValidArchiveRef (trimStr archiveRef) = true →
      ∃ plan,
        decodePrePushSafetyPlanForRun proposedHead (some remoteHead) acceptedSubmittedHeads
          lastPushedHead false false archiveRef gitStatus = .ok plan ∧
        plan.proposedHead = proposedHead ∧
        plan.expectedRemoteHead = some remoteHead ∧
        plan.containment = .exactSubmittedOrLastPushedHead) ∧
    (remoteHead ∉ acceptedSubmittedHeads →
      lastPushedHead ≠ some remoteHead →
      decodePrePushSafetyPlanForRun proposedHead (some remoteHead) acceptedSubmittedHeads
        lastPushedHead false false archiveRef gitStatus = .error .missingContainmentEvidence) := by
  constructor
  · intro hMem hArch
    have hAcc : isAcceptedSubmittedOrLastPushedHead proposedHead (some remoteHead)
        acceptedSubmittedHeads lastPushedHead = true := by
      unfold isAcceptedSubmittedOrLastPushedHead
      simp [hMem]
    obtain ⟨p, hOk, hP, hE, hC, _, _⟩ :=
      PrePushSafetyPlan.construct_ok proposedHead (some remoteHead) .exactSubmittedOrLastPushedHead archiveRef hArch
    refine ⟨p, ?_, hP, hE, hC⟩
    unfold decodePrePushSafetyPlanForRun
    simp only [hClean, hAcc, Bool.false_eq_true, ↓reduceIte]
    exact hOk
  · intro hNotMem hNotLast
    have hAccFalse : isAcceptedSubmittedOrLastPushedHead proposedHead (some remoteHead)
        acceptedSubmittedHeads lastPushedHead = false := by
      unfold isAcceptedSubmittedOrLastPushedHead
      simp [hNotMem, hNotLast]
    unfold decodePrePushSafetyPlanForRun
    simp only [hClean, hAccFalse, Bool.false_eq_true, ↓reduceIte]
    exact PrePushSafetyPlan.construct_missing_containment_rejected proposedHead (some remoteHead) archiveRef .clean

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

theorem validatePersistedSnapshot_ownership_mismatch_detail
    (expectedOwnership : RepoOwnership) (snap : Snapshot)
    (hVer : snap.schemaVersion = currentSchemaVersion)
    (hRepo : snap.repo = expectedOwnership.repo)
    (hLedRepo : snap.state.ledger.repo = expectedOwnership.repo)
    (hMismatch : snap.state.ledger.ownership ≠ expectedOwnership) :
    validatePersistedSnapshot expectedOwnership snap =
      .error (.persistedAuthorityInvalid
        (formatSnapshotOwnershipMismatch expectedOwnership snap.state.ledger.ownership)) := by
  unfold validatePersistedSnapshot
  have h1 : (snap.schemaVersion != currentSchemaVersion) = false := by simp [hVer]
  have h2 : (snap.repo != expectedOwnership.repo) = false := by simp [hRepo]
  have h3 : (snap.state.ledger.repo != expectedOwnership.repo) = false := by simp [hLedRepo]
  have h4 : (snap.state.ledger.ownership != expectedOwnership) = true := by simp [hMismatch]
  simp [h1, h2, h3, h4]

theorem formatSnapshotOwnershipMismatch_humanOnly_hint
    (expectedOwnership persistedOwnership : RepoOwnership)
    (hExp : expectedOwnership.humanOnlyGovernance = true)
    (hPer : persistedOwnership.humanOnlyGovernance = false) :
    formatSnapshotOwnershipMismatch expectedOwnership persistedOwnership =
      s!"snapshot ownership does not match expected repository ownership: expected {formatOwnershipDiagnosticSummary expectedOwnership}; persisted {formatOwnershipDiagnosticSummary persistedOwnership}" ++
        " (omit --human-only unless this repository uses human-only governance)" := by
  unfold formatSnapshotOwnershipMismatch
  simp [hExp, hPer]

theorem formatSnapshotOwnershipMismatch_no_spurious_hint
    (expectedOwnership persistedOwnership : RepoOwnership)
    (hNoHint : expectedOwnership.humanOnlyGovernance = false ∨ persistedOwnership.humanOnlyGovernance = true) :
    formatSnapshotOwnershipMismatch expectedOwnership persistedOwnership =
      s!"snapshot ownership does not match expected repository ownership: expected {formatOwnershipDiagnosticSummary expectedOwnership}; persisted {formatOwnershipDiagnosticSummary persistedOwnership}" := by
  unfold formatSnapshotOwnershipMismatch
  rcases hNoHint with hExp | hPer
  · simp [hExp]
  · simp [hPer]

private theorem eraseDups_pair_length_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    ([a, b].eraseDups.length != [a, b].length) = false := by
  have hNe : (b == a) = false := beq_false_of_ne (Ne.symm h)
  unfold List.eraseDups List.eraseDupsBy
  simp [List.eraseDupsBy.loop, hNe]

private theorem occurrenceKey_singleton_ne_of_ne {a b : ChangeId} (h : a ≠ b) :
    OccurrenceKey.singleton a ≠ OccurrenceKey.singleton b := by
  intro hEq
  have hCh := congrArg OccurrenceKey.changes hEq
  rw [OccurrenceKey.singleton_changes, OccurrenceKey.singleton_changes] at hCh
  exact h (congrArg NonEmptyList.head hCh)

private theorem find?_some_of_any {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.any p = true → ∃ x, xs.find? p = some x
  | [], h => by simp at h
  | x :: xs, h => by
    cases hpx : p x with
    | true => exact ⟨x, by simp [List.find?, hpx]⟩
    | false =>
      simp only [List.any_cons, hpx, Bool.false_or] at h
      obtain ⟨y, hy⟩ := find?_some_of_any h
      exact ⟨y, by simp [List.find?, hpx, hy]⟩

private theorem allExcept_error_of_mem {α ε : Type} {f : α → Except ε Unit} {x : α} {e : ε}
    (hx : f x = .error e) : ∀ {xs : List α}, x ∈ xs → ∃ err, allExcept f xs = .error err
  | [], h => by cases h
  | y :: rest, h => by
    simp only [allExcept]
    cases h with
    | head => rw [hx]; exact ⟨e, rfl⟩
    | tail _ hTail =>
      cases hfy : f y with
      | error err => exact ⟨err, rfl⟩
      | ok _ => exact allExcept_error_of_mem hx hTail

private theorem allExcept_ne_ok_of_mem {α ε : Type} {f : α → Except ε Unit} {xs : List α}
    (hOk : allExcept f xs = .ok ()) {x : α} (hMem : x ∈ xs) {e : ε} (hx : f x = .error e) : False := by
  obtain ⟨_, hErr⟩ := allExcept_error_of_mem hx hMem
  rw [hErr] at hOk
  cases hOk

private theorem nonEmptyList_contains_of_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : NonEmptyList α} {a : α} (h : a ∈ xs.toList) : xs.contains a = true := by
  cases xs with
  | mk hd tl =>
    simp only [NonEmptyList.toList, List.mem_cons] at h
    unfold NonEmptyList.contains
    rcases h with rfl | hTl
    · simp
    · simp [hTl]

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
                totalFixReworkRounds := 0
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
  have hOccPairNodup : ([occ1, occ2].eraseDups.length != [occ1, occ2].length) = false :=
    eraseDups_pair_length_eq (occurrenceKey_singleton_ne_of_ne hCh1NeCh2)
  have hAliceInAcc :
      ((eliminationAuthorsForSourceInSnapshot snap snap.state.ledger src (some sm1Rec) ++
        defectsAuthorsForSource snap snap.state.ledger src (fun d =>
          match d.systemicClosure with
          | some (.ownerAcceptedRisk _ acc _) => acc.actor == aliceCoord.actor
          | _ => false)).eraseDups).contains alice = true := by
    apply List.contains_iff_mem.mpr
    rw [List.mem_eraseDups]
    apply List.mem_append.mpr
    apply Or.inl
    unfold eliminationAuthorsForSourceInSnapshot
    rw [List.mem_eraseDups]
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨occ1, List.mem_cons_self .., ?_⟩
    unfold lookupLedgerAuthors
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
    have hOcc1Seen :
        validateOccurrenceInLedgerAuthors snap.state.ledger occ1 "sm1.seenOccurrences" = .ok () := by
      unfold validateOccurrenceInLedgerAuthors
      rw [OccurrenceKey.singleton_changes]
      simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, snap]
    have hOcc2Seen :
        validateOccurrenceInLedgerAuthors snap.state.ledger occ2 "sm1.seenOccurrences" = .ok () := by
      unfold validateOccurrenceInLedgerAuthors
      rw [OccurrenceKey.singleton_changes]
      simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, snap]
    have hSeenAll :
        allExcept (fun occ => validateOccurrenceInLedgerAuthors snap.state.ledger occ "sm1.seenOccurrences")
          sm1Rec.seenOccurrences.toList = .ok () := by
      have hList : sm1Rec.seenOccurrences.toList = [occ1, occ2] := rfl
      rw [hList]
      simp only [allExcept, hOcc1Seen, hOcc2Seen]
    have hSeenList : sm1Rec.seenOccurrences.toList = [occ1, occ2] := rfl
    simp only [hRepoEq, Bool.false_eq_true, ↓reduceIte, hSeenList, hOccPairNodup]
    rw [show ([occ1, occ2] : List OccurrenceKey) = sm1Rec.seenOccurrences.toList from rfl, hSeenAll]
    change
      (match validateSnapshotAuthority ownership aliceCoord true
          ((eliminationAuthorsForSourceInSnapshot snap snap.state.ledger src (some sm1Rec) ++
            defectsAuthorsForSource snap snap.state.ledger src (fun d =>
              match d.systemicClosure with
              | some (.ownerAcceptedRisk _ acc _) => acc.actor == aliceCoord.actor
              | _ => false)).eraseDups)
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
    split
    · exact ⟨_, rfl⟩
    · rename_i hOk
      exact False.elim (allExcept_ne_ok_of_mem hOk hMem (by simp only [hOpen, Bool.not_false, ↓reduceIte]; rfl))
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
                totalFixReworkRounds := 0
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
    have hOcc1Seen :
        validateOccurrenceInLedgerAuthors snap.state.ledger occ1 "sm1.seenOccurrences" = .ok () := by
      unfold validateOccurrenceInLedgerAuthors
      rw [OccurrenceKey.singleton_changes]
      simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, snap]
    have hOcc2Seen :
        validateOccurrenceInLedgerAuthors snap.state.ledger occ2 "sm1.seenOccurrences" = .ok () := by
      unfold validateOccurrenceInLedgerAuthors
      rw [OccurrenceKey.singleton_changes]
      simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, snap]
    have hOccPairNodup : ([occ1, occ2].eraseDups.length != [occ1, occ2].length) = false :=
      eraseDups_pair_length_eq (occurrenceKey_singleton_ne_of_ne hCh1NeCh2)
    have hSeenAll :
        allExcept (fun occ => validateOccurrenceInLedgerAuthors snap.state.ledger occ "sm1.seenOccurrences")
          sm1Rec.seenOccurrences.toList = .ok () := by
      have hList : sm1Rec.seenOccurrences.toList = [occ1, occ2] := rfl
      rw [hList]
      simp only [allExcept, hOcc1Seen, hOcc2Seen]
    have hSeenList : sm1Rec.seenOccurrences.toList = [occ1, occ2] := rfl
    simp only [hRepoEq, hSeenList, hOccPairNodup, Bool.false_eq_true, ↓reduceIte]
    rw [show ([occ1, occ2] : List OccurrenceKey) = sm1Rec.seenOccurrences.toList from rfl, hSeenAll]
    simp only [sm1Rec, hWmSrcEq, hWmCntOk, Bool.false_eq_true, ↓reduceIte]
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
      rw [List.mem_eraseDups]
      apply List.mem_append.mpr
      apply Or.inl
      unfold eliminationAuthorsForSourceInSnapshot
      rw [List.mem_eraseDups]
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_flatMap.mpr
      refine ⟨occ1, List.mem_cons_self .., ?_⟩
      unfold lookupLedgerAuthors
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

theorem requiresClosedDefectsForPhase_covers_parked_publish_ci_cleanup
    (rs : NonEmptyList ParkingReason) (head : CommitSha) (pr : PullRequestRef)
    (prOpt : Option PullRequestRef) (ov : Bool) (reason : String) :
    requiresClosedDefectsForPhase (.parkedForOwner rs (.resumePublish head)) = true ∧
    requiresClosedDefectsForPhase (.parkedForOwner rs (.resumeCI head pr)) = true ∧
    requiresClosedDefectsForPhase (.parkedForOwner rs (.resumeCleanup (.cleanPass head prOpt))) = true ∧
    requiresClosedDefectsForPhase (.parkedForOwner rs (.resumeCleanup (.passedWithClosure head prOpt ov))) = true ∧
    requiresClosedDefectsForPhase (.parkedForOwner rs (.resumeCleanup (.aborted reason head))) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem validateSnapshotPhaseConsistency_rejects_parked_cleanPass_with_defects
    (ledger : RepoLedger) (br : BranchRunState) (rs : NonEmptyList ParkingReason)
    (head : CommitSha) (prOpt : Option PullRequestRef) (d : ChangeDefect) (sm1Rec : SM1Record)
    (hPhase : br.phase = .parkedForOwner rs (.resumeCleanup (.cleanPass head prOpt)))
    (hStagedEmpty : br.stagedClosures = [])
    (hDefects : br.defects = [d])
    (hClosed : d.isClosed = true)
    (hSm1 : ledger.sm1.find? (fun r => r.source == d.source) = some sm1Rec)
    (hNotDet : sm1Rec.state ≠ .defectDetected) :
    validateSnapshotPhaseConsistency ledger br false =
      .error (.invalidSnapshotState "cleanPass phase inconsistent with active defects/override in snapshot") := by
  have hDetFalse : (sm1Rec.state == .defectDetected) = false := beq_false_of_ne hNotDet
  unfold validateSnapshotPhaseConsistency
  simp only [hPhase, requiresClosedDefectsForPhase, hStagedEmpty, hDefects, allExcept,
    hClosed, hSm1, hDetFalse, List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, Bool.or_false, ↓reduceIte]

theorem validateSnapshotStagedProposal_rejects_nonOwner_for_owner_actions
    (snap : Snapshot) (ledger : RepoLedger) (br : BranchRunState)
    (brAllChanges : List ChangeRecord) (d : ChangeDefect)
    (checker : ActorId) (rat : NonVacuousRationale)
    (hDef : br.defects.find? (fun x => x.defectId == d.defectId) = some d) :
    let checkerRec : PersistedAuthorityRecord :=
      { repo := ledger.ownership.repo
        actor := checker
        principal := .independentChecker
        origin := .unattendedAutomation
        wasOwnerAuthority := false }
    let propExc : PersistedClosureProposal :=
      { defectId := d.defectId
        instanceAction := .requestScopedShippedException rat
        systemicAction := .keepStanding
        certifierRecord := checkerRec }
    let propRisk : PersistedClosureProposal :=
      { defectId := d.defectId
        instanceAction := .fixedBeforeLanding
        systemicAction := .requestOwnerAcceptedRisk rat
        certifierRecord := checkerRec }
    validateSnapshotStagedProposal snap ledger br brAllChanges propExc =
      .error (.persistedAuthorityInvalid "stagedClosures.certifierRecord: explicit owner provenance required") ∧
    validateSnapshotStagedProposal snap ledger br brAllChanges propRisk =
      .error (.persistedAuthorityInvalid "stagedClosures.certifierRecord: explicit owner provenance required") := by
  intro checkerRec propExc propRisk
  constructor
  · unfold validateSnapshotStagedProposal
    rw [hDef]
    unfold validateSnapshotAuthority
    simp only [propExc, checkerRec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    rfl
  · unfold validateSnapshotStagedProposal
    rw [hDef]
    unfold validateSnapshotAuthority
    simp only [propRisk, checkerRec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    rfl

private theorem validateOccurrenceInLedgerAuthors_rejects_missing
    (ledger : RepoLedger) (occ : OccurrenceKey) (context : String) (cid : ChangeId)
    (hMem : cid ∈ occ.changes.toList)
    (hMissing : ledger.changeAuthors.any (fun p => p.1 == cid) = false) :
    ∃ err, validateOccurrenceInLedgerAuthors ledger occ context = .error err := by
  unfold validateOccurrenceInLedgerAuthors
  have hFail :
      ∀ xs : List ChangeId, cid ∈ xs →
        ∃ err, allExcept
          (fun c =>
            if ledger.changeAuthors.any (fun p => p.1 == c) then .ok ()
            else .error (RehydrationError.invalidSnapshotState
              s!"{context}: missing ledger.changeAuthors entry for {c.value} in snapshot"))
          xs = .error err := by
    intro xs hIn
    induction xs with
    | nil => cases hIn
    | cons x rest ih =>
      simp only [allExcept]
      cases hIn with
      | head =>
        simp only [hMissing, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl⟩
      | tail _ hTail =>
        cases hCur : ledger.changeAuthors.any (fun p => p.1 == x) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
        | true =>
          simp only [↓reduceIte]
          exact ih hTail
  exact hFail occ.changes.toList hMem

theorem validateSnapshotDefect_rejects_missing_ledger_changeAuthors
    (ledger : RepoLedger) (extraChanges : List ChangeRecord)
    (d : ChangeDefect) (cid : ChangeId)
    (hRepo : d.source.repo = ledger.repo)
    (hSm1 : ledger.sm1.any (fun r => r.source == d.source) = true)
    (hMem : cid ∈ d.attributedChanges.changes.toList)
    (hMissing : ledger.changeAuthors.any (fun p => p.1 == cid) = false) :
    ∃ err, validateSnapshotDefect ledger extraChanges d = .error err := by
  obtain ⟨sm1Rec, hFind⟩ := find?_some_of_any hSm1
  unfold validateSnapshotDefect
  simp only [hRepo, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hFind]
  obtain ⟨err, hErr⟩ :=
    validateOccurrenceInLedgerAuthors_rejects_missing ledger d.attributedChanges
      "defect.attributedChanges" cid hMem hMissing
  rw [hErr]
  exact ⟨err, rfl⟩

theorem validateSnapshotSM1Record_rejects_missing_ledger_changeAuthors
    (snap : Snapshot) (ledger : RepoLedger) (r : SM1Record) (occ : OccurrenceKey) (cid : ChangeId)
    (hRepo : r.source.repo = ledger.repo)
    (hOcc : occ ∈ r.seenOccurrences.toList)
    (hCid : cid ∈ occ.changes.toList)
    (hMissing : ledger.changeAuthors.any (fun p => p.1 == cid) = false) :
    ∃ err, validateSnapshotSM1Record snap ledger r = .error err := by
  unfold validateSnapshotSM1Record
  simp only [hRepo, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hDup : (r.seenOccurrences.toList.eraseDups.length != r.seenOccurrences.toList.length) = true
  · simp only [hDup, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [hDup]
    have hOccErr :=
      validateOccurrenceInLedgerAuthors_rejects_missing ledger occ "sm1.seenOccurrences" cid hCid hMissing
    have hAllErr :
        ∀ occs : List OccurrenceKey, occ ∈ occs →
          ∃ err, allExcept (fun o => validateOccurrenceInLedgerAuthors ledger o "sm1.seenOccurrences") occs =
            .error err := by
      intro occs hIn
      induction occs with
      | nil => cases hIn
      | cons o rest ih =>
        simp only [allExcept]
        cases hIn with
        | head =>
          obtain ⟨err, hErr⟩ := hOccErr
          rw [hErr]
          exact ⟨err, rfl⟩
        | tail _ hTail =>
          cases hCur : validateOccurrenceInLedgerAuthors ledger o "sm1.seenOccurrences" with
          | error e => exact ⟨e, rfl⟩
          | ok _ => exact ih hTail
    obtain ⟨err, hErr⟩ := hAllErr r.seenOccurrences.toList hOcc
    rw [hErr]
    exact ⟨err, rfl⟩

theorem validateSnapshotBranchRun_rejects_afterVerifyUpstreamCommit_seen_author
    (repo : RepoId) (alice bob : ActorId) (ch1 ch2 : ChangeId)
    (cs2 : ChangeSetId) (run2 : RunId) (br2 : BranchRef)
    (head2 landedSha : CommitSha) (intent2 : NonVacuousIntent)
    (hCh1NeCh2 : ch1 ≠ ch2) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let occ1 := OccurrenceKey.singleton ch1
    let aliceHuman : PersistedAuthorityRecord :=
      { repo := repo, actor := alice, principal := .humanOwner, origin := .explicitInteractive, wasOwnerAuthority := true }
    let sm1Rec : SM1Record :=
      { source := src
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let key : IdempotencyKey := IdempotencyKey.derive repo run2 5 .verifyUpstreamCommit
    let pend : PendingEffect :=
      { idempotencyKey := key
        command := .verifyUpstreamCommit run2 repo src landedSha head2 }
    let tgt : EffectResumeTarget :=
      .afterVerifyUpstreamCommit src (NonEmptyList.singleton .formalProof) landedSha aliceHuman none head2 []
    let brState : BranchRunState :=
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
        phase := .awaitingEffect pend tgt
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
    let ledger : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := [sm1Rec]
        changeAuthors := [(ch1, NonEmptyList.singleton alice), (ch2, NonEmptyList.singleton bob)]
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 1
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    let snap : Snapshot :=
      { schemaVersion := currentSchemaVersion
        repo := repo
        snapshotSeq := 5
        state := { ledger := ledger, seqNo := 5, lastTimestampMs := 500, branchRuns := [brState] } }
    validateSnapshotBranchRun snap ledger brState =
      .error (.persistedAuthorityInvalid
        "afterVerifyUpstreamCommit.certRec: authoring human owner cannot self-certify upstream elimination") := by
  intro ownership src occ1 aliceHuman sm1Rec key pend tgt brState ledger snap
  have hOcc1ContainsCh1 : occ1.contains ch1 = true := by
    unfold OccurrenceKey.contains
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.contains, NonEmptyList.singleton]
  have hCh2InAuthors :
      validateSnapshotChangeRecord ledger
        { changeId := ch2, repo := repo, intent := intent2, authorsAndFixers := NonEmptyList.singleton bob } = .ok () := by
    unfold validateSnapshotChangeRecord
    have hNe : (ch1 == ch2) = false := beq_false_of_ne hCh1NeCh2
    simp [ledger, hNe, NonEmptyList.toList, NonEmptyList.singleton, allExcept, NonEmptyList.contains]
  have hAliceOwner : ownership.hasOwner alice = true := by
    simp [ownership, RepoOwnership.hasOwner, NonEmptyList.contains]
  have hAliceInElim :
      (eliminationAuthorsForSourceInSnapshot snap ledger src).contains alice = true := by
    apply List.contains_iff_mem.mpr
    unfold eliminationAuthorsForSourceInSnapshot
    rw [List.mem_eraseDups]
    apply List.mem_append.mpr
    apply Or.inr
    have hFindSm1 : ledger.sm1.find? (fun r => r.source == src) = some sm1Rec := by
      simp [ledger, sm1Rec]
    rw [hFindSm1]
    apply List.mem_flatMap.mpr
    refine ⟨occ1, List.mem_cons_self .., ?_⟩
    unfold lookupLedgerAuthors
    rw [List.mem_eraseDups]
    apply List.mem_append.mpr
    apply Or.inl
    apply List.mem_flatMap.mpr
    refine ⟨(ch1, NonEmptyList.singleton alice), ?_, List.mem_cons_self ..⟩
    rw [List.mem_filter]
    exact ⟨List.mem_cons_self .., hOcc1ContainsCh1⟩
  have hAuthErr :
      validateSnapshotAuthority ledger.ownership aliceHuman false
        (eliminationAuthorsForSourceInSnapshot snap ledger src) true
        "afterVerifyUpstreamCommit.certRec" =
        .error (.persistedAuthorityInvalid
          "afterVerifyUpstreamCommit.certRec: authoring human owner cannot self-certify upstream elimination") := by
    have hOwnEq : ledger.ownership = ownership := rfl
    rw [hOwnEq]
    unfold validateSnapshotAuthority
    simp only [aliceHuman, ownership, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hAliceOwner, Bool.not_true, hAliceInElim, Bool.true_and]
    rfl
  have hRepoNe : (repo != ledger.repo) = false := by simp [ledger]
  have hSrcRepoNe : (src.repo != ledger.repo) = false := by simp [ledger, src]
  have hSeqOk : ¬ (5 > snap.state.seqNo) := Nat.lt_irrefl 5
  have hCh2One : ([ch2].eraseDups.length != [ch2].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hSm1Any : ledger.sm1.any (fun r => r.source == src) = true := by
    simp [ledger, sm1Rec]
  unfold validateSnapshotBranchRun
  simp only [brState, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.map_cons, List.map_nil, hCh2One, allExcept, hCh2InAuthors, pend, key, IdempotencyKey.derive,
    hRepoNe, hSrcRepoNe, bne_self_eq_false, hSeqOk, List.contains_nil, validatePendingEffectCommand,
    validatePendingEffectCompatibility, tgt, hSm1Any, Bool.not_true, Option.isSome_none, hAuthErr]

theorem validateSnapshotBranchRun_rejects_empty_changes
    (snap : Snapshot) (ledger : RepoLedger) (br : BranchRunState)
    (hEmpty : br.changes = []) :
    validateSnapshotBranchRun snap ledger br =
      .error (.invalidSnapshotState "branchRun must contain at least one ChangeRecord in snapshot") := by
  unfold validateSnapshotBranchRun
  simp [hEmpty]

theorem verifyOutput_rejects_inconclusive_control_chars
    (policy : TrustedPolicySnapshot) (headShaRaw : String) (sha : CommitSha)
    (hSha : CommitSha.parse headShaRaw = .ok sha) :
    decodeVerifyOutput policy
      { readable := true
        headSha := headShaRaw
        verdict := "inconclusive"
        inconclusiveReason := some ("bad" ++ String.ofList [Char.ofNat 0])
        claims := []
        findings := []
        unexpectedTestsDetected := false } =
      .error (.controlCharacters "verify.inconclusive_reason") := by
  unfold decodeVerifyOutput
  rw [hSha]
  rfl

theorem repoConfigYaml_rejects_fastPath_fields_when_off_or_omitted
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx
      (.content "verify:\n  no_surface_fast_path:\n    mode: off\n    allow_paths: 123\n") =
      .error (.schemaViolation "verify.no_surface_fast_path.allow_paths"
        "allow_paths is only valid when mode is 'exhaustive-deterministic'") ∧
    decodeRepoConfigYaml ctx
      (.content "verify:\n  no_surface_fast_path:\n    mode: off\n    require_reason: 456\n") =
      .error (.schemaViolation "verify.no_surface_fast_path.require_reason"
        "require_reason is only valid when mode is 'exhaustive-deterministic'") ∧
    decodeRepoConfigYaml ctx
      (.content "verify:\n  no_surface_fast_path:\n    allow_paths:\n      - \"docs/**\"\n") =
      .error (.schemaViolation "verify.no_surface_fast_path.allow_paths"
        "allow_paths is only valid when mode is 'exhaustive-deterministic'") ∧
    decodeYamlFastPathSection
      [("no_surface_fast_path", .map [("mode", .str "off"), ("allow_paths", .null), ("require_reason", .null)])] =
      .ok defaultNoSurfaceFastPath := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold decodeRepoConfigYaml
    simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold decodeRepoConfigYaml
    simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold decodeRepoConfigYaml
    simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem repoConfigYaml_rejects_duplicate_trimmed_heavy_steps
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx
      (.content "heavy_steps:\n  verify:\n    memory: 4GiB\n    limit: \"2\"\n  \" verify\":\n    memory: 4GiB\n    limit: \"2\"\n") =
      .error (.duplicateIdentifier "heavy_steps" "duplicate heavy step name after trimming") ∧
    decodeYamlHeavyStepsSection
      [("heavy_steps", .map
        [("verify", .map [("memory", .str "4GiB"), ("limit", .str "2")]),
         (" verify ", .map [("memory", .str "2GiB"), ("limit", .str "1")])])] =
      .error (.duplicateIdentifier "heavy_steps" "duplicate heavy step name after trimming") := by
  refine ⟨?_, rfl⟩
  unfold decodeRepoConfigYaml
  simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem repoConfigYaml_rejects_open_claims_report_and_string_require_reason
    (ctx : RepoConfigTrustContext) (hTrusted : ctx.fromTrustedDefaultBranch = true) :
    decodeRepoConfigYaml ctx (.content "verify:\n  open_claims: report\n") =
      .error (.schemaViolation "verify.open_claims" "unknown policy: report") ∧
    decodeRepoConfigYaml ctx
      (.content "verify:\n  no_surface_fast_path:\n    mode: exhaustive-deterministic\n    allow_paths:\n      - \"docs/**\"\n    require_reason: \"docs only\"\n") =
      .error (.schemaViolation "verify.no_surface_fast_path.require_reason"
        "expected boolean true for 'verify.no_surface_fast_path.require_reason'") ∧
    decodeYamlFastPathSection
      [("no_surface_fast_path", .map
        [("mode", .str "exhaustive-deterministic"),
         ("allow_paths", .seq [.str "docs/**"]),
         ("require_reason", .bool true)])] =
      .ok { enabled := true, allowPaths := ["docs/**"], requireReason := true } := by
  refine ⟨?_, ?_, rfl⟩
  · unfold decodeRepoConfigYaml
    simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold decodeRepoConfigYaml
    simp only [hTrusted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem verifyOutput_rejects_noSurface_unexpectedTests_and_confirmedDefect
    (policy : TrustedPolicySnapshot) (headShaRaw : String) (sha : CommitSha)
    (cmd? : Option String) (to? : Option Nat)
    (hSha : CommitSha.parse headShaRaw = .ok sha)
    (hForbid : policy.testsAsEvidence = .forbid cmd? to?) :
    let confirmedRaw : RawGateFinding :=
      { findingId := "F1"
        runId := "run1"
        category := "confirmed-defect"
        description := "concrete defect in decoder"
        defectClass := some "unvalidated-boundary-input"
        scope := none
        attributedChanges := ["ch1"]
        rootCauses := [{ stage := "code", summary := "missing check" }]
        contentKey := "k1"
        repairIntroduced := false
        ruleFixTargetRepo := none
        flakeSource := ""
        carriesRiskAccept := false
        carriesClosure := false }
    decodeVerifyOutput policy
      { readable := true
        headSha := headShaRaw
        verdict := "no-surface"
        inconclusiveReason := none
        claims := []
        findings := []
        unexpectedTestsDetected := true } =
      .error (.verifyVerdictClaimMismatch
        "no-surface verdict refused when unexpected tests exist under tests_as_evidence: forbid") ∧
    decodeVerifyOutput policy
      { readable := true
        headSha := headShaRaw
        verdict := "go"
        inconclusiveReason := none
        claims :=
          [{ status := "machine-checked"
             live := false
             evidenceOrReason := "kernel checked proof"
             trackedBy := none
             trackedByBlobExistsAtHead := false }]
        findings := [confirmedRaw]
        unexpectedTestsDetected := false } =
      .error (.verifyVerdictClaimMismatch "confirmed-defect finding rejected under go verdict") ∧
    decodeVerifyOutput policy
      { readable := true
        headSha := headShaRaw
        verdict := "no-surface"
        inconclusiveReason := none
        claims := []
        findings := [confirmedRaw]
        unexpectedTestsDetected := false } =
      .error (.verifyVerdictClaimMismatch "confirmed-defect finding rejected under no-surface verdict") := by
  intro confirmedRaw
  have hFindOk : ∃ cf, decodeGateFinding policy.repo confirmedRaw = .ok (.confirmedDefect cf) := by
    obtain ⟨fid, hFid, _⟩ := FindingId.parse_ok_of_valid "F1" (by decide)
    obtain ⟨rid, hRid, _⟩ := RunId.parse_ok_of_valid "run1" (by decide)
    obtain ⟨cid, hCid, _⟩ := ChangeId.parse_ok_of_valid "ch1" (by decide)
    obtain ⟨rc, hRcOk, _, _⟩ := RootCause.construct_ok_of_valid .code "missing check" (by decide)
    have hRcEntry : decodeRootCauseEntry { stage := "code", summary := "missing check" } = .ok rc := by
      unfold decodeRootCauseEntry
      exact hRcOk
    unfold decodeGateFinding
    simp only [confirmedRaw, hFid, hRid, hCid, hRcEntry, mapExcept, DefectClass.parse,
      decodeFreshFindingSource, DefectSource.construct, NonEmptyList.ofList?, asciiLower, trimStr,
      hasForbiddenControl]
    exact ⟨_, rfl⟩
  obtain ⟨cf, hCf⟩ := hFindOk
  refine ⟨?_, ?_, ?_⟩
  · unfold decodeVerifyOutput
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSha, mapExcept, hForbid]
    rfl
  · unfold decodeVerifyOutput
    have hClaim :
        decodeVerifyClaim
          { status := "machine-checked"
            live := false
            evidenceOrReason := "kernel checked proof"
            trackedBy := none
            trackedByBlobExistsAtHead := false } =
        .ok (.machineChecked "kernel checked proof") := rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSha, mapExcept, hClaim, hCf]
    rfl
  · unfold decodeVerifyOutput
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSha, mapExcept, hCf]
    rfl

theorem gateFinding_rejects_cross_variant_fields (repo : RepoId) :
    let base : RawGateFinding :=
      { findingId := "F1"
        runId := "run1"
        category := "confirmed-defect"
        description := "valid description text"
        defectClass := none
        scope := none
        attributedChanges := []
        rootCauses := []
        contentKey := ""
        repairIntroduced := false
        ruleFixTargetRepo := none
        flakeSource := ""
        carriesRiskAccept := false
        carriesClosure := false }
    decodeGateFinding repo { base with ruleFixTargetRepo := some "org/rules" } =
      .error (.schemaViolation "finding.confirmed_defect"
        "confirmed defect cannot carry risk acceptance, closure, rule_fix_target_repo, or flake_source") ∧
    decodeGateFinding repo { base with flakeSource := "ci-runner" } =
      .error (.schemaViolation "finding.confirmed_defect"
        "confirmed defect cannot carry risk acceptance, closure, rule_fix_target_repo, or flake_source") ∧
    decodeGateFinding repo { base with carriesRiskAccept := true } =
      .error (.schemaViolation "finding.confirmed_defect"
        "confirmed defect cannot carry risk acceptance, closure, rule_fix_target_repo, or flake_source") ∧
    decodeGateFinding repo { base with carriesClosure := true } =
      .error (.schemaViolation "finding.confirmed_defect"
        "confirmed defect cannot carry risk acceptance, closure, rule_fix_target_repo, or flake_source") ∧
    decodeGateFinding repo { base with category := "refuted-false-positive", attributedChanges := ["ch1"] } =
      .error (.schemaViolation "finding.refuted_false_positive"
        "false positive cannot carry target-code risk acceptance, defect metadata, or flake fields") ∧
    decodeGateFinding repo { base with category := "refuted-false-positive", contentKey := "k1" } =
      .error (.schemaViolation "finding.refuted_false_positive"
        "false positive cannot carry target-code risk acceptance, defect metadata, or flake fields") ∧
    decodeGateFinding repo { base with category := "non-blocking-observation", contentKey := "k1" } =
      .error (.schemaViolation "finding.non_blocking_observation"
        "non-blocking observation carries zero defect risk; accepted risks must be confirmed-defect") ∧
    decodeGateFinding repo { base with category := "infrastructure-flake", attributedChanges := ["ch1"], flakeSource := "ci" } =
      .error (.schemaViolation "finding.infrastructure_flake"
        "infrastructure flake cannot carry defect source or closure") ∧
    decodeGateFinding repo { base with category := "infrastructure-flake", contentKey := "k1", flakeSource := "ci" } =
      .error (.schemaViolation "finding.infrastructure_flake"
        "infrastructure flake cannot carry defect source or closure") := by
  intro base
  obtain ⟨fid, hFid, _⟩ := FindingId.parse_ok_of_valid "F1" (by decide)
  obtain ⟨rid, hRid, _⟩ := RunId.parse_ok_of_valid "run1" (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold decodeGateFinding; simp only [base, hFid, hRid]; rfl)

theorem validateSnapshotSM1Record_rejects_coordinator_on_seen_only_record
    (repo : RepoId) (alice bob : ActorId) (ch1 : ChangeId) (rat : NonVacuousRationale) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let occ1 := OccurrenceKey.singleton ch1
    let aliceCoord : PersistedAuthorityRecord :=
      { repo := repo, actor := alice, principal := .authorizedOwnerCoordinator, origin := .explicitInteractive, wasOwnerAuthority := true }
    let bobHuman : PersistedAuthorityRecord :=
      { repo := repo, actor := bob, principal := .humanOwner, origin := .explicitInteractive, wasOwnerAuthority := true }
    let ledger : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := []
        changeAuthors := [(ch1, NonEmptyList.singleton alice)]
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 1
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    let snap : Snapshot :=
      { schemaVersion := currentSchemaVersion
        repo := repo
        snapshotSeq := 1
        state := { ledger := ledger, seqNo := 1, lastTimestampMs := 100, branchRuns := [] } }
    let recAcc : SM1Record :=
      { source := src
        state := .ownerAcceptedRisk aliceCoord rat
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let recReopen : SM1Record :=
      { source := src
        state := .reopenedByOwner bobHuman aliceCoord rat
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let recWm : SM1Record :=
      { source := src
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := some { source := src, acknowledgedCount := 1, acknowledgedBy := aliceCoord, rationale := rat }
        churnThreshold := 3
        thresholdValid := by decide }
    validateSnapshotSM1Record snap ledger recAcc =
      .error (.persistedAuthorityInvalid "sm1.ownerAcceptedRisk.acceptedBy: coordinator author/fixer conflict") ∧
    validateSnapshotSM1Record snap ledger recReopen =
      .error (.persistedAuthorityInvalid "sm1.reopenedByOwner.reopenedBy: coordinator author/fixer conflict") ∧
    validateSnapshotSM1Record snap ledger recWm =
      .error (.persistedAuthorityInvalid "sm1.watermark.acknowledgedBy: coordinator author/fixer conflict") := by
  intro ownership src occ1 aliceCoord bobHuman ledger snap recAcc recReopen recWm
  have hOcc1ContainsCh1 : occ1.contains ch1 = true := by
    unfold OccurrenceKey.contains
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.contains, NonEmptyList.singleton]
  have hOcc1Seen :
      validateOccurrenceInLedgerAuthors ledger occ1 "sm1.seenOccurrences" = .ok () := by
    unfold validateOccurrenceInLedgerAuthors
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, ledger]
  have hSingleNodup : ([occ1].eraseDups.length != [occ1].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hAliceOwner : ownership.hasOwner alice = true := by
    simp [ownership, RepoOwnership.hasOwner, NonEmptyList.contains]
  have hBobOwner : ownership.hasOwner bob = true := by
    simp [ownership, RepoOwnership.hasOwner, NonEmptyList.contains]
  have hAliceInSource :
      ∀ r : SM1Record, r.seenOccurrences = NonEmptyList.singleton occ1 →
        (eliminationAuthorsForSourceInSnapshot snap ledger r.source (some r)).contains alice = true := by
    intro r hSeen
    apply List.contains_iff_mem.mpr
    unfold eliminationAuthorsForSourceInSnapshot
    rw [List.mem_eraseDups]
    apply List.mem_append.mpr
    apply Or.inr
    dsimp only
    rw [hSeen]
    apply List.mem_flatMap.mpr
    refine ⟨occ1, List.mem_cons_self .., ?_⟩
    unfold lookupLedgerAuthors
    rw [List.mem_eraseDups]
    apply List.mem_append.mpr
    apply Or.inl
    apply List.mem_flatMap.mpr
    refine ⟨(ch1, NonEmptyList.singleton alice), ?_, List.mem_cons_self ..⟩
    rw [List.mem_filter]
    exact ⟨List.mem_cons_self .., hOcc1ContainsCh1⟩
  have hMemAppendErase :
      ∀ (a : ActorId) (xs ys : List ActorId), xs.contains a = true → (xs ++ ys).eraseDups.contains a = true := by
    intro a xs ys hIn
    apply List.contains_iff_mem.mpr
    rw [List.mem_eraseDups]
    exact List.mem_append.mpr (Or.inl (List.contains_iff_mem.mp hIn))
  have hOwnEq : ledger.ownership = ownership := rfl
  have hSrcRepo : (src.repo != ledger.repo) = false := by simp [ledger, src]
  refine ⟨?_, ?_, ?_⟩
  · unfold validateSnapshotSM1Record
    have hSeen : recAcc.seenOccurrences.toList = [occ1] := rfl
    have hState : recAcc.state = .ownerAcceptedRisk aliceCoord rat := rfl
    have hSrc : recAcc.source = src := rfl
    dsimp only
    simp only [hSrc, hSrcRepo, Bool.false_eq_true, ↓reduceIte, hSeen, hSingleNodup, allExcept,
      hOcc1Seen, hState, hOwnEq]
    unfold validateSnapshotAuthority
    simp only [aliceCoord, ownership, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hAliceOwner, Bool.not_true]
    rw [ite_eq_left (hMemAppendErase alice _ _ (hAliceInSource recAcc rfl))]
    rfl
  · unfold validateSnapshotSM1Record
    have hSeen : recReopen.seenOccurrences.toList = [occ1] := rfl
    have hState : recReopen.state = .reopenedByOwner bobHuman aliceCoord rat := rfl
    have hSrc : recReopen.source = src := rfl
    dsimp only
    simp only [hSrc, hSrcRepo, Bool.false_eq_true, ↓reduceIte, hSeen, hSingleNodup, allExcept,
      hOcc1Seen, hState, hOwnEq]
    unfold validateSnapshotAuthority
    simp only [bobHuman, aliceCoord, ownership, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hBobOwner, hAliceOwner, Bool.not_true, Bool.false_and]
    rw [ite_eq_left (hMemAppendErase alice _ _ (hAliceInSource recReopen rfl))]
    rfl
  · unfold validateSnapshotSM1Record
    have hSeen : recWm.seenOccurrences.toList = [occ1] := rfl
    have hState : recWm.state = .defectDetected := rfl
    have hSrc : recWm.source = src := rfl
    have hWmField : recWm.watermark =
        some { source := src, acknowledgedCount := 1, acknowledgedBy := aliceCoord, rationale := rat } := rfl
    have hWmCnt : ¬ (1 > recWm.totalDistinctOccurrences) := by
      simp [recWm, SM1Record.totalDistinctOccurrences, NonEmptyList.length]
    dsimp only
    simp only [hSrc, hSrcRepo, Bool.false_eq_true, ↓reduceIte, hSeen, hSingleNodup, allExcept,
      hOcc1Seen, hState, hWmField, bne_self_eq_false, hWmCnt, hOwnEq]
    unfold validateSnapshotAuthority
    simp only [aliceCoord, ownership, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hAliceOwner, Bool.not_true]
    split
    · rfl
    · rename_i hNot
      exact absurd (hMemAppendErase alice _ _ (hAliceInSource recWm rfl)) hNot

theorem validateSnapshotStagedProposal_rejects_fixer_self_cert_and_nonOwner_churnAck
    (snap : Snapshot) (ledger : RepoLedger) (br : BranchRunState)
    (brAllChanges : List ChangeRecord) (d : ChangeDefect)
    (fx : ActorId) (rat : NonVacuousRationale)
    (hDef : br.defects.find? (fun x => x.defectId == d.defectId) = some d) :
    let checkerRec : PersistedAuthorityRecord :=
      { repo := ledger.ownership.repo
        actor := fx
        principal := .independentChecker
        origin := .unattendedAutomation
        wasOwnerAuthority := false }
    let propFixerSelf : PersistedClosureProposal :=
      { defectId := d.defectId
        instanceAction := .fixedBeforeLanding
        systemicAction := .keepStanding
        certifierRecord := checkerRec
        fixerActor := some fx
        churnAck := none }
    let propChurnAck : PersistedClosureProposal :=
      { defectId := d.defectId
        instanceAction := .fixedBeforeLanding
        systemicAction := .keepStanding
        certifierRecord := checkerRec
        fixerActor := none
        churnAck := some rat }
    validateSnapshotStagedProposal snap ledger br brAllChanges propFixerSelf =
      .error (.persistedAuthorityInvalid "stagedClosures.certifierRecord: checker author/fixer conflict") ∧
    validateSnapshotStagedProposal snap ledger br brAllChanges propChurnAck =
      .error (.persistedAuthorityInvalid "stagedClosures.certifierRecord: explicit owner provenance required") := by
  intro checkerRec propFixerSelf propChurnAck
  constructor
  · unfold validateSnapshotStagedProposal
    rw [hDef]
    have hContainsFx :
        (fx :: lookupLedgerAuthors ledger d.attributedChanges brAllChanges).eraseDups.contains fx = true := by
      apply List.contains_iff_mem.mpr
      rw [List.mem_eraseDups]
      exact List.mem_cons_self ..
    unfold validateSnapshotAuthority
    simp only [propFixerSelf, checkerRec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, Option.isSome_none, hContainsFx]
    rfl
  · unfold validateSnapshotStagedProposal
    rw [hDef]
    unfold validateSnapshotAuthority
    simp only [propChurnAck, checkerRec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, Option.isSome_some]
    rfl

theorem validateSnapshotDefect_rejects_scopedShippedException_attrChanges_gaps
    (repo : RepoId) (alice bob : ActorId) (ch1 ch2 : ChangeId)
    (def1 : DefectId) (head1 : CommitSha) (rat : NonVacuousRationale) (rc : RootCause)
    (hCh1NeCh2 : ch1 ≠ ch2) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let occ1 := OccurrenceKey.singleton ch1
    let occ12 := OccurrenceKey.normalize ⟨ch1, [ch2]⟩
    let aliceCoord : PersistedAuthorityRecord :=
      { repo := repo, actor := alice, principal := .authorizedOwnerCoordinator, origin := .explicitInteractive, wasOwnerAuthority := true }
    let sm1Rec : SM1Record :=
      { source := src
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let d : ChangeDefect :=
      { defectId := def1
        source := src
        attributedChanges := occ1
        rootCauses := NonEmptyList.singleton rc
        contentKey := "k1"
        description := "defect on ch1"
        repairIntroduced := false
        detectedAtHead := head1
        instanceClosure := some (.scopedShippedException repo aliceCoord rat occ12)
        systemicClosure := none }
    let ledgerMissing : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := [sm1Rec]
        changeAuthors := [(ch1, NonEmptyList.singleton bob)]
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 1
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    let ledgerConflict : RepoLedger :=
      { ledgerMissing with
        changeAuthors := [(ch1, NonEmptyList.singleton bob), (ch2, NonEmptyList.singleton alice)] }
    (∃ err, validateSnapshotDefect ledgerMissing [] d = .error err) ∧
    validateSnapshotDefect ledgerConflict [] d =
      .error (.persistedAuthorityInvalid "scopedShippedException.approvedBy: coordinator author/fixer conflict") := by
  intro ownership src occ1 occ12 aliceCoord sm1Rec d ledgerMissing ledgerConflict
  have hCh1InOcc12 : occ12.contains ch1 = true :=
    nonEmptyList_contains_of_mem
      ((OccurrenceKey.normalize_mem_iff ⟨ch1, [ch2]⟩ ch1).mpr (List.mem_cons_self ..))
  have hCh2InOcc12 : occ12.contains ch2 = true :=
    nonEmptyList_contains_of_mem
      ((OccurrenceKey.normalize_mem_iff ⟨ch1, [ch2]⟩ ch2).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hCovers : occ1.changes.all (fun c => occ12.contains c) = true := by
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.all, NonEmptyList.singleton, hCh1InOcc12]
  have hCh2MemList : ch2 ∈ occ12.changes.toList :=
    (OccurrenceKey.normalize_mem_iff ⟨ch1, [ch2]⟩ ch2).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  constructor
  · unfold validateSnapshotDefect
    have hOcc1Ok : validateOccurrenceInLedgerAuthors ledgerMissing occ1 "defect.attributedChanges" = .ok () := by
      unfold validateOccurrenceInLedgerAuthors
      rw [OccurrenceKey.singleton_changes]
      simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, ledgerMissing]
    have hCh2Missing : ledgerMissing.changeAuthors.any (fun p => p.1 == ch2) = false := by
      have hNe : (ch1 == ch2) = false := beq_false_of_ne hCh1NeCh2
      simp [ledgerMissing, hNe]
    obtain ⟨err, hErr⟩ :=
      validateOccurrenceInLedgerAuthors_rejects_missing ledgerMissing occ12
        "scopedShippedException.attributedChanges" ch2 hCh2MemList hCh2Missing
    simp only [d, ledgerMissing, src, sm1Rec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.find?, beq_self_eq_true, hOcc1Ok, hCovers, Bool.not_true, hErr]
    exact ⟨err, rfl⟩
  · unfold validateSnapshotDefect
    have hOcc1Ok : validateOccurrenceInLedgerAuthors ledgerConflict occ1 "defect.attributedChanges" = .ok () := by
      unfold validateOccurrenceInLedgerAuthors
      rw [OccurrenceKey.singleton_changes]
      simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, ledgerConflict]
    have hOcc12Ok :
        validateOccurrenceInLedgerAuthors ledgerConflict occ12 "scopedShippedException.attributedChanges" = .ok () := by
      unfold validateOccurrenceInLedgerAuthors
      have hAll : ∀ xs : List ChangeId, (∀ c ∈ xs, c = ch1 ∨ c = ch2) →
          allExcept (fun cid =>
            if ledgerConflict.changeAuthors.any (fun p => p.1 == cid) then .ok ()
            else .error (RehydrationError.invalidSnapshotState
              s!"scopedShippedException.attributedChanges: missing ledger.changeAuthors entry for {cid.value} in snapshot"))
            xs = .ok () := by
        intro xs hSub
        induction xs with
        | nil => rfl
        | cons x rest ih =>
          simp only [allExcept]
          have hAny : ledgerConflict.changeAuthors.any (fun p => p.1 == x) = true := by
            rcases hSub x (List.mem_cons_self ..) with rfl | rfl <;>
              simp [ledgerConflict]
          simp only [hAny, ↓reduceIte]
          exact ih (fun c hc => hSub c (List.mem_cons_of_mem _ hc))
      apply hAll
      intro c hc
      have hIn := (OccurrenceKey.normalize_mem_iff ⟨ch1, [ch2]⟩ c).mp hc
      simp only [NonEmptyList.toList, List.mem_cons, List.not_mem_nil, or_false] at hIn
      exact hIn
    have hAliceOwner : ownership.hasOwner alice = true := by
      simp [ownership, RepoOwnership.hasOwner, NonEmptyList.contains]
    have hAliceInExc :
        ((lookupLedgerAuthors ledgerConflict occ1 [] ++
          lookupLedgerAuthors ledgerConflict occ12 []).eraseDups).contains alice = true := by
      apply List.contains_iff_mem.mpr
      rw [List.mem_eraseDups]
      apply List.mem_append.mpr
      apply Or.inr
      unfold lookupLedgerAuthors
      rw [List.mem_eraseDups]
      apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_flatMap.mpr
      refine ⟨(ch2, NonEmptyList.singleton alice), ?_, List.mem_cons_self ..⟩
      rw [List.mem_filter]
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), hCh2InOcc12⟩
    have hSrcRepo : (d.source.repo != repo) = false := by simp [d, src]
    have hFindSm1 : ledgerConflict.sm1.find? (fun r => r.source == d.source) = some sm1Rec := by
      simp [ledgerConflict, ledgerMissing, d, sm1Rec]
    have hAttr : d.attributedChanges = occ1 := rfl
    have hInst : d.instanceClosure = some (.scopedShippedException repo aliceCoord rat occ12) := rfl
    have hLedRepo : ledgerConflict.repo = repo := rfl
    have hLedOwn : ledgerConflict.ownership = ownership := rfl
    simp only [hLedRepo, hSrcRepo, Bool.false_eq_true, ↓reduceIte, hFindSm1, hAttr, hOcc1Ok, hInst,
      bne_self_eq_false, hCovers, Bool.not_true, hOcc12Ok, hLedOwn]
    unfold validateSnapshotAuthority
    simp only [aliceCoord, ownership, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hAliceOwner, Bool.not_true, hAliceInExc]
    rfl

theorem validateSnapshot_rejects_deferredExpired_and_gateEscape_missing_authors
    (repo : RepoId) (alice : ActorId) (ch1 ch2 : ChangeId)
    (cs1 : ChangeSetId) (escId : DefectId)
    (hCh1NeCh2 : ch1 ≠ ch2) :
    let ownership : RepoOwnership := ⟨repo, NonEmptyList.singleton alice, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let occ1 := OccurrenceKey.singleton ch1
    let occ2 := OccurrenceKey.singleton ch2
    let ledger : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := []
        changeAuthors := [(ch1, NonEmptyList.singleton alice)]
        ejectedDefects := []
        passedChangeSets := [cs1]
        gateEscapes := []
        totalPassedChangeSets := 1
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 1
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    let snap : Snapshot :=
      { schemaVersion := currentSchemaVersion
        repo := repo
        snapshotSeq := 2
        state := { ledger := ledger, seqNo := 2, lastTimestampMs := 200, branchRuns := [] } }
    let recRec : SM1Record :=
      { source := src
        state := .deferredExpired (NonEmptyList.singleton .proportionality) (.recurrenceOnDistinctChange occ2)
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let recRep : SM1Record :=
      { recRec with
        state := .deferredExpired (NonEmptyList.singleton .proportionality) (.repairIntroducedDefect occ2) }
    let esc : GateEscape :=
      { escapeId := escId
        repo := repo
        originChangeSetId := cs1
        attributedChanges := occ2
        source := src
        description := "escaped defect" }
    (∃ err, validateSnapshotSM1Record snap ledger recRec = .error err) ∧
    (∃ err, validateSnapshotSM1Record snap ledger recRep = .error err) ∧
    (∃ err, validateSnapshotGateEscape ledger esc = .error err) := by
  intro ownership src occ1 occ2 ledger snap recRec recRep esc
  have hOcc1Seen :
      validateOccurrenceInLedgerAuthors ledger occ1 "sm1.seenOccurrences" = .ok () := by
    unfold validateOccurrenceInLedgerAuthors
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, ledger]
  have hSingleNodup : ([occ1].eraseDups.length != [occ1].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hCh2Missing : ledger.changeAuthors.any (fun p => p.1 == ch2) = false := by
    have hNe : (ch1 == ch2) = false := beq_false_of_ne hCh1NeCh2
    simp [ledger, hNe]
  have hCh2InOcc2 : ch2 ∈ occ2.changes.toList := by
    rw [OccurrenceKey.singleton_changes]
    exact List.mem_cons_self ..
  refine ⟨?_, ?_, ?_⟩
  · unfold validateSnapshotSM1Record
    have hSeen : recRec.seenOccurrences.toList = [occ1] := rfl
    obtain ⟨err, hErr⟩ :=
      validateOccurrenceInLedgerAuthors_rejects_missing ledger occ2
        "sm1.deferredExpired.recurrenceOnDistinctChange" ch2 hCh2InOcc2 hCh2Missing
    simp only [recRec, ledger, src, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hSeen, hSingleNodup, allExcept, hOcc1Seen, hErr]
    exact ⟨err, rfl⟩
  · unfold validateSnapshotSM1Record
    have hSeen : recRep.seenOccurrences.toList = [occ1] := rfl
    obtain ⟨err, hErr⟩ :=
      validateOccurrenceInLedgerAuthors_rejects_missing ledger occ2
        "sm1.deferredExpired.repairIntroducedDefect" ch2 hCh2InOcc2 hCh2Missing
    simp only [recRep, recRec, ledger, src, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hSeen, hSingleNodup, allExcept, hOcc1Seen, hErr]
    exact ⟨err, rfl⟩
  · unfold validateSnapshotGateEscape
    obtain ⟨err, hErr⟩ :=
      validateOccurrenceInLedgerAuthors_rejects_missing ledger occ2
        "gateEscape.attributedChanges" ch2 hCh2InOcc2 hCh2Missing
    simp only [esc, ledger, src, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true, hErr]
    exact ⟨err, rfl⟩

theorem validateSnapshotSM1Record_rejects_dup_seen_and_deferredActive_irreversibility
    (repo : RepoId) (alice bob : ActorId) (ch1 ch2 : ChangeId)
    (hCh1NeCh2 : ch1 ≠ ch2) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let occ1 := OccurrenceKey.singleton ch1
    let occ2 := OccurrenceKey.singleton ch2
    let bobRec : PersistedAuthorityRecord :=
      { repo := repo, actor := bob, principal := .independentChecker, origin := .unattendedAutomation, wasOwnerAuthority := false }
    let ledger : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := []
        changeAuthors := [(ch1, NonEmptyList.singleton alice), (ch2, NonEmptyList.singleton alice)]
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 2
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    let snap : Snapshot :=
      { schemaVersion := currentSchemaVersion
        repo := repo
        snapshotSeq := 2
        state := { ledger := ledger, seqNo := 2, lastTimestampMs := 200, branchRuns := [] } }
    let recDup : SM1Record :=
      { source := src
        state := .defectDetected
        seenOccurrences := ⟨occ1, [occ1]⟩
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let recDefTwo : SM1Record :=
      { source := src
        state := .deferredActive (NonEmptyList.singleton .proportionality) bobRec occ1
        seenOccurrences := ⟨occ1, [occ2]⟩
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let recDefRep : SM1Record :=
      { source := src
        state := .deferredActive (NonEmptyList.singleton .proportionality) bobRec occ1
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 1
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    (∃ err, validateSnapshotSM1Record snap ledger recDup = .error err) ∧
    (∃ err, validateSnapshotSM1Record snap ledger recDefTwo = .error err) ∧
    (∃ err, validateSnapshotSM1Record snap ledger recDefRep = .error err) := by
  intro ownership src occ1 occ2 bobRec ledger snap recDup recDefTwo recDefRep
  have hOcc1Seen : validateOccurrenceInLedgerAuthors ledger occ1 "sm1.seenOccurrences" = .ok () := by
    unfold validateOccurrenceInLedgerAuthors
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, ledger]
  have hOcc2Seen : validateOccurrenceInLedgerAuthors ledger occ2 "sm1.seenOccurrences" = .ok () := by
    unfold validateOccurrenceInLedgerAuthors
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, ledger]
  have hSingleNodup : ([occ1].eraseDups.length != [occ1].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hPairNodup : ([occ1, occ2].eraseDups.length != [occ1, occ2].length) = false :=
    eraseDups_pair_length_eq (occurrenceKey_singleton_ne_of_ne hCh1NeCh2)
  refine ⟨?_, ?_, ?_⟩
  · unfold validateSnapshotSM1Record
    have hDup : ([occ1, occ1].eraseDups.length != [occ1, occ1].length) = true := by
      unfold List.eraseDups List.eraseDupsBy
      simp [List.eraseDupsBy.loop]
    have hSeen : recDup.seenOccurrences.toList = [occ1, occ1] := rfl
    simp only [recDup, ledger, src, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hSeen, hDup]
    exact ⟨_, rfl⟩
  · unfold validateSnapshotSM1Record
    have hSeen : recDefTwo.seenOccurrences.toList = [occ1, occ2] := rfl
    have hNe : ([occ1, occ2] != [occ1]) = true := by simp
    simp only [recDefTwo, ledger, src, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hSeen, hPairNodup, allExcept, hOcc1Seen, hOcc2Seen, hNe, Bool.true_or]
    exact ⟨_, rfl⟩
  · unfold validateSnapshotSM1Record
    have hSeen : recDefRep.seenOccurrences.toList = [occ1] := rfl
    simp only [recDefRep, ledger, src, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hSeen, hSingleNodup, allExcept, hOcc1Seen]
    exact ⟨_, rfl⟩

theorem validateSnapshot_rejects_closed_defect_with_defectDetected_sm1
    (repo : RepoId) (alice bob : ActorId) (ch1 : ChangeId) (def1 : DefectId)
    (head1 : CommitSha) (rat : NonVacuousRationale) (rc : RootCause)
    (br : BranchRunState) (hPhase : requiresClosedDefectsForPhase br.phase = true)
    (hStaged : br.stagedClosures = []) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let occ1 := OccurrenceKey.singleton ch1
    let aliceHuman : PersistedAuthorityRecord :=
      { repo := repo, actor := alice, principal := .humanOwner, origin := .explicitInteractive, wasOwnerAuthority := true }
    let sm1Rec : SM1Record :=
      { source := src
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let d : ChangeDefect :=
      { defectId := def1
        source := src
        attributedChanges := occ1
        rootCauses := NonEmptyList.singleton rc
        contentKey := "k1"
        description := "closed defect"
        repairIntroduced := false
        detectedAtHead := head1
        instanceClosure := some .fixedBeforeLanding
        systemicClosure := some (.ownerAcceptedRisk src aliceHuman rat) }
    let ledger : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := [sm1Rec]
        changeAuthors := [(ch1, NonEmptyList.singleton alice)]
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 1
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    (∃ err, validateSnapshotDefect ledger [] d = .error err) ∧
    (∃ err, validateSnapshotPhaseConsistency ledger { br with defects := [d] } false = .error err) := by
  intro ownership src occ1 aliceHuman sm1Rec d ledger
  have hOcc1Ok : validateOccurrenceInLedgerAuthors ledger occ1 "defect.attributedChanges" = .ok () := by
    unfold validateOccurrenceInLedgerAuthors
    rw [OccurrenceKey.singleton_changes]
    simp [NonEmptyList.toList, NonEmptyList.singleton, allExcept, ledger]
  constructor
  · unfold validateSnapshotDefect
    simp only [d, ledger, src, sm1Rec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.find?, beq_self_eq_true, hOcc1Ok, SystemicClosure.source]
    exact ⟨_, rfl⟩
  · unfold validateSnapshotPhaseConsistency
    simp only [hPhase, hStaged, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.isEmpty_nil, allExcept, d, ChangeDefect.isClosed, Option.isSome_some, Bool.and_self,
      ledger, sm1Rec, src, List.find?, beq_self_eq_true]
    exact ⟨_, rfl⟩

theorem validateSnapshotBranchRun_rejects_dup_or_overlapping_changeIds
    (snap : Snapshot) (ledger : RepoLedger) (br : BranchRunState)
    (ch1 ch2 : ChangeId) (intent1 intent2 : NonVacuousIntent) (alice : ActorId)
    (hPolicy : br.policy = none) :
    let cr1 : ChangeRecord := { changeId := ch1, repo := ledger.repo, intent := intent1, authorsAndFixers := NonEmptyList.singleton alice }
    let cr2 : ChangeRecord := { changeId := ch2, repo := ledger.repo, intent := intent2, authorsAndFixers := NonEmptyList.singleton alice }
    let brDupChanges : BranchRunState := { br with changes := [cr1, cr1], ejectedChanges := [] }
    let brDupEjected : BranchRunState := { br with changes := [cr1], ejectedChanges := [cr2, cr2] }
    let brOverlap : BranchRunState := { br with changes := [cr1], ejectedChanges := [cr1] }
    validateSnapshotBranchRun snap ledger brDupChanges =
      .error (.invalidSnapshotState
        "duplicate or overlapping changeId across branchRun changes and ejectedChanges in snapshot") ∧
    validateSnapshotBranchRun snap ledger brDupEjected =
      .error (.invalidSnapshotState
        "duplicate or overlapping changeId across branchRun changes and ejectedChanges in snapshot") ∧
    validateSnapshotBranchRun snap ledger brOverlap =
      .error (.invalidSnapshotState
        "duplicate or overlapping changeId across branchRun changes and ejectedChanges in snapshot") := by
  intro cr1 cr2 brDupChanges brDupEjected brOverlap
  have hDupPair : ∀ c : ChangeId, ([c, c].eraseDups.length != [c, c].length) = true := by
    intro c
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hDupTriple : ([ch1, ch2, ch2].eraseDups.length != [ch1, ch2, ch2].length) = true := by
    by_cases hEq : ch1 = ch2
    · subst hEq
      unfold List.eraseDups List.eraseDupsBy
      simp [List.eraseDupsBy.loop]
    · have hNe : (ch2 == ch1) = false := beq_false_of_ne (Ne.symm hEq)
      unfold List.eraseDups List.eraseDupsBy
      simp [List.eraseDupsBy.loop, hNe]
  refine ⟨?_, ?_, ?_⟩
  · unfold validateSnapshotBranchRun
    simp only [brDupChanges, hPolicy, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, List.map_cons, List.map_nil, cr1, hDupPair ch1]
  · unfold validateSnapshotBranchRun
    simp only [brDupEjected, hPolicy, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, cr1, cr2, hDupTriple]
  · unfold validateSnapshotBranchRun
    simp only [brOverlap, hPolicy, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, cr1, hDupPair ch1]

theorem validateSnapshotBranchRun_rejects_awaitingEffect_and_churnAck_invariants
    (repo otherRepo : RepoId) (alice bob : ActorId) (ch1 : ChangeId)
    (cs1 : ChangeSetId) (run1 run2 : RunId) (br1 : BranchRef)
    (head1 landedSha : CommitSha) (intent1 : NonVacuousIntent) (rat : NonVacuousRationale)
    (hRepoNe : otherRepo ≠ repo)
    (hRunNe : run2 ≠ run1) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let otherSrc : DefectSource := ⟨otherRepo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let occ1 := OccurrenceKey.singleton ch1
    let bobChecker : PersistedAuthorityRecord :=
      { repo := repo, actor := bob, principal := .independentChecker, origin := .unattendedAutomation, wasOwnerAuthority := false }
    let sm1Rec : SM1Record :=
      { source := src
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let ledger : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := [sm1Rec]
        changeAuthors := [(ch1, NonEmptyList.singleton alice)]
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 1
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    let ledgerNoSm1 : RepoLedger := { ledger with sm1 := [] }
    let baseBr : BranchRunState :=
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
        phase := .sweeping .review [] head1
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
    let snap : Snapshot :=
      { schemaVersion := currentSchemaVersion
        repo := repo
        snapshotSeq := 5
        state := { ledger := ledger, seqNo := 5, lastTimestampMs := 500, branchRuns := [] } }
    let okKey := IdempotencyKey.derive repo run1 5 .verifyUpstreamCommit
    let futureKey := IdempotencyKey.derive repo run1 6 .verifyUpstreamCommit
    let okCmd : EffectCommand := .verifyUpstreamCommit run1 repo src landedSha head1
    let badRunCmd : EffectCommand := .verifyUpstreamCommit run2 repo src landedSha head1
    let tgtChurn : EffectResumeTarget :=
      .afterVerifyUpstreamCommit src (NonEmptyList.singleton .formalProof) landedSha bobChecker (some rat) head1 []
    let tgtCross : EffectResumeTarget :=
      .afterVerifyUpstreamCommit otherSrc (NonEmptyList.singleton .formalProof) landedSha bobChecker none head1 []
    let tgtNoSm1 : EffectResumeTarget :=
      .afterVerifyUpstreamCommit src (NonEmptyList.singleton .formalProof) landedSha bobChecker none head1 []
    validateSnapshotBranchRun snap ledger
      { baseBr with phase := .awaitingEffect { idempotencyKey := futureKey, command := okCmd } .afterPolicyLoad } =
      .error (.nonMonotonicSequence 5 6) ∧
    validateSnapshotBranchRun snap ledger
      { baseBr with settledEffects := [okKey], phase := .awaitingEffect { idempotencyKey := okKey, command := okCmd } .afterPolicyLoad } =
      .error (.invalidSnapshotState "pendingEffect idempotencyKey already settled in snapshot") ∧
    validateSnapshotBranchRun snap ledger
      { baseBr with phase := .awaitingEffect { idempotencyKey := okKey, command := badRunCmd } .afterPolicyLoad } =
      .error (.invalidSnapshotState "pendingEffect command runId mismatch in snapshot") ∧
    validateSnapshotBranchRun snap ledger
      { baseBr with phase := .awaitingEffect { idempotencyKey := okKey, command := okCmd } tgtCross } =
      .error (.crossRepoEntry repo otherRepo) ∧
    validateSnapshotBranchRun snap ledgerNoSm1
      { baseBr with phase := .awaitingEffect { idempotencyKey := okKey, command := okCmd } tgtNoSm1 } =
      .error (.invalidSnapshotState s!"missing SM1 record for {src.render} in afterVerifyUpstreamCommit") ∧
    validateSnapshotBranchRun snap ledger
      { baseBr with phase := .awaitingEffect { idempotencyKey := okKey, command := okCmd } tgtChurn } =
      .error (.persistedAuthorityInvalid "afterVerifyUpstreamCommit.certRec: explicit owner provenance required") := by
  intro ownership src otherSrc occ1 bobChecker sm1Rec ledger ledgerNoSm1 baseBr snap
    okKey futureKey okCmd badRunCmd tgtChurn tgtCross tgtNoSm1
  have hCh1Single : ([ch1].eraseDups.length != [ch1].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hCh1Ok :
      validateSnapshotChangeRecord ledger
        { changeId := ch1, repo := repo, intent := intent1, authorsAndFixers := NonEmptyList.singleton alice } = .ok () := by
    unfold validateSnapshotChangeRecord
    simp [ledger, NonEmptyList.toList, NonEmptyList.singleton, allExcept, NonEmptyList.contains]
  have hCh1OkNoSm1 :
      validateSnapshotChangeRecord ledgerNoSm1
        { changeId := ch1, repo := repo, intent := intent1, authorsAndFixers := NonEmptyList.singleton alice } = .ok () := by
    unfold validateSnapshotChangeRecord
    simp [ledgerNoSm1, ledger, NonEmptyList.toList, NonEmptyList.singleton, allExcept, NonEmptyList.contains]
  have hBadRun : (run2 != run1) = true := bne_iff_ne.mpr hRunNe
  have hCrossRepo : (otherRepo != repo) = true := bne_iff_ne.mpr hRepoNe
  have hSm1Any : ledger.sm1.any (fun r => r.source == src) = true := by
    simp [ledger, sm1Rec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold validateSnapshotBranchRun
    simp only [baseBr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.map_cons, List.map_nil, hCh1Single, allExcept, hCh1Ok, futureKey, IdempotencyKey.derive,
      ledger, bne_self_eq_false, snap]
    rfl
  · unfold validateSnapshotBranchRun
    simp only [baseBr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.map_cons, List.map_nil, hCh1Single, allExcept, hCh1Ok, okKey, IdempotencyKey.derive,
      ledger, bne_self_eq_false, snap, Nat.lt_irrefl, List.contains_cons, beq_self_eq_true, Bool.true_or]
  · unfold validateSnapshotBranchRun
    simp only [baseBr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.map_cons, List.map_nil, hCh1Single, allExcept, hCh1Ok, okKey, IdempotencyKey.derive,
      ledger, bne_self_eq_false, snap, Nat.lt_irrefl, List.contains_nil,
      validatePendingEffectCommand, badRunCmd, src, hBadRun]
  · unfold validateSnapshotBranchRun
    simp only [baseBr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.map_cons, List.map_nil, hCh1Single, allExcept, hCh1Ok, okKey, IdempotencyKey.derive,
      ledger, bne_self_eq_false, snap, Nat.lt_irrefl, List.contains_nil,
      validatePendingEffectCommand, validatePendingEffectCompatibility, okCmd, src, tgtCross, otherSrc, hCrossRepo]
  · unfold validateSnapshotBranchRun
    simp only [baseBr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.map_cons, List.map_nil, hCh1Single, allExcept, hCh1OkNoSm1, okKey, IdempotencyKey.derive,
      ledgerNoSm1, ledger, bne_self_eq_false, snap, Nat.lt_irrefl, List.contains_nil,
      validatePendingEffectCommand, validatePendingEffectCompatibility, okCmd, src, tgtNoSm1, List.any_nil, Bool.not_false]
  · unfold validateSnapshotBranchRun
    simp only [baseBr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.map_cons, List.map_nil, hCh1Single, allExcept, hCh1Ok, okKey, IdempotencyKey.derive,
      ledger, bne_self_eq_false, snap, Nat.lt_irrefl, List.contains_nil,
      validatePendingEffectCommand, validatePendingEffectCompatibility, okCmd, src, tgtChurn, hSm1Any, Bool.not_true, Option.isSome_some]
    unfold validateSnapshotAuthority
    simp only [bobChecker, ownership, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem decodeYamlHeavyStepEntry_rejects_newline_in_limit :
    decodeYamlHeavyStepEntry
      ("verify",
        .map [("memory", .str "2GiB"), ("limit", .str "1\n2")]) =
      .error (.controlCharacters "heavy_steps.verify.limit") := by
  rfl

theorem decodeYamlHeavyStepEntry_preserves_limit_and_timeoutMs :
    decodeYamlHeavyStepEntry
      ("verify",
        .map [("memory", .str "4GiB"), ("limit", .str "bounded-lean-cap"), ("timeout", .str "2m")]) =
      .ok
        { stepName := "verify"
          estimatedMemMiB := 4096
          limit := some "bounded-lean-cap"
          timeoutMs := some 120000 } ∧
    decodeYamlHeavyStepEntry
      ("lint",
        .map [("memory", .str "1GiB"), ("limit", .str "bounded-lint")]) =
      .ok
        { stepName := "lint"
          estimatedMemMiB := 1024
          limit := some "bounded-lint"
          timeoutMs := none } ∧
    decodeYamlHeavyStepEntry
      ("verify",
        .map [("memory", .str "1GiB"), ("limit", .str "cap"), ("timeout", .str "999999h")]) =
      .error (.schemaViolation "heavy_steps.verify.timeout"
        s!"duration '999999h' exceeds maximum supported bound ({maxDurationMs}ms)") :=
  ⟨rfl, rfl, rfl⟩

theorem validatePendingEffectCompatibility_rejects_tag_target_mismatch
    (repo : RepoId) (run1 : RunId) (src : DefectSource) (landedSha head1 : CommitSha) :
    validatePendingEffectCompatibility
      .verifyUpstreamCommit
      (.verifyUpstreamCommit run1 repo src landedSha head1)
      .afterPolicyLoad =
      .error (.invalidSnapshotState "pendingEffect tag/command/target mismatch in snapshot (verify-upstream-commit)") := by
  rfl

theorem validatePersistedSnapshot_accepts_valid_snapshot
    (repo : RepoId) (alice : ActorId)
    (br1 : BranchRef) (run1 : RunId) (cs1 : ChangeSetId) (ch1 : ChangeId)
    (head1 : CommitSha) (intent1 : NonVacuousIntent) :
    let ownership : RepoOwnership :=
      { repo := repo
        owners := NonEmptyList.singleton alice
        humanOnlyGovernance := false }
    let key1 := IdempotencyKey.derive repo run1 1 .loadPolicy
    let cmd1 := EffectCommand.loadTrustedPolicy repo br1.defaultBranch
    let brState : BranchRunState :=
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
        custody := some (.userOwned head1)
        phase := .awaitingEffect { idempotencyKey := key1, command := cmd1 } .afterPolicyLoad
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
        stepStartedAtMs := 100
        roundStartedAtMs := 100
        lastActivityAtMs := 100 }
    let ledger : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := []
        changeAuthors := [(ch1, NonEmptyList.singleton alice)]
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 0
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    let snap : Snapshot :=
      { schemaVersion := currentSchemaVersion
        repo := repo
        snapshotSeq := 1
        state := { ledger := ledger, seqNo := 1, lastTimestampMs := 100, branchRuns := [brState] } }
    validatePersistedSnapshot ownership snap = .ok snap := by
  intro ownership key1 cmd1 brState ledger snap
  have hSingleStr : ([br1.branch].eraseDups.length != [br1.branch].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hSingleRun : ([run1].eraseDups.length != [run1].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hSingleCh : ([ch1].eraseDups.length != [ch1].length) = false := by
    unfold List.eraseDups List.eraseDupsBy
    simp [List.eraseDupsBy.loop]
  have hNilDef : (([] : List DefectId).eraseDups.length != ([] : List DefectId).length) = false := by
    rfl
  have hNilSrc : (([] : List DefectSource).eraseDups.length != ([] : List DefectSource).length) = false := by
    rfl
  have hChOk :
      validateSnapshotChangeRecord ledger
        { changeId := ch1, repo := repo, intent := intent1, authorsAndFixers := NonEmptyList.singleton alice } = .ok () := by
    unfold validateSnapshotChangeRecord
    simp [ledger, NonEmptyList.toList, NonEmptyList.singleton, allExcept, NonEmptyList.contains]
  have hBrOk : validateSnapshotBranchRun snap ledger brState = .ok () := by
    unfold validateSnapshotBranchRun
    simp only [brState, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.map_cons, List.map_nil, hSingleCh, allExcept, hChOk, key1, IdempotencyKey.derive,
      ledger, bne_self_eq_false, snap, Nat.lt_irrefl, List.contains_nil,
      validatePendingEffectCommand, cmd1, validatePendingEffectCompatibility,
      List.isEmpty_nil, hasBranchRunOverride, hasActiveShippedException, List.any_nil,
      Option.isSome_none, Bool.or_false, validateSnapshotCustody, validateSnapshotPhaseConsistency,
      requiresClosedDefectsForPhase]
    rfl
  unfold validatePersistedSnapshot
  simp only [snap, ledger, ownership, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil, brState, hSingleStr, hSingleRun, List.filter_cons,
    SM2Phase.isTerminal, Bool.not_false, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hSingleCh, hNilSrc, allExcept, hNilDef, hBrOk]

theorem validateSnapshotCustody_rejects_empty_or_control_worktreeId
    (h1 h2 : CommitSha) :
    validateSnapshotCustody (some (.pipelineOwned "" h1 h2 .clean)) =
      .error (.invalidSnapshotState "custody worktreeId must be non-empty without control characters in snapshot") ∧
    validateSnapshotCustody (some (.pushInProgress "   " h1 pendingArchiveRef false)) =
      .error (.invalidSnapshotState "custody worktreeId must be non-empty without control characters in snapshot") ∧
    validateSnapshotCustody (some (.strandedRecoverable "wt\n1" h1 pendingArchiveRef .diverged)) =
      .error (.invalidSnapshotState "custody worktreeId must be non-empty without control characters in snapshot") ∧
    validateSnapshotCustody (some (.strandedRecoverable "wt-real-42" h1 pendingArchiveRef .diverged)) = .ok () :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem validateSnapshotStagedProposal_rejects_case108_split_deferral_sibling_author
    (repo : RepoId) (alice bob : ActorId) (ch1 ch2 : ChangeId)
    (def1 : DefectId) (head1 : CommitSha) (rc : RootCause)
    (snap : Snapshot) (br : BranchRunState) (brAllChanges : List ChangeRecord) :
    let ownership : RepoOwnership := ⟨repo, ⟨alice, [bob]⟩, false⟩
    let src : DefectSource := ⟨repo, .classified .unvalidatedBoundaryInput .repoWide⟩
    let occ1 := OccurrenceKey.singleton ch1
    let occ12 := OccurrenceKey.normalize ⟨ch1, [ch2]⟩
    let bobChecker : PersistedAuthorityRecord :=
      { repo := repo
        actor := bob
        principal := .independentChecker
        origin := .unattendedAutomation
        wasOwnerAuthority := false }
    let sm1Rec : SM1Record :=
      { source := src
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ12
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    let ledger : RepoLedger :=
      { repo := repo
        ownership := ownership
        sm1 := [sm1Rec]
        changeAuthors := [(ch1, NonEmptyList.singleton alice), (ch2, NonEmptyList.singleton bob)]
        ejectedDefects := []
        passedChangeSets := []
        gateEscapes := []
        totalPassedChangeSets := 0
        pass1CleanChangeSets := 0
        totalConfirmedDefectsObserved := 1
        totalFixReworkRounds := 0
        totalRefutedFalsePositives := 0
        totalNonBlockingObservations := 0
        falsePositiveRuleTargets := [] }
    let d : ChangeDefect :=
      { defectId := def1
        source := src
        attributedChanges := occ1
        rootCauses := NonEmptyList.singleton rc
        contentKey := "k1"
        description := "split defect"
        repairIntroduced := false
        detectedAtHead := head1
        instanceClosure := none
        systemicClosure := none }
    let prop : PersistedClosureProposal :=
      { defectId := def1
        instanceAction := .fixedBeforeLanding
        systemicAction := .proposeDeferredWithinBounds (NonEmptyList.singleton .proportionality)
        certifierRecord := bobChecker }
    br.defects.find? (fun x => x.defectId == def1) = some d →
    validateSnapshotStagedProposal snap ledger br brAllChanges prop =
      .error (.persistedAuthorityInvalid "stagedClosures.certifierRecord: checker author/fixer conflict") := by
  intro ownership src occ1 occ12 bobChecker sm1Rec ledger d prop hDef
  have hCh2InOcc12 : occ12.contains ch2 = true :=
    nonEmptyList_contains_of_mem
      ((OccurrenceKey.normalize_mem_iff ⟨ch1, [ch2]⟩ ch2).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hBobInOcc12 : bob ∈ lookupLedgerAuthors ledger occ12 [] := by
    unfold lookupLedgerAuthors
    apply List.mem_eraseDups.mpr
    apply List.mem_append_left
    rw [List.mem_flatMap]
    refine ⟨(ch2, NonEmptyList.singleton bob), ?_, List.mem_cons_self ..⟩
    rw [List.mem_filter]
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), hCh2InOcc12⟩
  have hBobInElim : bob ∈ eliminationAuthorsForSourceInSnapshot snap ledger src := by
    unfold eliminationAuthorsForSourceInSnapshot
    simp only [ledger, sm1Rec, List.find?, beq_self_eq_true]
    apply List.mem_eraseDups.mpr
    apply List.mem_append_right
    rw [List.mem_flatMap]
    exact ⟨occ12, List.mem_cons_self .., hBobInOcc12⟩
  have hBobContains :
      ((eliminationAuthorsForSourceInSnapshot snap ledger src ++
        lookupLedgerAuthors ledger occ1 brAllChanges).eraseDups).contains bob = true :=
    List.contains_iff_mem.mpr (List.mem_eraseDups.mpr (List.mem_append_left _ hBobInElim))
  unfold validateSnapshotStagedProposal
  simp only [prop, hDef]
  unfold validateSnapshotAuthority
  simp only [d, bobChecker, ledger, ownership, bne_self_eq_false, Bool.false_eq_true,
    Bool.false_or, Bool.or_false, Option.isSome_none, ↓reduceIte, hBobContains]
  rfl

theorem decodeFreshFindingSource_rejects_unclassified_docFactualAccuracy
    (repo : RepoId) (cls : DefectClass) (p : RepoPathScope) :
    decodeFreshFindingSource repo none (some (.knownRule .docFactualAccuracy)) =
      .error (.invalidScope
        "unclassified finding cannot use catch-all scope 'rule:doc-factual-accuracy'; use repo-file or package-dir for file-specific documentation findings") ∧
    DefectSource.construct repo none (some (.knownRule .docFactualAccuracy)) =
      .ok ⟨repo, .unclassified (.knownRule .docFactualAccuracy)⟩ ∧
    KnownRuleId.parse "rule:doc-factual-accuracy" = .ok .docFactualAccuracy ∧
    decodeFreshFindingSource repo (some cls) (some (.knownRule .docFactualAccuracy)) =
      .ok ⟨repo, .classified cls (.specific (.knownRule .docFactualAccuracy))⟩ ∧
    decodeFreshFindingSource repo none (some (.repoFile p)) =
      .ok ⟨repo, .unclassified (.repoFile p)⟩ ∧
    decodeFreshFindingSource repo none (some (.packageDir p)) =
      .ok ⟨repo, .unclassified (.packageDir p)⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem string_toLower_eq (s t : String) (h : s.toList.map Char.toLower = t.toList) :
    s.toLower = t :=
  String.toList_inj.mp (by rw [String.toLower, String.toList_map, h])

private theorem parseKnownRule_docFactualAccuracy_lower :
    SpecificScope.parseKnownRule "rule:doc-factual-accuracy" = .ok (.knownRule .docFactualAccuracy) := by
  unfold SpecificScope.parseKnownRule
  have hTrim : trimStr "rule:doc-factual-accuracy" = "rule:doc-factual-accuracy" := by decide
  have hLow : "rule:doc-factual-accuracy".toLower = "rule:doc-factual-accuracy" :=
    string_toLower_eq "rule:doc-factual-accuracy" "rule:doc-factual-accuracy" (by decide)
  rw [hTrim, hLow]
  rfl

private theorem parseKnownRule_docFactualAccuracy_upper :
    SpecificScope.parseKnownRule "RULE:DOC-FACTUAL-ACCURACY" = .ok (.knownRule .docFactualAccuracy) := by
  unfold SpecificScope.parseKnownRule
  have hTrim : trimStr "RULE:DOC-FACTUAL-ACCURACY" = "RULE:DOC-FACTUAL-ACCURACY" := by decide
  have hLow : "RULE:DOC-FACTUAL-ACCURACY".toLower = "rule:doc-factual-accuracy" :=
    string_toLower_eq "RULE:DOC-FACTUAL-ACCURACY" "rule:doc-factual-accuracy" (by decide)
  rw [hTrim, hLow]
  rfl

theorem decodeGateFinding_rejects_unclassified_docFactualAccuracy (repo : RepoId) :
    let base : RawGateFinding :=
      { findingId := "F1"
        runId := "run1"
        category := "confirmed-defect"
        description := "Documentation mismatch in guide"
        defectClass := none
        scope := some ⟨"known-rule", "rule:doc-factual-accuracy", false⟩
        attributedChanges := ["ch1"]
        rootCauses := [⟨"spec", "guide drifted from live contract"⟩]
        contentKey := "doc-drift-1"
        repairIntroduced := false
        ruleFixTargetRepo := none
        flakeSource := ""
        carriesRiskAccept := false
        carriesClosure := false }
    let expectedErr : DecodeError :=
      .invalidScope
        "unclassified finding cannot use catch-all scope 'rule:doc-factual-accuracy'; use repo-file or package-dir for file-specific documentation findings"
    decodeGateFinding repo base = .error expectedErr ∧
    decodeGateFinding repo { base with defectClass := some "   " } = .error expectedErr ∧
    decodeGateFinding repo { base with scope := some ⟨"known-rule", "RULE:DOC-FACTUAL-ACCURACY", false⟩ } =
      .error expectedErr := by
  intro base expectedErr
  obtain ⟨fid, hFid, _⟩ := FindingId.parse_ok_of_valid "F1" (by decide)
  obtain ⟨rid, hRid, _⟩ := RunId.parse_ok_of_valid "run1" (by decide)
  refine ⟨?_, ?_, ?_⟩
  · unfold decodeGateFinding
    simp only [base, expectedErr, hFid, hRid, decodeSpecificScope,
      show asciiLower (trimStr "known-rule") = "known-rule" by decide,
      parseKnownRule_docFactualAccuracy_lower]
    rfl
  · unfold decodeGateFinding
    simp only [base, expectedErr, hFid, hRid, decodeSpecificScope,
      show asciiLower (trimStr "known-rule") = "known-rule" by decide,
      parseKnownRule_docFactualAccuracy_lower]
    rfl
  · unfold decodeGateFinding
    simp only [base, expectedErr, hFid, hRid, decodeSpecificScope,
      show asciiLower (trimStr "known-rule") = "known-rule" by decide,
      parseKnownRule_docFactualAccuracy_upper]
    rfl

theorem decodeDocumentAndReviewOutputJson_reject_unclassified_docFactualAccuracy
    (policy : TrustedPolicySnapshot) (pathExists trackedExists : String → Bool)
    (headShaRaw : String) (sha : CommitSha)
    (hSha : CommitSha.parse headShaRaw = .ok sha) :
    let badFindingObj : JsonValue :=
      .obj
        [ ("finding_id", .str "F1"),
          ("run_id", .str "run1"),
          ("category", .str "confirmed-defect"),
          ("description", .str "Documentation mismatch in guide"),
          ("defect_class", .null),
          ("scope", .obj [("kind", .str "known-rule"), ("value", .str "rule:doc-factual-accuracy")]),
          ("attributed_changes", .arr [.str "ch1"]),
          ("root_causes", .arr [.obj [("stage", .str "spec"), ("summary", .str "guide drifted from live contract")]]),
          ("content_key", .str "doc-drift-1"),
          ("repair_introduced", .bool false) ]
    let docObj : JsonValue :=
      .obj
        [ ("head_sha", .str headShaRaw),
          ("findings", .arr [badFindingObj]),
          ("auto_edit_kind", .null),
          ("modified_paths", .arr []) ]
    let revObj : JsonValue :=
      .obj
        [ ("head_sha", .str headShaRaw),
          ("reviewed_paths", .arr [.str "docs/guide.md"]),
          ("findings", .arr [badFindingObj]) ]
    let verObj : JsonValue :=
      .obj
        [ ("head_sha", .str headShaRaw),
          ("verdict", .str "no-go"),
          ("inconclusive_reason", .null),
          ("claims", .arr [.obj [("status", .str "fail"), ("live", .bool true), ("evidence_or_reason", .str "doc check failed"), ("tracked_by", .null)]]),
          ("findings", .arr [badFindingObj]) ]
    let expectedErr : DecodeError :=
      .invalidScope
        "unclassified finding cannot use catch-all scope 'rule:doc-factual-accuracy'; use repo-file or package-dir for file-specific documentation findings"
    decodeDocumentOutputJson policy pathExists (.content (renderJson docObj)) = .error expectedErr ∧
    decodeReviewOutputJson policy ["docs/guide.md"] pathExists (.content (renderJson revObj)) = .error expectedErr ∧
    decodeVerifyOutputJson policy false pathExists trackedExists (.content (renderJson verObj)) = .error expectedErr := by
  intro badFindingObj docObj revObj verObj expectedErr
  have hBadWf : badFindingObj.UniqueKeys := by
    simp [badFindingObj, JsonValue.UniqueKeys, JsonValue.UniqueKeysEntries,
      JsonValue.UniqueKeysList, List.nodup_cons]
  have hDocJson : parseJson (renderJson docObj) = .ok docObj := by
    apply parseJson_renderJson docObj 128
    · simp [docObj, hBadWf, JsonValue.UniqueKeys, JsonValue.UniqueKeysEntries,
        JsonValue.UniqueKeysList, List.nodup_cons]
    · simp [docObj, badFindingObj, JsonValue.depth, JsonValue.depthEntries, JsonValue.depthList]
  have hRevJson : parseJson (renderJson revObj) = .ok revObj := by
    apply parseJson_renderJson revObj 128
    · simp [revObj, hBadWf, JsonValue.UniqueKeys, JsonValue.UniqueKeysEntries,
        JsonValue.UniqueKeysList, List.nodup_cons]
    · simp [revObj, badFindingObj, JsonValue.depth, JsonValue.depthEntries, JsonValue.depthList]
  have hVerJson : parseJson (renderJson verObj) = .ok verObj := by
    apply parseJson_renderJson verObj 128
    · simp [verObj, hBadWf, JsonValue.UniqueKeys, JsonValue.UniqueKeysEntries,
        JsonValue.UniqueKeysList, List.nodup_cons]
    · simp [verObj, badFindingObj, JsonValue.depth, JsonValue.depthEntries, JsonValue.depthList]
  obtain ⟨fid, hFid, _⟩ := FindingId.parse_ok_of_valid "F1" (by decide)
  obtain ⟨rid, hRid, _⟩ := RunId.parse_ok_of_valid "run1" (by decide)
  have hBadFind :
      decodeGateFinding policy.repo
        { findingId := "F1"
          runId := "run1"
          category := "confirmed-defect"
          description := "Documentation mismatch in guide"
          defectClass := none
          scope := some ⟨"known-rule", "rule:doc-factual-accuracy", pathExists "rule:doc-factual-accuracy"⟩
          attributedChanges := ["ch1"]
          rootCauses := [⟨"spec", "guide drifted from live contract"⟩]
          contentKey := "doc-drift-1"
          repairIntroduced := false
          ruleFixTargetRepo := none
          flakeSource := ""
          carriesRiskAccept := false
          carriesClosure := false } = .error expectedErr := by
    unfold decodeGateFinding
    simp only [expectedErr, hFid, hRid, decodeSpecificScope,
      show asciiLower (trimStr "known-rule") = "known-rule" by decide,
      parseKnownRule_docFactualAccuracy_lower]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold decodeDocumentOutputJson parseBoundaryJson
    dsimp only
    rw [hDocJson]
    change decodeDocumentOutput policy
      { readable := true
        headSha := headShaRaw
        findings :=
          [ { findingId := "F1"
              runId := "run1"
              category := "confirmed-defect"
              description := "Documentation mismatch in guide"
              defectClass := none
              scope := some ⟨"known-rule", "rule:doc-factual-accuracy", pathExists "rule:doc-factual-accuracy"⟩
              attributedChanges := ["ch1"]
              rootCauses := [⟨"spec", "guide drifted from live contract"⟩]
              contentKey := "doc-drift-1"
              repairIntroduced := false
              ruleFixTargetRepo := none
              flakeSource := ""
              carriesRiskAccept := false
              carriesClosure := false } ]
        autoEditKind := none
        modifiedPaths := [] } = .error expectedErr
    unfold decodeDocumentOutput
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSha, mapExcept, hBadFind]
  · unfold decodeReviewOutputJson parseBoundaryJson
    dsimp only
    rw [hRevJson]
    change decodeReviewOutput policy
      { readable := true
        headSha := headShaRaw
        reviewedPaths := ["docs/guide.md"]
        allChangedPaths := ["docs/guide.md"]
        findings :=
          [ { findingId := "F1"
              runId := "run1"
              category := "confirmed-defect"
              description := "Documentation mismatch in guide"
              defectClass := none
              scope := some ⟨"known-rule", "rule:doc-factual-accuracy", pathExists "rule:doc-factual-accuracy"⟩
              attributedChanges := ["ch1"]
              rootCauses := [⟨"spec", "guide drifted from live contract"⟩]
              contentKey := "doc-drift-1"
              repairIntroduced := false
              ruleFixTargetRepo := none
              flakeSource := ""
              carriesRiskAccept := false
              carriesClosure := false } ] } = .error expectedErr
    unfold decodeReviewOutput
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSha, mapExcept, hBadFind]
  · unfold decodeVerifyOutputJson parseBoundaryJson
    dsimp only
    rw [hVerJson]
    change decodeVerifyOutput policy
      { readable := true
        headSha := headShaRaw
        verdict := "no-go"
        inconclusiveReason := none
        claims :=
          [ { status := "fail"
              live := true
              evidenceOrReason := "doc check failed"
              trackedBy := none
              trackedByBlobExistsAtHead := false } ]
        findings :=
          [ { findingId := "F1"
              runId := "run1"
              category := "confirmed-defect"
              description := "Documentation mismatch in guide"
              defectClass := none
              scope := some ⟨"known-rule", "rule:doc-factual-accuracy", pathExists "rule:doc-factual-accuracy"⟩
              attributedChanges := ["ch1"]
              rootCauses := [⟨"spec", "guide drifted from live contract"⟩]
              contentKey := "doc-drift-1"
              repairIntroduced := false
              ruleFixTargetRepo := none
              flakeSource := ""
              carriesRiskAccept := false
              carriesClosure := false } ]
        unexpectedTestsDetected := false } = .error expectedErr
    unfold decodeVerifyOutput
    have hClaim :
        decodeVerifyClaim
          { status := "fail"
            live := true
            evidenceOrReason := "doc check failed"
            trackedBy := none
            trackedByBlobExistsAtHead := false } = .ok (.fail "doc check failed") := rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSha, mapExcept, hClaim, hBadFind]

theorem decodeDocumentOutputJson_accepts_unclassified_repoFile
    (policy : TrustedPolicySnapshot) (pathExists : String → Bool)
    (headShaRaw docPath : String) (sha : CommitSha) (p : RepoPathScope)
    (hSha : CommitSha.parse headShaRaw = .ok sha)
    (hExists : pathExists docPath = true)
    (hPathOk : SpecificScope.parseRepoFile docPath true = .ok (.repoFile p)) :
    let goodFindingObj : JsonValue :=
      .obj
        [ ("finding_id", .str "F1"),
          ("run_id", .str "run1"),
          ("category", .str "confirmed-defect"),
          ("description", .str "Documentation mismatch in guide"),
          ("defect_class", .null),
          ("scope", .obj [("kind", .str "repo-file"), ("value", .str docPath)]),
          ("attributed_changes", .arr [.str "ch1"]),
          ("root_causes", .arr [.obj [("stage", .str "spec"), ("summary", .str "guide drifted from live contract")]]),
          ("content_key", .str "doc-drift-1"),
          ("repair_introduced", .bool false) ]
    let docObj : JsonValue :=
      .obj
        [ ("head_sha", .str headShaRaw),
          ("findings", .arr [goodFindingObj]),
          ("auto_edit_kind", .null),
          ("modified_paths", .arr []) ]
    ∃ rep cf,
      decodeDocumentOutputJson policy pathExists (.content (renderJson docObj)) = .ok rep ∧
      rep.findings = [.confirmedDefect cf] ∧
      cf.source = ⟨policy.repo, .unclassified (.repoFile p)⟩ := by
  intro goodFindingObj docObj
  have hGoodWf : goodFindingObj.UniqueKeys := by
    simp [goodFindingObj, JsonValue.UniqueKeys, JsonValue.UniqueKeysEntries,
      JsonValue.UniqueKeysList, List.nodup_cons]
  have hDocJson : parseJson (renderJson docObj) = .ok docObj := by
    apply parseJson_renderJson docObj 128
    · simp [docObj, hGoodWf, JsonValue.UniqueKeys, JsonValue.UniqueKeysEntries,
        JsonValue.UniqueKeysList, List.nodup_cons]
    · simp [docObj, goodFindingObj, JsonValue.depth, JsonValue.depthEntries, JsonValue.depthList]
  obtain ⟨fid, hFid, _⟩ := FindingId.parse_ok_of_valid "F1" (by decide)
  obtain ⟨rid, hRid, _⟩ := RunId.parse_ok_of_valid "run1" (by decide)
  obtain ⟨cid, hCid, _⟩ := ChangeId.parse_ok_of_valid "ch1" (by decide)
  obtain ⟨rc, hRcOk, _, _⟩ := RootCause.construct_ok_of_valid .spec "guide drifted from live contract" (by decide)
  have hRcEntry : decodeRootCauseEntry { stage := "spec", summary := "guide drifted from live contract" } = .ok rc := by
    unfold decodeRootCauseEntry
    exact hRcOk
  have hFindOk :
      ∃ cf, decodeGateFinding policy.repo
        { findingId := "F1"
          runId := "run1"
          category := "confirmed-defect"
          description := "Documentation mismatch in guide"
          defectClass := none
          scope := some ⟨"repo-file", docPath, true⟩
          attributedChanges := ["ch1"]
          rootCauses := [⟨"spec", "guide drifted from live contract"⟩]
          contentKey := "doc-drift-1"
          repairIntroduced := false
          ruleFixTargetRepo := none
          flakeSource := ""
          carriesRiskAccept := false
          carriesClosure := false } = .ok (.confirmedDefect cf) ∧
        cf.source = ⟨policy.repo, .unclassified (.repoFile p)⟩ := by
    unfold decodeGateFinding
    simp only [hFid, hRid, hCid, hRcEntry, mapExcept, decodeSpecificScope,
      hPathOk, decodeFreshFindingSource, DefectSource.construct, NonEmptyList.ofList?,
      asciiLower, trimStr, hasForbiddenControl]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨cf, hCf, hCfSrc⟩ := hFindOk
  unfold decodeDocumentOutputJson parseBoundaryJson
  dsimp only
  rw [hDocJson]
  change ∃ rep cf',
    decodeDocumentOutput policy
      { readable := true
        headSha := headShaRaw
        findings :=
          [ { findingId := "F1"
              runId := "run1"
              category := "confirmed-defect"
              description := "Documentation mismatch in guide"
              defectClass := none
              scope := some ⟨"repo-file", docPath, pathExists docPath⟩
              attributedChanges := ["ch1"]
              rootCauses := [⟨"spec", "guide drifted from live contract"⟩]
              contentKey := "doc-drift-1"
              repairIntroduced := false
              ruleFixTargetRepo := none
              flakeSource := ""
              carriesRiskAccept := false
              carriesClosure := false } ]
        autoEditKind := none
        modifiedPaths := [] } = .ok rep ∧
    rep.findings = [.confirmedDefect cf'] ∧
    cf'.source = ⟨policy.repo, .unclassified (.repoFile p)⟩
  rw [hExists]
  unfold decodeDocumentOutput
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSha, mapExcept, hCf]
  exact ⟨_, cf, rfl, rfl, hCfSrc⟩

theorem decodeExplicitPRTitle_rejects_lineBreak
    (field raw : String)
    (hLb : hasTitleLineBreak raw = true) :
    decodeExplicitPRTitle field raw =
      .error (.schemaViolation field s!"'{field}' must be single-line") := by
  unfold decodeExplicitPRTitle
  simp [hLb]

theorem decodeExplicitPRTitle_rejects_controlChars
    (field raw : String)
    (hNoLb : hasTitleLineBreak raw = false)
    (hCtrl : hasForbiddenControl raw false = true) :
    decodeExplicitPRTitle field raw = .error (.controlCharacters field) := by
  unfold decodeExplicitPRTitle
  simp [hNoLb, hCtrl]

theorem decodeExplicitPRTitle_rejects_empty
    (field raw : String)
    (hNoLb : hasTitleLineBreak raw = false)
    (hNoCtrl : hasForbiddenControl raw false = false)
    (hEmpty : (trimStr raw).isEmpty = true) :
    decodeExplicitPRTitle field raw = .error (.emptyValue field) := by
  unfold decodeExplicitPRTitle
  simp [hNoLb, hNoCtrl, hEmpty]

theorem decodeExplicitPRTitle_rejects_tooLong
    (field raw : String)
    (hNoLb : hasTitleLineBreak raw = false)
    (hNoCtrl : hasForbiddenControl raw false = false)
    (hNonEmpty : (trimStr raw).isEmpty = false)
    (hTooLong : (trimStr raw).length > maxExplicitPRTitleChars) :
    decodeExplicitPRTitle field raw =
      .error (.tooLong field (trimStr raw).length maxExplicitPRTitleChars) := by
  unfold decodeExplicitPRTitle
  simp [hNoLb, hNoCtrl, hNonEmpty, hTooLong]

theorem decodeExplicitPRTitle_ok_properties
    (field raw t : String)
    (hOk : decodeExplicitPRTitle field raw = .ok t) :
    t = trimStr raw ∧
    t.isEmpty = false ∧
    t.length ≤ maxExplicitPRTitleChars ∧
    hasTitleLineBreak raw = false ∧
    hasForbiddenControl raw false = false := by
  unfold decodeExplicitPRTitle at hOk
  split at hOk
  · cases hOk
  · rename_i hLb
    split at hOk
    · cases hOk
    · rename_i hCtrl
      dsimp only at hOk
      split at hOk
      · cases hOk
      · rename_i hEmpty
        split at hOk
        · cases hOk
        · rename_i hLen
          injection hOk with hEq
          subst hEq
          refine ⟨rfl, ?_, ?_, ?_, ?_⟩
          · cases h : (trimStr raw).isEmpty
            · rfl
            · exact False.elim (hEmpty h)
          · exact Nat.le_of_not_lt hLen
          · cases h : hasTitleLineBreak raw
            · rfl
            · exact False.elim (hLb h)
          · cases h : hasForbiddenControl raw false
            · rfl
            · exact False.elim (hCtrl h)

theorem decodePRNarrativeDraftTitle_rejects_markdownHeading
    (field raw t : String)
    (hBase : decodeExplicitPRTitle field raw = .ok t)
    (hHeading : isMarkdownHeadingPrefix t = true) :
    decodePRNarrativeDraftTitle field raw =
      .error (.schemaViolation field s!"'{field}' must not start with a Markdown heading marker ('#')") := by
  unfold decodePRNarrativeDraftTitle
  rw [hBase]
  simp [hHeading]

theorem decodePRNarrativeDraftTitle_ok_nonHeading
    (field raw t : String)
    (hOk : decodePRNarrativeDraftTitle field raw = .ok t) :
    isMarkdownHeadingPrefix t = false ∧
    decodeExplicitPRTitle field raw = .ok t := by
  unfold decodePRNarrativeDraftTitle at hOk
  cases hBase : decodeExplicitPRTitle field raw with
  | error e =>
    rw [hBase] at hOk
    cases hOk
  | ok v =>
    rw [hBase] at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    · rename_i hNotHead
      injection hOk with hEq
      subst hEq
      refine ⟨?_, rfl⟩
      cases h : isMarkdownHeadingPrefix v
      · rfl
      · exact False.elim (hNotHead h)

theorem isConventionalPrefixToken_standard_examples :
    isConventionalPrefixToken "feat:" = true ∧
    isConventionalPrefixToken "fix(driver,cli):" = true ∧
    isConventionalPrefixToken "ci(parity)!:" = true ∧
    isConventionalPrefixToken "Intent:" = false ∧
    isConventionalPrefixToken "Summary:" = false ∧
    isConventionalPrefixToken "Note:" = false ∧
    isConventionalPrefixToken "FIX:" = false := by
  decide

theorem hasConventionalCommitSubject_examples :
    hasConventionalCommitSubject "fix(driver,cli): synthesize PR titles" = true ∧
    hasConventionalCommitSubject "feat:" = false ∧
    hasConventionalCommitSubject "feat: -" = false ∧
    hasConventionalCommitSubject "Intent: add --title flag" = false ∧
    hasConventionalCommitSubject "# Fix PR Title Synthesis" = false := by
  decide

theorem stripMarkdownHeadingPrefix_examples :
    stripMarkdownHeadingPrefix "# Fix PR Title Synthesis" = "Fix PR Title Synthesis" ∧
    stripMarkdownHeadingPrefix "### Sub Heading ###" = "Sub Heading" ∧
    stripMarkdownHeadingPrefix "# Fix C#" = "Fix C#" ∧
    stripMarkdownHeadingPrefix "#77 keep issue ref" = "#77 keep issue ref" ∧
    stripMarkdownHeadingPrefix "#" = "" := by
  decide

theorem isInternalGateCommitSubject_examples :
    isInternalGateCommitSubject "fix(vandv): repair review defect" = true ∧
    isInternalGateCommitSubject "fix(vandv): pass-1 lint repair" = true ∧
    isInternalGateCommitSubject "style(vandv): mechanical format normalization" = true ∧
    isInternalGateCommitSubject "fix(driver,cli): synthesize PR titles" = false := by
  decide

theorem resolvePRTitlePure_priority1_override
    (ov : String) (draft? head? : Option String) (intent fb : String) (n : Nat) :
    resolvePRTitlePure (some ov) draft? head? intent fb n = ov := rfl

theorem resolvePRTitlePure_priority2a_draftTitle
    (dt : String) (head? : Option String) (intent fb : String) (n : Nat) :
    resolvePRTitlePure none (some dt) head? intent fb n =
      sanitizeSingleLineTitle dt fb n := rfl

theorem resolvePRTitlePure_priority2b_headConventional
    (rawSubj intent fb : String) (n : Nat)
    (hIntentNoCC : hasConventionalCommitSubjectChars (firstCleanTitleChars intent.toList) = false)
    (hNoLb : hasTitleLineBreak rawSubj = false)
    (hNoHead : isMarkdownHeadingPrefix rawSubj = false)
    (hHeadCC : hasConventionalCommitSubjectChars
      (joinWithSpaceChars (splitWordsChars (trimWhitespaceChars rawSubj.toList))) = true) :
    resolvePRTitlePure none none (some rawSubj) intent fb n =
      sanitizeSingleLineTitle
        (String.ofList (joinWithSpaceChars (splitWordsChars (trimWhitespaceChars rawSubj.toList)))) fb n := by
  unfold resolvePRTitlePure
  simp [hIntentNoCC, hNoLb, hNoHead, hHeadCC]

theorem resolvePRTitlePure_preserves_conventionalIntent
    (head? : Option String) (intent fb : String) (n : Nat)
    (hIntentCC : hasConventionalCommitSubjectChars (firstCleanTitleChars intent.toList) = true) :
    resolvePRTitlePure none none head? intent fb n =
      sanitizeSingleLineTitle intent fb n := by
  unfold resolvePRTitlePure
  simp [hIntentCC]

theorem resolvePRTitlePure_fallback_when_noHead
    (intent fb : String) (n : Nat) :
    resolvePRTitlePure none none none intent fb n =
      sanitizeSingleLineTitle intent fb n := by
  unfold resolvePRTitlePure
  cases h : hasConventionalCommitSubjectChars (firstCleanTitleChars intent.toList) <;> simp

theorem resolvePRTitlePure_fallback_when_nonConventionalHead
    (rawSubj intent fb : String) (n : Nat)
    (hHeadNoCC : hasConventionalCommitSubjectChars
      (joinWithSpaceChars (splitWordsChars (trimWhitespaceChars rawSubj.toList))) = false) :
    resolvePRTitlePure none none (some rawSubj) intent fb n =
      sanitizeSingleLineTitle intent fb n := by
  unfold resolvePRTitlePure
  cases h : hasConventionalCommitSubjectChars (firstCleanTitleChars intent.toList) <;> simp [hHeadNoCC]

theorem stripUnclosedDelimitersChars_length_le (cs : List Char) :
    (stripUnclosedDelimitersChars cs).length ≤ cs.length := by
  unfold stripUnclosedDelimitersChars
  dsimp only
  split
  · exact Nat.le_refl _
  · simp [List.length_take, Nat.min_le_right]

private theorem list_length_dropWhile_le {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.dropWhile p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold List.dropWhile
    cases h : p x
    · exact Nat.le_refl _
    · exact Nat.le_trans (list_length_dropWhile_le p xs) (Nat.le_succ _)

theorem trimTrailingTitleSeparatorsChars_length_le (cs : List Char) :
    (trimTrailingTitleSeparatorsChars cs).length ≤ cs.length := by
  unfold trimTrailingTitleSeparatorsChars
  rw [List.length_reverse]
  have h := list_length_dropWhile_le isTrailingTitleSeparator cs.reverse
  simpa [List.length_reverse] using h

theorem sanitizeSingleLineTitle_strips_heading_and_unclosed_refs :
    sanitizeSingleLineTitle "# Fix PR Title (Refs #77)" "feat: fb" 20 = "Fix PR Title" ∧
    sanitizeSingleLineTitle "fix(cli): add title instead of cut" "feat: fb" 27 = "fix(cli): add title" ∧
    sanitizeSingleLineTitle "#\n\nFix PR title" "feat: fb" 20 = "Fix PR title" := by
  decide

end

end VandVCore
