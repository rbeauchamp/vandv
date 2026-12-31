module

import Lake.Load.Package
import LeanIntent.Cone
import LeanIntent.CodeAudit
import LeanIntent.Confirmation.Read
import LeanIntent.Implementation.Read
import LeanIntent.Required.Lake
import LeanIntent.Required.Read
import LeanIntent.Execution.Lake
import LeanIntent.Execution.Read
import VandVSpecification

open Lean
open LeanIntent

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def globIsAndSubmodules (libName : Name) : Lake.Glob → Bool
  | .andSubmodules n => n == libName
  | _ => false

def globIsSubmodules (libName : Name) : Lake.Glob → Bool
  | .submodules n => n == libName
  | _ => false

def globIsOne (libName : Name) : Lake.Glob → Bool
  | .one n => n == libName
  | _ => false

def hasWildcardGlob (libName : Name) (globs : Array Lake.Glob) : Bool :=
  globs.any (globIsAndSubmodules libName) ||
  (globs.any (globIsSubmodules libName) && globs.any (globIsOne libName))

def checkLibraryGlobs (libName : Name) (globs : Array Lake.Glob) : Except String Unit :=
  if hasWildcardGlob libName globs then
    .ok ()
  else
    .error s!"library {libName} globs lack wildcard submodule coverage (expected {libName}.*)"

def checkPackageLibraryGlobs (pkg : Lake.Package) (libName : Name) : Except String Unit :=
  match pkg.findLeanLib? libName with
  | none => .error s!"library {libName} not found in Lake package {pkg.prettyName}"
  | some lib => checkLibraryGlobs libName lib.config.globs

def checkProdModuleCoverage
    (discovered : Array Name)
    (configured : List Name)
    (barrels : List Name) : Except String Unit := do
  if discovered.isEmpty then
    throw "discovered zero production modules in VandVShell/VandVCLI"
  if configured.isEmpty then
    throw "configured prodAuditModules is empty"
  unless configured.Nodup do
    throw "duplicate module in prodAuditModules"
  for b in barrels do
    unless configured.contains b do
      throw s!"configured production barrel module {b} is not in prodAuditModules"
  for m in discovered do
    unless configured.contains m do
      throw s!"discovered production module {m} is missing from prodAuditModules"
  for m in configured do
    unless discovered.contains m do
      throw s!"configured production module {m} was not discovered in VandVShell/VandVCLI"

def checkImplModuleCoverage
    (coreMods : Array Name)
    (configured : List Name)
    (barrels : List Name) : Except String Unit := do
  if coreMods.isEmpty then
    throw "discovered zero modules in VandVCore"
  if configured.isEmpty then
    throw "configured implModules is empty"
  unless configured.Nodup do
    throw "duplicate module in implModules"
  for b in barrels do
    unless configured.contains b do
      throw s!"configured implementation barrel module {b} is not in implModules"
  let requiredImpl := coreMods.filter VandVSpecification.Cone.isCoreImplModule
  if requiredImpl.isEmpty then
    throw "discovered zero implementation modules in VandVCore"
  for m in requiredImpl do
    unless configured.contains m do
      throw s!"discovered implementation module {m} is missing from implModules"
  for m in configured do
    unless requiredImpl.contains m do
      throw s!"configured implementation module {m} was not discovered among VandVCore implementation modules"

def checkSpecModules (built : Array Name) : Except String Unit := do
  if built.isEmpty then
    throw "discovered zero built specification modules"
  unless built.toList.Nodup do
    throw "duplicate module in built specification modules"
  unless built.contains `VandVSpecification do
    throw "root module VandVSpecification missing from built specification modules"

def checkModulesImported (label : String) (mods : Array Name) (env : Environment) :
    Except String Unit := do
  if mods.isEmpty then
    throw s!"zero modules supplied for {label}"
  for m in mods do
    unless (env.getModuleIdx? m).isSome do
      throw s!"{label} module {m} is not imported in environment"

def checkExecutedReport
    (expectedDelivs : List Name)
    (expectedExes : List Name)
    (reached : List (Name × Name × Implementation.Constant)) : Except String Unit := do
  if expectedDelivs.isEmpty then
    throw "expectedDelivs is empty"
  unless expectedDelivs.Nodup do
    throw "duplicate deliverable in expectedDelivs"
  if expectedExes.isEmpty then
    throw "expectedExecutedExes is empty"
  unless expectedExes.Nodup do
    throw "duplicate executable in expectedExecutedExes"
  let pairs := reached.map fun (d, e, _) => (d, e)
  unless pairs.Nodup do
    throw "duplicate (deliverable, executable) pair in execution report"
  for (deliv, exe, _) in reached do
    unless expectedDelivs.contains deliv do
      throw s!"unexpected deliverable in execution report: {deliv}"
    unless expectedExes.contains exe do
      throw s!"unexpected executable in execution report: {exe}"
  for deliv in expectedDelivs do
    for exe in expectedExes do
      unless pairs.contains (deliv, exe) do
        throw s!"executable {exe} did not reach deliverable {deliv}"
  let expectedCount := expectedDelivs.length * expectedExes.length
  unless reached.length == expectedCount do
    throw s!"execution count mismatch: expected {expectedCount}, got {reached.length}"

def dedupImports (modGroups : List (Array Name)) : Array Import := Id.run do
  let mut seen : Array Name := #[]
  let mut out : Array Import := #[]
  for grp in modGroups do
    for m in grp do
      unless seen.contains m do
        seen := seen.push m
        out := out.push { module := m, importAll := true }
  return out

def implDeclsFrom (env : Environment) (implMods : List Name) (barrelMods : List Name) :
    CoreM (List Name) := do
  if implMods.isEmpty then
    throwError "no implementation modules provided"
  let mut acc : List Name := []
  for modName in implMods do
    let some modIdx := env.getModuleIdx? modName
      | throwError "implementation module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    let mut modCount := 0
    for ci in modData.constants do
      match ci with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ =>
        let userName := privateToUserName ci.name
        if env.isProjectionFn ci.name || userName.isInternalDetail ||
            VandVSpecification.Cone.isExcludedImplName userName then
          pure ()
        else
          unless (env.find? ci.name).isSome do
            throwError "implementation constant {ci.name} from {modName} is missing from environment"
          acc := ci.name :: acc
          modCount := modCount + 1
      | _ => pure ()
    if modCount == 0 && !barrelMods.contains modName then
      throwError "no implementation declarations found in {modName}"
  if acc.isEmpty then
    throwError "discovered zero total implementation declarations"
  return acc.reverse

def implDecls (env : Environment) : CoreM (List Name) :=
  implDeclsFrom env VandVSpecification.Cone.implModules VandVSpecification.Cone.implBarrelModules

section ExpectedRequired

open VandVSpecification.Adequacy
open VandVSpecification.BlindComparison
open VandVSpecification.Explanations
open VandVSpecification.Implementation

def expectedRequired : List (Name × Name × List Name) :=
  [ (``VandVSpecification.Required.kernelStepRequired,
      ``VandVSpecification.Deliverables.kernelStepDeliverable,
      [ ``kernelStep_o2, ``kernelStep_o2Run, ``kernelStep_o3
      , ``kernelStep_o4, ``kernelStep_o5
      , ``blind_case01_default_branch_rejected
      , ``blind_case09_vacuous_intent_rejected
      , ``blind_case25_allow_repo_commands_false_strips_commands
      , ``blind_case30_420_no_surface_approval_clears_verify
      , ``blind_case32_409_verify_nogo_zero_findings_isolates_sm1
      , ``blind_case43_no_premature_sm1_mutation
      , ``blind_case57_408_same_change_sibling_vs_distinct_expiry
      , ``blind_case60_multi_change_batch_recurrence
      , ``blind_case64_non_owner_deferred_to_eliminated
      , ``blind_case76_irreversible_expiry_falsified_and_reopened
      , ``blind_case80_owner_accepted_risk_stands_under_chronic_churn
      , ``blind_case83_unattended_owner_rejected
      , ``blind_case95_fork5a_solo_human_owner_cannot_self_certify_elimination
      , ``blind_case100_clean_set_immunity
      , ``blind_case108_ejection_splits_interaction_defect
      , ``blind_case113_118_custody_and_prepush_attestation_safety
      , ``blind_case120_failfast_same_branch_contention
      , ``blind_case126_idempotent_effect_settlement
      , ``blind_case90_01_63_orphan_reap_clean_branch_deleted_and_human_only
      , ``blind_case90_05_post_publish_cleanup_rejected
      , ``blind_case90_11_15_held_lock_rejected
      , ``blind_case90_16_23_dirty_moved_or_unreadable_worktree_rejected
      , ``blind_case90_28_29_push_in_progress_rejected
      , ``blind_case90_35_42_unverifiable_or_active_branch_parked_rejected
      , ``blind_case90_47_49_54_young_or_clock_skew_dead_rejected
      , ``blind_case90_55_60_archive_required_for_worktree_or_pipeline_owned
      , ``kernelStep_not_o5_eq
      , ``kernelStep_rejectAll_fails
      , ``kernelStep_idempAll_fails
      , ``kernelStep_noop_fails
      , ``kernelStep_rejects_unattended_minting
      , ``kernelStep_verify_nogo_isolates_sm1
      , ``kernelStep_expired_deferral_never_reactivates
      , ``kernelStep_idempotent_effect_noop
      , ``kernelStep_clean_set_bypasses_reserved_debt
      , ``kernelStep_author_resweep_rejects_non_resweepable
      , ``kernelStep_orphan_reap_rejects_held_lock
      , ``impl_o2_noUnattendedOwnerAuthority
      , ``impl_o3_authorFixerSeparation
      , ``impl_o4_irreversibleDeferralExpiry
      , ``impl_o5_falsifiedEliminationNoDefer
      , ``impl_o6_sameChangeSiblingDeadlockFreedom
      , ``impl_o7_verifyNoGoZeroFindingSM1Isolation
      , ``impl_o8_cleanNoSurfaceApprovalClearsVerifyRecheck
      , ``impl_o9_idempotentEffectSettlement
      , ``impl_o10_neutralizationFailClosed
      , ``impl_o11_cleanSetImmunity
      , ``impl_o12_nonOwnerProgressWitness
      , ``impl_o13_closedDefectLandingInvariant
      , ``impl_o14_custodyAndPrePushAttestationSafety
      , ``impl_o15_noPrematureSM1Mutation
      , ``impl_o16_multiChangeBatchRecurrence
      , ``impl_o17_authorResweepFailClosed
      , ``impl_o18_orphanReapFailClosed
      , ``kernelStep_meets, ``kernelStep_fulfilled, ``kernelStep_refines ])
  , (``VandVSpecification.Required.replaySnapshotRequired,
      ``VandVSpecification.Deliverables.replaySnapshotDeliverable,
      [ ``replaySnapshot_o2, ``replaySnapshot_o2Run, ``replaySnapshot_o3
      , ``replaySnapshot_o4, ``replaySnapshot_o5
      , ``blind_case130_bounded_replay_equivalence
      , ``blind_case_adr417_findingA_cross_branch_coordinator_conflict
      , ``blind_case_adr417_findingB_cross_branch_watermark_conflict
      , ``replaySnapshot_not_o5_eq
      , ``replaySnapshot_rejectAll_fails
      , ``replaySnapshot_acceptAll_fails
      , ``replaySnapshot_init_roundtrip
      , ``replaySnapshot_rejects_corrupt_header
      , ``replaySnapshot_tail_advances_seq
      , ``impl_o1_replaySnapshotEquivalence
      , ``replaySnapshot_meets, ``replaySnapshot_fulfilled, ``replaySnapshot_refines ]) ]

end ExpectedRequired

def checkRequiredMembershipWith
    (expected : List (Name × Name × List Name))
    (builtDelivs : Array Name)
    (actual : List (Name × Implementation.Constant)) : MetaM Unit := do
  let expectedEntries := expected.map Prod.fst
  let expectedDelivs := expected.map (·.2.1)
  unless expectedDelivs.Nodup do
    throwError "duplicate deliverable in expectedRequired"
  unless expectedEntries.Nodup do
    throwError "duplicate Required entry in expectedRequired"
  unless (builtDelivs.qsort Name.lt).toList == (expectedDelivs.toArray.qsort Name.lt).toList do
    throwError "built deliverables mismatch expectedRequired deliverables"
  for (r, _) in actual do
    unless expectedEntries.contains r do
      throwError "unexpected Required entry in report: {r}"
  for (reqName, delivName, expectedThms) in expected do
    let ci ← getConstInfo reqName
    let reqType ← LeanIntent.Render.readWhnf ci.type
    unless reqType.isAppOfArity ``LeanIntent.Required 2 do
      throwError "{reqName} does not have type LeanIntent.Required <deliverable>"
    unless reqType.appArg!.consumeMData.isConstOf delivName do
      throwError "{reqName} is bound to wrong deliverable (expected {delivName})"
    unless expectedThms.Nodup do
      throwError "duplicate theorem in expectedRequired for {reqName}"
    let foundThms := actual.filterMap fun (r, c) => if r == reqName then some c.name else none
    for thm in expectedThms do
      unless foundThms.contains thm do
        throwError "missing required theorem {thm} under {reqName}"
    for thm in foundThms do
      unless expectedThms.contains thm do
        throwError "unexpected required theorem {thm} under {reqName}"
    unless foundThms.length == expectedThms.length do
      throwError "required theorem count mismatch under {reqName}: expected {expectedThms.length}, got {foundThms.length}"

def specCheckTargets (env : Environment) : List Name :=
  env.constants.fold (init := []) fun acc n ci =>
    let s := n.toString
    if s.startsWith "VandVSpecification." && !n.isInternal then
      match ci with
      | .defnInfo _ | .thmInfo _ => n :: acc
      | _ => acc
    else acc

def checkConstantAxioms (n : Name) : CoreM Unit := do
  let env ← getEnv
  unless (env.find? n).isSome do
    throwError "axiom audit target {n} is missing from environment"
  let axioms ← collectAxioms n
  for ax in axioms do
    unless allowedAxioms.contains ax do
      throwError "disallowed axiom {ax} used by {n}"

def auditModuleConstants
    (modName : Name)
    (constants : Array ConstantInfo)
    (allowEmpty : Bool) : CoreM Nat := do
  let mut modCount := 0
  for ci in constants do
    match ci with
    | .defnInfo _ | .thmInfo _ =>
      checkConstantAxioms ci.name
      modCount := modCount + 1
    | .axiomInfo _ =>
      throwError "disallowed axiom declaration {ci.name} in {modName}"
    | .opaqueInfo _ =>
      throwError "disallowed opaque declaration {ci.name} in {modName}"
    | _ => pure ()
  if modCount == 0 && !allowEmpty then
    throwError "discovered zero axiom targets in {modName}"
  pure modCount

def checkAxioms (built : Array Name) : CoreM Nat := do
  if built.isEmpty then
    throwError "discovered zero built specification modules"
  let env ← getEnv
  let targets := specCheckTargets env
  if targets.isEmpty then
    throwError "discovered zero VandVSpecification axiom targets"
  for n in targets do
    checkConstantAxioms n
  let mut builtCount := 0
  for modName in built do
    let some modIdx := env.getModuleIdx? modName
      | throwError "built specification module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    let modCount ← auditModuleConstants modName modData.constants (modName == `VandVSpecification)
    builtCount := builtCount + modCount
  if builtCount == 0 then
    throwError "discovered zero axiom targets across built specification modules"
  pure targets.length

def checkProdAxiomsWith (prodMods : List Name) (barrelMods : List Name) : CoreM Nat := do
  if prodMods.isEmpty then
    throwError "discovered zero production modules to audit"
  let env ← getEnv
  let mut audited := 0
  for modName in prodMods do
    let some modIdx := env.getModuleIdx? modName
      | throwError "production module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    let modCount ← auditModuleConstants modName modData.constants (barrelMods.contains modName)
    audited := audited + modCount
  if audited == 0 then
    throwError "discovered zero total production axiom targets"
  pure audited

def checkProdAxioms : CoreM Nat :=
  checkProdAxiomsWith VandVSpecification.Cone.prodAuditModules
    VandVSpecification.Cone.prodBarrelModules

def hasCodeAuditTarget (ci : ConstantInfo) : Bool :=
  let consts := ci.type.getUsedConstants
  consts.contains ``LeanIntent.Verdicts ||
    consts.contains ``LeanIntent.WitnessVerdicts ||
    consts.contains ``LeanIntent.HasCode ||
    consts.contains ``LeanIntent.ExactCode

def collectCodeAuditTargets (env : Environment) (built : Array Name) : CoreM (List Name) := do
  if built.isEmpty then
    throwError "discovered zero built specification modules for CodeAudit"
  let mut targets : List Name := []
  for modName in built do
    let some modIdx := env.getModuleIdx? modName
      | throwError "built specification module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    for ci in modData.constants do
      let userName := privateToUserName ci.name
      if !userName.isInternal && hasCodeAuditTarget ci then
        targets := ci.name :: targets
  return targets.reverse

def checkNoOwnersLogs (ownersLogs : Array Name) : CoreM Unit := do
  unless ownersLogs.isEmpty do
    throwError "unexpected retired OwnersLog declaration(s) in built specification: {ownersLogs.toList}"

def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def ioOfExcept {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error msg => throw <| IO.userError msg

def expectExceptErr {α : Type} (label expectedSubstr : String) (res : Except String α) :
    MetaM Unit :=
  match res with
  | .ok _ =>
    throwError "self-test failed ({label}): expected failure containing `{expectedSubstr}`, but succeeded"
  | .error msg =>
    unless containsSubstr msg expectedSubstr do
      throwError "self-test failed ({label}): expected error containing `{expectedSubstr}`, got: {msg}"

def expectExceptOk {α : Type} (label : String) (res : Except String α) : MetaM α :=
  match res with
  | .ok a => pure a
  | .error msg => throwError "self-test failed ({label}): unexpected failure: {msg}"

def expectMetaErr {α : Type} (label expectedSubstr : String) (act : MetaM α) : MetaM Unit := do
  let err? ←
    try
      let _ ← act
      pure none
    catch e =>
      pure (some (← e.toMessageData.toString))
  match err? with
  | none =>
    throwError "self-test failed ({label}): expected failure containing `{expectedSubstr}`, but succeeded"
  | some msg =>
    unless containsSubstr msg expectedSubstr do
      throwError "self-test failed ({label}): expected error containing `{expectedSubstr}`, got: {msg}"

def expectCoreErr {α : Type} (label expectedSubstr : String) (act : CoreM α) : MetaM Unit :=
  expectMetaErr label expectedSubstr act

def runScopeSelfTests
    (parentPkg specPkg : Lake.Package)
    (built coreMods prodMods : Array Name) : MetaM Unit := do
  let env ← getEnv
  let _ ← expectExceptOk "pkg-globs-spec" (checkPackageLibraryGlobs specPkg `VandVSpecification)
  let _ ← expectExceptOk "pkg-globs-core" (checkPackageLibraryGlobs parentPkg `VandVCore)
  let _ ← expectExceptOk "pkg-globs-shell" (checkPackageLibraryGlobs parentPkg `VandVShell)
  let _ ← expectExceptOk "pkg-globs-cli" (checkPackageLibraryGlobs parentPkg `VandVCLI)
  expectExceptErr "pkg-globs-missing-lib" "not found"
    (checkPackageLibraryGlobs specPkg `NonExistentLib)
  let _ ← expectExceptOk "globs-and-submodules"
    (checkLibraryGlobs `VandVSpecification #[.andSubmodules `VandVSpecification])
  let _ ← expectExceptOk "globs-one-plus-submodules"
    (checkLibraryGlobs `VandVSpecification #[.one `VandVSpecification, .submodules `VandVSpecification])
  expectExceptErr "globs-empty" "wildcard submodule coverage"
    (checkLibraryGlobs `VandVSpecification #[])
  expectExceptErr "globs-one-only" "wildcard submodule coverage"
    (checkLibraryGlobs `VandVSpecification #[.one `VandVSpecification])
  expectExceptErr "globs-submodules-without-root" "wildcard submodule coverage"
    (checkLibraryGlobs `VandVSpecification #[.submodules `VandVSpecification])
  expectExceptErr "globs-wrong-root" "wildcard submodule coverage"
    (checkLibraryGlobs `VandVSpecification #[.andSubmodules `OtherLib])
  let _ ← expectExceptOk "spec-mods-ok" (checkSpecModules built)
  expectExceptErr "spec-mods-empty" "zero built specification modules" (checkSpecModules #[])
  expectExceptErr "spec-mods-dup" "duplicate" (checkSpecModules (built.push `VandVSpecification))
  expectExceptErr "spec-mods-no-root" "VandVSpecification missing"
    (checkSpecModules #[`VandVSpecification.Records])
  let _ ← expectExceptOk "prod-cov-ok"
    (checkProdModuleCoverage prodMods VandVSpecification.Cone.prodAuditModules
      VandVSpecification.Cone.prodBarrelModules)
  expectExceptErr "prod-cov-unlisted-shell" "missing from prodAuditModules"
    (checkProdModuleCoverage (prodMods.push `VandVShell.Extra)
      VandVSpecification.Cone.prodAuditModules VandVSpecification.Cone.prodBarrelModules)
  expectExceptErr "prod-cov-unlisted-cli" "missing from prodAuditModules"
    (checkProdModuleCoverage (prodMods.push `VandVCLI.Extra)
      VandVSpecification.Cone.prodAuditModules VandVSpecification.Cone.prodBarrelModules)
  expectExceptErr "prod-cov-stale" "was not discovered"
    (checkProdModuleCoverage prodMods
      (VandVSpecification.Cone.prodAuditModules ++ [`VandVShell.Phantom])
      VandVSpecification.Cone.prodBarrelModules)
  expectExceptErr "prod-cov-dup" "duplicate"
    (checkProdModuleCoverage prodMods
      (`VandVShell :: VandVSpecification.Cone.prodAuditModules)
      VandVSpecification.Cone.prodBarrelModules)
  expectExceptErr "prod-cov-bad-barrel" "barrel"
    (checkProdModuleCoverage prodMods VandVSpecification.Cone.prodAuditModules [`VandVShell.Phantom])
  let _ ← expectExceptOk "impl-cov-ok"
    (checkImplModuleCoverage coreMods VandVSpecification.Cone.implModules
      VandVSpecification.Cone.implBarrelModules)
  let _ ← expectExceptOk "impl-cov-non-impl-allowed"
    (checkImplModuleCoverage (coreMods.push `VandVCore.NonImplHelper)
      VandVSpecification.Cone.implModules VandVSpecification.Cone.implBarrelModules)
  expectExceptErr "impl-cov-unlisted-step" "missing from implModules"
    (checkImplModuleCoverage (coreMods.push `VandVCore.Step.NewHelper)
      VandVSpecification.Cone.implModules VandVSpecification.Cone.implBarrelModules)
  expectExceptErr "impl-cov-unlisted-decoders" "missing from implModules"
    (checkImplModuleCoverage (coreMods.push `VandVCore.Decoders.Sub)
      VandVSpecification.Cone.implModules VandVSpecification.Cone.implBarrelModules)
  expectExceptErr "impl-cov-stale" "was not discovered"
    (checkImplModuleCoverage coreMods
      (VandVSpecification.Cone.implModules ++ [`VandVCore.Step.Phantom])
      VandVSpecification.Cone.implBarrelModules)
  expectExceptErr "impl-cov-non-impl-configured" "was not discovered"
    (checkImplModuleCoverage coreMods
      (VandVSpecification.Cone.implModules ++ [`VandVCore.Types])
      VandVSpecification.Cone.implBarrelModules)
  expectExceptErr "impl-cov-dup" "duplicate"
    (checkImplModuleCoverage coreMods
      (`VandVCore.Step :: VandVSpecification.Cone.implModules)
      VandVSpecification.Cone.implBarrelModules)
  let _ ← expectExceptOk "mods-imported-spec" (checkModulesImported "VandVSpecification" built env)
  expectExceptErr "mods-imported-empty" "zero modules" (checkModulesImported "Probe" #[] env)
  expectExceptErr "mods-imported-unimported" "is not imported in environment"
    (checkModulesImported "Probe" #[`VandVSpecification.UnimportedProbe] env)
  if VandVSpecification.Cone.exemptExecutables.contains `vandv then
    throwError "self-test failed (exemptExecutables): shipped vandv binary must not be exempt"
  let expectedDelivs := [`d1, `d2]
  let cStep : Implementation.Constant := ⟨`VandVCore.Step.Kernel, ``VandVCore.step⟩
  let cReplay : Implementation.Constant := ⟨`VandVCore.Step.Kernel, ``VandVCore.replaySnapshot⟩
  let goodReached :=
    [ (`d1, `vandv, cStep)
    , (`d2, `vandv, cReplay)
    , (`d1, `«vandv-core-smoke», cStep)
    , (`d2, `«vandv-core-smoke», cReplay) ]
  let _ ← expectExceptOk "exec-report-ok"
    (checkExecutedReport expectedDelivs VandVSpecification.Cone.expectedExecutedExes goodReached)
  expectExceptErr "exec-report-empty-delivs" "expectedDelivs is empty"
    (checkExecutedReport [] VandVSpecification.Cone.expectedExecutedExes [])
  expectExceptErr "exec-report-dup-delivs" "duplicate deliverable"
    (checkExecutedReport [`d1, `d1] VandVSpecification.Cone.expectedExecutedExes goodReached)
  expectExceptErr "exec-report-empty-exes" "expectedExecutedExes is empty"
    (checkExecutedReport expectedDelivs [] [])
  expectExceptErr "exec-report-dup-exes" "duplicate executable"
    (checkExecutedReport expectedDelivs [`vandv, `vandv] goodReached)
  expectExceptErr "exec-report-missing-vandv" "did not reach deliverable"
    (checkExecutedReport expectedDelivs VandVSpecification.Cone.expectedExecutedExes
      [(`d1, `«vandv-core-smoke», cStep), (`d2, `«vandv-core-smoke», cReplay)])
  expectExceptErr "exec-report-unexpected-exe" "unexpected executable"
    (checkExecutedReport expectedDelivs VandVSpecification.Cone.expectedExecutedExes
      [ (`d1, `vandv, cStep), (`d2, `vandv, cReplay)
      , (`d1, `«vandv-core-smoke», cStep), (`d2, `rogue, cReplay) ])
  expectExceptErr "exec-report-unexpected-deliv" "unexpected deliverable"
    (checkExecutedReport expectedDelivs VandVSpecification.Cone.expectedExecutedExes
      [ (`d1, `vandv, cStep), (`d3, `vandv, cReplay)
      , (`d1, `«vandv-core-smoke», cStep), (`d2, `«vandv-core-smoke», cReplay) ])
  expectExceptErr "exec-report-dup-pair-masks-missing" "duplicate (deliverable, executable) pair"
    (checkExecutedReport expectedDelivs VandVSpecification.Cone.expectedExecutedExes
      [ (`d1, `vandv, cStep), (`d1, `vandv, cStep)
      , (`d1, `«vandv-core-smoke», cStep), (`d2, `«vandv-core-smoke», cReplay) ])
  expectExceptErr "exec-report-missing-pair" "did not reach deliverable"
    (checkExecutedReport expectedDelivs VandVSpecification.Cone.expectedExecutedExes
      [ (`d1, `vandv, cStep)
      , (`d1, `«vandv-core-smoke», cStep), (`d2, `«vandv-core-smoke», cReplay) ])

def runGuardSelfTests (specPkg : Lake.Package) (built : Array Name) : MetaM Unit := do
  let env ← getEnv
  for realImpl in
      [ ``VandVCore.step
      , ``VandVCore.replaySnapshot
      , ``VandVCore.decodeRepoConfigEntries
      , ``VandVCore.sm1ObserveOccurrence
      , `VandVCore.Step.Kernel.matchStep ] do
    if VandVSpecification.Cone.isExcludedImplName realImpl then
      throwError "self-test failed (isExcludedImplName): real impl {realImpl} was falsely excluded"
  for auxImpl in
      [ `VandVCore.Step.Kernel.step.match_1
      , `VandVCore.Step.Kernel.step.match_1.splitter
      , `VandVCore.Step.Foo.mk
      , `VandVCore.Step.Foo.rec
      , `VandVCore.Step.Foo.casesOn
      , `VandVCore.Step.Foo.injEq
      , `VandVCore.Step.Foo.noConfusion
      , `VandVCore.Step.Foo.below
      , `VandVCore.Step.Foo.brecOn ] do
    unless VandVSpecification.Cone.isExcludedImplName auxImpl do
      throwError "self-test failed (isExcludedImplName): compiler helper {auxImpl} was not excluded"
  let impl ← implDecls env
  for keyDecl in [``VandVCore.step, ``VandVCore.replaySnapshot, ``VandVCore.decodeRepoConfigEntries] do
    unless impl.contains keyDecl do
      throwError "self-test failed (implDecls): expected {keyDecl} in extracted impl declarations"
  expectCoreErr "implDecls-empty" "no implementation modules" (implDeclsFrom env [] [])
  expectCoreErr "implDecls-unimported" "is not imported in environment"
    (implDeclsFrom env [`VandVCore.Step.MissingProbe] [])
  expectCoreErr "implDecls-empty-nonbarrel" "no implementation declarations found"
    (implDeclsFrom env [`VandVCore.Step] [])
  expectCoreErr "implDecls-barrel-only-zero-total" "zero total implementation declarations"
    (implDeclsFrom env [`VandVCore.Step] [`VandVCore.Step])
  let stepAndDec ← implDeclsFrom env [`VandVCore.Step, `VandVCore.Decoders] [`VandVCore.Step]
  if stepAndDec.isEmpty then
    throwError "self-test failed (implDecls): expected non-empty decls for Step barrel + Decoders"
  for marker in
      [ ``LeanIntent.Verdicts
      , ``LeanIntent.WitnessVerdicts
      , ``LeanIntent.HasCode
      , ``LeanIntent.ExactCode ] do
    let probeCi : ConstantInfo := .axiomInfo {
      name := `_SelfTest.CodeAuditMarker
      levelParams := []
      type := Expr.const marker []
      isUnsafe := false
    }
    unless hasCodeAuditTarget probeCi do
      throwError "self-test failed (hasCodeAuditTarget): marker {marker} was not detected"
  let nonTargetCi : ConstantInfo := .axiomInfo {
    name := `_SelfTest.NonCodeAudit
    levelParams := []
    type := Expr.const ``Nat []
    isUnsafe := false
  }
  if hasCodeAuditTarget nonTargetCi then
    throwError "self-test failed (hasCodeAuditTarget): ordinary Nat declaration was falsely matched"
  expectCoreErr "codeAudit-empty" "zero built specification modules" (collectCodeAuditTargets env #[])
  expectCoreErr "codeAudit-unimported" "is not imported in environment"
    (collectCodeAuditTargets env #[`VandVSpecification.UnimportedProbe])
  checkNoOwnersLogs #[]
  expectCoreErr "ownersLog-nonempty" "unexpected retired OwnersLog"
    (checkNoOwnersLogs #[`VandVSpecification.FakeOwnersLog])
  let builtDelivs ← Confirmation.Read.declaredIn built ``LeanIntent.Deliverable
  let required ← Required.Read.check built (Required.lakePackageId specPkg)
  checkRequiredMembershipWith expectedRequired builtDelivs required.theorems
  expectMetaErr "req-missing-deliv" "built deliverables mismatch"
    (checkRequiredMembershipWith expectedRequired
      #[``VandVSpecification.Deliverables.kernelStepDeliverable] required.theorems)
  expectMetaErr "req-extra-deliv" "built deliverables mismatch"
    (checkRequiredMembershipWith expectedRequired
      (builtDelivs.push `VandVSpecification.Deliverables.Extra) required.theorems)
  match expectedRequired with
  | (r1, d1, t1) :: (r2, d2, t2) :: rest =>
    expectMetaErr "req-dup-deliv" "duplicate deliverable"
      (checkRequiredMembershipWith ((r1, d1, t1) :: (r2, d1, t2) :: rest) builtDelivs required.theorems)
    expectMetaErr "req-dup-entry" "duplicate Required entry"
      (checkRequiredMembershipWith ((r1, d1, t1) :: (r1, d2, t2) :: rest) builtDelivs required.theorems)
    expectMetaErr "req-unexpected-entry" "unexpected Required entry"
      (checkRequiredMembershipWith expectedRequired builtDelivs
        ((`VandVSpecification.Required.Bogus, ⟨`VandVSpecification.Required, `VandVSpecification.Required.Bogus⟩) ::
          required.theorems))
    expectMetaErr "req-wrong-type" "does not have type LeanIntent.Required"
      (checkRequiredMembershipWith ((d1, d1, t1) :: (r2, d2, t2) :: rest) builtDelivs [])
    expectMetaErr "req-wrong-deliv" "is bound to wrong deliverable"
      (checkRequiredMembershipWith ((r1, d2, t1) :: (r2, d1, t2) :: rest) builtDelivs required.theorems)
    match t1 with
    | th :: _ =>
      expectMetaErr "req-dup-expected-thm" "duplicate theorem in expectedRequired"
        (checkRequiredMembershipWith ((r1, d1, th :: t1) :: (r2, d2, t2) :: rest)
          builtDelivs required.theorems)
    | [] => throwError "self-test setup failed: expected non-empty theorem list"
    match required.theorems with
    | firstThm :: otherThms =>
      expectMetaErr "req-missing-thm" "missing required theorem"
        (checkRequiredMembershipWith expectedRequired builtDelivs otherThms)
      expectMetaErr "req-unexpected-thm" "unexpected required theorem"
        (checkRequiredMembershipWith expectedRequired builtDelivs
          ((r1, ⟨`VandVSpecification.Adequacy, `VandVSpecification.Adequacy.UnexpectedThm⟩) ::
            required.theorems))
      expectMetaErr "req-count-mismatch" "required theorem count mismatch"
        (checkRequiredMembershipWith expectedRequired builtDelivs (firstThm :: required.theorems))
    | [] => throwError "self-test setup failed: expected non-empty required theorems"
  | _ => throwError "self-test setup failed: expected at least two Required entries"

def runSyntheticEnvSelfTests (impl : List Name) : MetaM Unit := do
  withoutModifyingEnv do
    let badAxName := `_SelfTest.BadAxiom
    let badOpName := `_SelfTest.BadOpaque
    let cleanName := `_SelfTest.CleanDef
    let sorryName := `_SelfTest.UsesSorry
    let badAxUserName := `_SelfTest.UsesBadAxiom
    let leakRecName := `_SelfTest.LeakingRecord
    let natExpr := Expr.const ``Nat []
    let zeroExpr := Expr.const ``Nat.zero []
    addDecl (.axiomDecl {
      name := badAxName
      levelParams := []
      type := natExpr
      isUnsafe := false
    })
    addDecl (.opaqueDecl {
      name := badOpName
      levelParams := []
      type := natExpr
      value := zeroExpr
      isUnsafe := false
      all := [badOpName]
    })
    addDecl (.defnDecl {
      name := cleanName
      levelParams := []
      type := natExpr
      value := zeroExpr
      hints := .abbrev
      safety := .safe
    })
    addDecl (.defnDecl {
      name := sorryName
      levelParams := []
      type := natExpr
      value := mkApp2 (Expr.const ``sorryAx [Level.one]) natExpr (Expr.const ``Bool.false [])
      hints := .abbrev
      safety := .safe
    })
    addDecl (.defnDecl {
      name := badAxUserName
      levelParams := []
      type := natExpr
      value := Expr.const badAxName []
      hints := .abbrev
      safety := .safe
    })
    addDecl (.defnDecl {
      name := leakRecName
      levelParams := []
      type := Expr.const ``VandVSpecification.Records.KernelStepFn []
      value := Expr.const ``VandVCore.step []
      hints := .abbrev
      safety := .safe
    })
    expectCoreErr "cone-leak" "a declaration of the implementation"
      (Cone.requireIndependent leakRecName impl)
    expectCoreErr "cone-empty-impl" "no declaration of the implementation"
      (Cone.requireIndependent ``VandVSpecification.Records.kernelStepRecord [])
    expectCoreErr "cone-unknown-impl" "has no declaration here"
      (Cone.requireIndependent ``VandVSpecification.Records.kernelStepRecord [`VandVCore.NoSuchImplDecl])
    let cleanCi ← getConstInfo cleanName
    let badAxCi ← getConstInfo badAxName
    let badOpCi ← getConstInfo badOpName
    let sorryCi ← getConstInfo sorryName
    checkConstantAxioms cleanName
    expectCoreErr "axiom-missing-const" "is missing from environment"
      (checkConstantAxioms `VandVSpecification.NonexistentConst)
    expectCoreErr "axiom-sorry" "disallowed axiom sorryAx" (checkConstantAxioms sorryName)
    expectCoreErr "axiom-custom" "disallowed axiom _SelfTest.BadAxiom"
      (checkConstantAxioms badAxUserName)
    let cleanCount ← auditModuleConstants `ProbeMod #[cleanCi] false
    unless cleanCount == 1 do
      throwError "self-test failed (auditModuleConstants): expected count 1, got {cleanCount}"
    let emptyBarrelCount ← auditModuleConstants `ProbeBarrel #[] true
    unless emptyBarrelCount == 0 do
      throwError "self-test failed (auditModuleConstants): expected count 0 for empty barrel, got {emptyBarrelCount}"
    expectCoreErr "mod-empty-nonbarrel" "discovered zero axiom targets"
      (auditModuleConstants `ProbeMod #[] false)
    expectCoreErr "mod-axiom-decl" "disallowed axiom declaration"
      (auditModuleConstants `ProbeMod #[badAxCi] false)
    expectCoreErr "mod-opaque-decl" "disallowed opaque declaration"
      (auditModuleConstants `ProbeMod #[badOpCi] false)
    expectCoreErr "barrel-axiom-decl" "disallowed axiom declaration"
      (auditModuleConstants `ProbeBarrel #[badAxCi] true)
    expectCoreErr "barrel-opaque-decl" "disallowed opaque declaration"
      (auditModuleConstants `ProbeBarrel #[badOpCi] true)
    expectCoreErr "barrel-sorry-decl" "disallowed axiom sorryAx"
      (auditModuleConstants `ProbeBarrel #[sorryCi] true)
    expectCoreErr "spec-axioms-empty" "zero built specification modules" (checkAxioms #[])
    expectCoreErr "spec-axioms-unimported" "is not imported in environment"
      (checkAxioms #[`VandVSpecification.UnimportedProbe])
    expectCoreErr "prod-axioms-empty" "zero production modules" (checkProdAxiomsWith [] [])
    expectCoreErr "prod-axioms-unimported" "is not imported in environment"
      (checkProdAxiomsWith [`VandVShell.UnimportedProbe] [])
    expectCoreErr "prod-axioms-barrel-as-nonbarrel" "discovered zero axiom targets"
      (checkProdAxiomsWith [`VandVShell] [])
    expectCoreErr "prod-axioms-barrel-only-zero-total" "zero total production axiom targets"
      (checkProdAxiomsWith [`VandVShell] [`VandVShell])
    let barrelPlusCli ← checkProdAxiomsWith [`VandVShell, `VandVCLI] [`VandVShell]
    if barrelPlusCli == 0 then
      throwError "self-test failed (checkProdAxiomsWith): expected positive decl count for VandVShell + VandVCLI"

def loadLibModules (pkgDir : System.FilePath) (libName : Name) : IO (Array Name) := do
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["query", "--json", s!"@/{libName}:modules"]
    cwd := some pkgDir
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lake query failed for {libName} in {pkgDir}:\n{out.stderr}"
  match Required.Read.queryModules out.stdout with
  | .ok ms =>
    if ms.isEmpty then
      throw <| IO.userError s!"lake query returned zero modules for {libName} in {pkgDir}"
    return ms
  | .error err => throw <| IO.userError s!"invalid lake module list for {libName}: {err}"

def loadPackages (cwd parentDir : System.FilePath) : IO (Lake.Package × Lake.Package) := do
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let some lean := lean? | throw <| IO.userError "Lake found no Lean installation"
  let some lake := lake? | throw <| IO.userError "Lake found no Lake installation"
  let lakeEnv ← match ← (Lake.Env.compute lake lean elan?).toBaseIO with
    | .ok e => pure e
    | .error err => throw <| IO.userError err
  let some parentPkg ← (Lake.loadPackage {
    lakeEnv, wsDir := parentDir, relConfigFile := "lakefile.toml", configLang? := some .toml
  }).toBaseIO
    | throw <| IO.userError s!"Lake could not load {parentDir / "lakefile.toml"}"
  let some specPkg ← (Lake.loadPackage {
    lakeEnv, wsDir := cwd, relConfigFile := "lakefile.toml", configLang? := some .toml
  }).toBaseIO
    | throw <| IO.userError s!"Lake could not load {cwd / "lakefile.toml"}"
  return (parentPkg, specPkg)

def runExecutableChild (sysroot : System.FilePath) (searchPath : System.SearchPath)
    (payload : String) : IO String := do
  let app ← IO.appPath
  let child ← IO.Process.spawn {
    cmd := app.toString
    args := #["--internal-worker-executable"]
    env := #[
      ("LEAN_SYSROOT", some sysroot.toString),
      ("LEAN_PATH", some (System.SearchPath.toString searchPath))
    ]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdin, child) ← child.takeStdin
  stdin.putStr payload
  stdin.flush
  let stdoutTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderr ← child.stderr.readToEnd
  let code ← child.wait
  let stdout ← IO.ofExcept stdoutTask.get
  unless code == 0 do
    let errDetail := stderr.trimAscii.toString
    let outDetail := stdout.trimAscii.toString
    let detail :=
      if !errDetail.isEmpty then errDetail
      else if !outDetail.isEmpty then outDetail
      else s!"executable worker exited with status {code}"
    throw <| IO.userError detail
  return stdout

def runWorkerSelfTests (transport : String → IO String) : MetaM Unit := do
  let cStep : Implementation.Constant := ⟨`VandVCore.Step.Kernel, ``VandVCore.step⟩
  let cReplay : Implementation.Constant := ⟨`VandVCore.Step.Kernel, ``VandVCore.replaySnapshot⟩
  let smokeReq : Execution.Request :=
    ⟨`«vandv-core-smoke», `VandVCoreSmoke.Main, [cStep, cReplay]⟩
  let smokeExe ← Execution.Read.inspectVia transport smokeReq
  let _ ← expectExceptOk "worker-validate-smoke" (Execution.validateResponse smokeReq smokeExe)
  unless smokeExe.entry && smokeExe.reaches.contains cStep && smokeExe.reaches.contains cReplay do
    throwError "self-test failed (worker-smoke): expected entry=true reaching step and replaySnapshot, got {repr smokeExe}"
  let bogusConst : Implementation.Constant := ⟨`VandVCore.Step.Kernel, `VandVCore.NoSuchImpl⟩
  let unreachedReq : Execution.Request :=
    ⟨`«vandv-core-smoke», `VandVCoreSmoke.Main, [bogusConst]⟩
  let unreachedExe ← Execution.Read.inspectVia transport unreachedReq
  let _ ← expectExceptOk "worker-validate-unreached"
    (Execution.validateResponse unreachedReq unreachedExe)
  unless unreachedExe.entry && unreachedExe.reaches.isEmpty do
    throwError "self-test failed (worker-unreached): expected empty reaches for unreached target, got {repr unreachedExe}"
  expectExceptErr "worker-validate-wrong-name" "expected"
    (Execution.validateResponse smokeReq { smokeExe with name := `wrongExe })
  expectExceptErr "worker-validate-no-entry" "without an entry point"
    (Execution.validateResponse smokeReq { smokeExe with entry := false })
  expectMetaErr "worker-malformed-payload" "malformed execution request payload"
    (liftM (m := IO) (transport "not-a-valid-request\n"))
  let missingReq : Execution.Request := ⟨`missingExe, `VandVCore.NoSuchExecutableRoot, []⟩
  expectMetaErr "worker-missing-root" "NoSuchExecutableRoot"
    (liftM (m := IO) (Execution.Read.inspectVia transport missingReq))

public unsafe def main (args : List String) : IO Unit := do
  if args == ["--internal-worker-executable"] then
    initSearchPath (← findSysroot)
    Execution.Read.runExecutableWorker
    return
  let selfTest ←
    match args with
    | [] => pure false
    | ["--self-test"] => pure true
    | _ => throw <| IO.userError s!"Usage: spec-check [--self-test] (unexpected arguments: {args})"
  let cwd ← IO.currentDir
  let parentDir := cwd / ".."
  let (parentPkg, specPkg) ← loadPackages cwd parentDir
  let sysroot ← findSysroot
  initSearchPath sysroot [specPkg.leanLibDir, parentPkg.leanLibDir]
  let workerSearchPath ← searchPathRef.get
  let transport := runExecutableChild sysroot workerSearchPath
  enableInitializersExecution
  unless selfTest do
    ioOfExcept (checkPackageLibraryGlobs specPkg `VandVSpecification)
    ioOfExcept (checkPackageLibraryGlobs parentPkg `VandVCore)
    ioOfExcept (checkPackageLibraryGlobs parentPkg `VandVShell)
    ioOfExcept (checkPackageLibraryGlobs parentPkg `VandVCLI)
  let built ← loadLibModules cwd `VandVSpecification
  let coreMods ← loadLibModules parentDir `VandVCore
  let shellMods ← loadLibModules parentDir `VandVShell
  let cliMods ← loadLibModules parentDir `VandVCLI
  let prodMods := shellMods ++ cliMods
  let mods := dedupImports [coreMods, prodMods, built]
  let env ← importModules mods {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<check>", fileMap := default }
  if selfTest then
    let _ ← (Meta.MetaM.run' (do
      runScopeSelfTests parentPkg specPkg built coreMods prodMods
      runGuardSelfTests specPkg built
      runWorkerSelfTests transport
      let impl ← implDecls (← getEnv)
      runSyntheticEnvSelfTests impl
    : Meta.MetaM Unit)).toIO ctx { env := env }
    IO.println "spec-check --self-test ok: all scope-boundary, glob, cone, CodeAudit, OwnersLog, Required, worker-isolation, and axiom/opaque negative-mutation probes passed"
    return
  ioOfExcept (checkSpecModules built)
  ioOfExcept (checkProdModuleCoverage prodMods VandVSpecification.Cone.prodAuditModules
    VandVSpecification.Cone.prodBarrelModules)
  ioOfExcept (checkImplModuleCoverage coreMods VandVSpecification.Cone.implModules
    VandVSpecification.Cone.implBarrelModules)
  ioOfExcept (checkModulesImported "VandVSpecification" built env)
  ioOfExcept (checkModulesImported "VandVShell/VandVCLI" prodMods env)
  ioOfExcept (checkModulesImported "VandVCore" coreMods env)
  let exes := Execution.lakeExecutables parentPkg
  let ((implCountDecls, auditCount, axCount, prodAxCount, implCount, reqCount, casesCount, execCount), _) ←
      (Meta.MetaM.run' (do
    let impl ← implDecls (← getEnv)
    for recName in VandVSpecification.Cone.specRecordNames do
      Cone.requireIndependent recName impl
    let auditTargets ← collectCodeAuditTargets (← getEnv) built
    for tgt in auditTargets do
      CodeAudit.requireCodes tgt
    let ownersLogs ← Confirmation.Read.declaredIn built ``LeanIntent.OwnersLog
    checkNoOwnersLogs ownersLogs
    let implemented ← Implementation.Read.check built
    unless implemented.findings.isEmpty do
      throwError "implementation findings: {repr implemented.findings}"
    unless implemented.awaiting.isEmpty do
      throwError "deliverables still awaiting implementation: {repr implemented.awaiting}"
    unless implemented.implementations.length == VandVSpecification.Cone.specRecordNames.length do
      throwError "implementation count mismatch: expected {VandVSpecification.Cone.specRecordNames.length}, got {implemented.implementations.length}"
    let required ← Required.Read.check built (Required.lakePackageId specPkg)
    unless required.findings.isEmpty do
      throwError "required-theorems findings:\n{"\n".intercalate (required.findings.map (·.message))}"
    unless required.deferredO2Run.isEmpty do
      throwError "deliverables still defer O2Run: {repr required.deferredO2Run}"
    unless required.unprovedComparisons.isEmpty do
      throwError "deliverables have unproved comparison directions: {repr required.unprovedComparisons}"
    unless required.casesComparisons.length == VandVSpecification.Cone.specRecordNames.length do
      throwError "expected {VandVSpecification.Cone.specRecordNames.length} concrete-cases blind comparisons, got {required.casesComparisons.length}"
    let builtDelivs ← Confirmation.Read.declaredIn built ``LeanIntent.Deliverable
    checkRequiredMembershipWith expectedRequired builtDelivs required.theorems
    let executed ← Execution.Read.checkStrictWith built exes (Execution.Read.inspectVia transport)
      VandVSpecification.Cone.exemptExecutables
    unless executed.findings.isEmpty do
      throwError "execution findings: {repr executed.findings}"
    unless executed.notRun.isEmpty do
      throwError "deliverables not claimed by any executable: {repr executed.notRun}"
    match checkExecutedReport builtDelivs.toList VandVSpecification.Cone.expectedExecutedExes
        executed.reached with
    | .ok () => pure ()
    | .error msg => throwError "{msg}"
    let axCount ← checkAxioms built
    let prodAxCount ← checkProdAxioms
    pure (impl.length, auditTargets.length, axCount, prodAxCount,
      implemented.implementations.length, required.theorems.length,
      required.casesComparisons.length, executed.reached.length)
    : Meta.MetaM (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))).toIO ctx { env := env }
  IO.println s!"spec-check ok: records={VandVSpecification.Cone.specRecordNames.length} impl_excluded={implCountDecls} code_audited={auditCount} implemented={implCount} required_theorems={reqCount} blind_case_comparisons={casesCount} executed={execCount} axiom_checked={axCount} prod_decls_checked={prodAxCount}"
