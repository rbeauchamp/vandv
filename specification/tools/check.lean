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

def implDecls (env : Environment) : CoreM (List Name) := do
  let mut acc : List Name := []
  for modName in VandVSpecification.Cone.implModules do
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
    if modCount == 0 then
      throwError "no implementation declarations found in {modName}"
  return acc.reverse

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
      , ``kernelStep_not_o5_eq
      , ``kernelStep_rejectAll_fails
      , ``kernelStep_idempAll_fails
      , ``kernelStep_noop_fails
      , ``kernelStep_rejects_unattended_minting
      , ``kernelStep_verify_nogo_isolates_sm1
      , ``kernelStep_expired_deferral_never_reactivates
      , ``kernelStep_idempotent_effect_noop
      , ``kernelStep_clean_set_bypasses_reserved_debt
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

def checkRequiredMembership (built : Array Name)
    (actual : List (Name × Implementation.Constant)) : MetaM Unit := do
  let expectedEntries := expectedRequired.map Prod.fst
  let expectedDelivs := expectedRequired.map (·.2.1)
  unless expectedDelivs.Nodup do
    throwError "duplicate deliverable in expectedRequired"
  let builtDelivs ← Confirmation.Read.declaredIn built ``LeanIntent.Deliverable
  unless (builtDelivs.qsort Name.lt).toList == (expectedDelivs.toArray.qsort Name.lt).toList do
    throwError "built deliverables mismatch expectedRequired deliverables"
  for (r, _) in actual do
    unless expectedEntries.contains r do
      throwError "unexpected Required entry in report: {r}"
  for (reqName, delivName, expectedThms) in expectedRequired do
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

def checkAxioms (built : Array Name) : CoreM Nat := do
  let env ← getEnv
  let targets := specCheckTargets env
  if targets.isEmpty then
    throwError "discovered zero VandVSpecification axiom targets"
  for n in targets do
    checkConstantAxioms n
  for modName in built do
    let some modIdx := env.getModuleIdx? modName
      | throwError "built specification module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    for ci in modData.constants do
      match ci with
      | .defnInfo _ | .thmInfo _ =>
        checkConstantAxioms ci.name
      | .axiomInfo _ =>
        throwError "disallowed axiom declaration {ci.name} in {modName}"
      | .opaqueInfo _ =>
        throwError "disallowed opaque declaration {ci.name} in {modName}"
      | _ => pure ()
  pure targets.length

def checkProdAxioms : CoreM Nat := do
  let env ← getEnv
  let mut audited := 0
  for modName in VandVSpecification.Cone.prodAuditModules do
    let some modIdx := env.getModuleIdx? modName
      | throwError "production module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    let mut modCount := 0
    for ci in modData.constants do
      match ci with
      | .defnInfo _ | .thmInfo _ =>
        checkConstantAxioms ci.name
        modCount := modCount + 1
      | .axiomInfo _ =>
        throwError "disallowed axiom declaration {ci.name} in {modName}"
      | .opaqueInfo _ =>
        throwError "disallowed opaque declaration {ci.name} in {modName}"
      | _ => pure ()
    if modCount == 0 then
      throwError "discovered zero axiom targets in {modName}"
    audited := audited + modCount
  pure audited

def hasCodeAuditTarget (ci : ConstantInfo) : Bool :=
  let consts := ci.type.getUsedConstants
  consts.contains ``LeanIntent.Verdicts ||
    consts.contains ``LeanIntent.WitnessVerdicts ||
    consts.contains ``LeanIntent.HasCode ||
    consts.contains ``LeanIntent.ExactCode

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

public unsafe def main (args : List String) : IO Unit := do
  unless args.isEmpty do
    throw <| IO.userError s!"unexpected spec-check arguments: {args}"
  let cwd ← IO.currentDir
  let parentDir := cwd / ".."
  let (parentPkg, specPkg) ← loadPackages cwd parentDir
  initSearchPath (← findSysroot) [specPkg.leanLibDir, parentPkg.leanLibDir]
  enableInitializersExecution
  let built ← loadLibModules cwd `VandVSpecification
  let exes := Execution.lakeExecutables parentPkg
  let mods : Array Import :=
    #[ { module := `VandVCore, importAll := true }
     , { module := `VandVShell, importAll := true }
     , { module := `VandVCLI, importAll := true }
     , { module := `VandVCLI.Main, importAll := true }
     , { module := `VandVSpecification, importAll := true } ]
  let env ← importModules mods {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<check>", fileMap := default }
  let ((implCountDecls, auditCount, axCount, prodAxCount, implCount, reqCount, casesCount, execCount), _) ←
      (Meta.MetaM.run' (do
    let impl ← implDecls (← getEnv)
    for recName in VandVSpecification.Cone.specRecordNames do
      Cone.requireIndependent recName impl
    let auditTargets := env.constants.fold (init := []) fun acc n ci =>
      let userName := privateToUserName n
      if userName.toString.startsWith "VandVSpecification." && !userName.isInternal &&
          hasCodeAuditTarget ci then
        n :: acc
      else acc
    for tgt in auditTargets do
      CodeAudit.requireCodes tgt
    let ownersLogs ← Confirmation.Read.declaredIn built ``LeanIntent.OwnersLog
    unless ownersLogs.isEmpty do
      throwError "unexpected retired OwnersLog declaration(s) in built specification: {ownersLogs.toList}"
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
    checkRequiredMembership built required.theorems
    let executed ← Execution.Read.checkStrict built exes VandVSpecification.Cone.exemptExecutables
    unless executed.findings.isEmpty do
      throwError "execution findings: {repr executed.findings}"
    unless executed.notRun.isEmpty do
      throwError "deliverables not claimed by any executable: {repr executed.notRun}"
    unless executed.reached.length == VandVSpecification.Cone.specRecordNames.length do
      throwError "execution count mismatch: expected {VandVSpecification.Cone.specRecordNames.length}, got {executed.reached.length}"
    unless executed.reached.all (fun (_, exe, _) => exe == `«vandv-core-smoke») do
      throwError "unexpected executable in execution report: {repr executed.reached}"
    let axCount ← checkAxioms built
    let prodAxCount ← checkProdAxioms
    pure (impl.length, auditTargets.length, axCount, prodAxCount,
      implemented.implementations.length, required.theorems.length,
      required.casesComparisons.length, executed.reached.length)
    : Meta.MetaM (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))).toIO ctx { env := env }
  IO.println s!"spec-check ok: records={VandVSpecification.Cone.specRecordNames.length} impl_excluded={implCountDecls} code_audited={auditCount} implemented={implCount} required_theorems={reqCount} blind_case_comparisons={casesCount} executed={execCount} axiom_checked={axCount} prod_decls_checked={prodAxCount}"
