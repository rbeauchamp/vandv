module

public import VandVSpecification.Adequacy
public import VandVSpecification.BlindComparison

@[expose] public section

namespace VandVSpecification.Required

open LeanIntent
open VandVSpecification.Adequacy
open VandVSpecification.BlindComparison
open VandVSpecification.Explanations
open VandVSpecification.Deliverables
open VandVSpecification.Implementation

noncomputable def kernelStepRequired : LeanIntent.Required kernelStepDeliverable where
  o2 := kernelStep_o2
  o2Run := .proved kernelStep_o2Run
  o3 := kernelStep_o3
  o4 := kernelStep_o4
  freedom := KernelStepFreedom
  o5 := kernelStep_o5
  comparison := kernelStepBlindComparison
  additional :=
    [ ⟨kernelStep_not_o5_eq⟩
    , ⟨kernelStep_rejectAll_fails⟩
    , ⟨kernelStep_idempAll_fails⟩
    , ⟨kernelStep_noop_fails⟩
    , ⟨kernelStep_rejects_unattended_minting⟩
    , ⟨kernelStep_verify_nogo_isolates_sm1⟩
    , ⟨kernelStep_expired_deferral_never_reactivates⟩
    , ⟨kernelStep_idempotent_effect_noop⟩
    , ⟨kernelStep_clean_set_bypasses_reserved_debt⟩
    , ⟨kernelStep_author_resweep_rejects_non_resweepable⟩
    , ⟨kernelStep_orphan_reap_rejects_held_lock⟩
    , ⟨impl_o2_noUnattendedOwnerAuthority⟩
    , ⟨impl_o3_authorFixerSeparation⟩
    , ⟨impl_o4_irreversibleDeferralExpiry⟩
    , ⟨impl_o5_falsifiedEliminationNoDefer⟩
    , ⟨impl_o6_sameChangeSiblingDeadlockFreedom⟩
    , ⟨impl_o7_verifyNoGoZeroFindingSM1Isolation⟩
    , ⟨impl_o8_cleanNoSurfaceApprovalClearsVerifyRecheck⟩
    , ⟨impl_o9_idempotentEffectSettlement⟩
    , ⟨impl_o10_neutralizationFailClosed⟩
    , ⟨impl_o11_cleanSetImmunity⟩
    , ⟨impl_o12_nonOwnerProgressWitness⟩
    , ⟨impl_o13_closedDefectLandingInvariant⟩
    , ⟨impl_o14_custodyAndPrePushAttestationSafety⟩
    , ⟨impl_o15_noPrematureSM1Mutation⟩
    , ⟨impl_o16_multiChangeBatchRecurrence⟩
    , ⟨impl_o17_authorResweepFailClosed⟩
    , ⟨impl_o18_orphanReapFailClosed⟩
    , ⟨kernelStep_meets⟩
    , ⟨kernelStep_fulfilled⟩
    , ⟨kernelStep_refines⟩ ]

noncomputable def replaySnapshotRequired : LeanIntent.Required replaySnapshotDeliverable where
  o2 := replaySnapshot_o2
  o2Run := .proved replaySnapshot_o2Run
  o3 := replaySnapshot_o3
  o4 := replaySnapshot_o4
  freedom := ReplaySnapshotFreedom
  o5 := replaySnapshot_o5
  comparison := replaySnapshotBlindComparison
  additional :=
    [ ⟨replaySnapshot_not_o5_eq⟩
    , ⟨replaySnapshot_rejectAll_fails⟩
    , ⟨replaySnapshot_acceptAll_fails⟩
    , ⟨replaySnapshot_init_roundtrip⟩
    , ⟨replaySnapshot_rejects_corrupt_header⟩
    , ⟨replaySnapshot_tail_advances_seq⟩
    , ⟨impl_o1_replaySnapshotEquivalence⟩
    , ⟨replaySnapshot_meets⟩
    , ⟨replaySnapshot_fulfilled⟩
    , ⟨replaySnapshot_refines⟩ ]

end VandVSpecification.Required
