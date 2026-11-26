module
public import LayerNextIncomingProfile
public import LayerPrefixSourceEligibility

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def LayerNextProfiles (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) :=
  fun target : {v : Sum C F // selected v} => layerNextIncomingProfile plan target.val

theorem layer_next_first_regime_no_forced (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (unplaced : ∀ v, selected v → plan.position v = 0)
    (ready : LayerNextFocusReady plan selected)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected) regimes)
    (target : {v : Sum C F // selected v}) (first : regimes target = .first) :
    ∀ c, ¬ (LayerNextProfiles plan selected target).forced c := by
  have active := enabled target
  rw [first] at active
  have same := layer_next_incoming_profile_actual plan selected unplaced ready target
  have actualFirst : (layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready)
      (layerPrefixNextTarget plan selected unplaced ready target)).first = true := by
    rw [same]
    exact active
  have noForced := layer_prefix_first_no_forced (layerPrefixNextPlan plan selected unplaced ready)
    (layerPrefixNextTarget plan selected unplaced ready target) actualFirst
  rw [same] at noForced
  exact noForced

theorem layer_next_previous_source_allowed (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (f : F) (active : 0 < plan.position (.inr f)) (previous : plan.position (.inr f) = plan.depth)
    (ordinary : plan.ret ≠ some f) (target : {v : Sum C F // selected v}) :
    LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target ↔
      layerRegimePreviousOpen (regimes target) := by
  cases shape : regimes target with
  | first => simp [LayerRegimeFreeAllowed, shape, layerRegimePreviousOpen]
  | unconstrained direct =>
    simp [LayerRegimeFreeAllowed, LayerNextProfiles, layerNextIncomingProfile, shape,
      layerRegimePreviousOpen, active, ordinary]
  | pinned direct =>
    simp [LayerRegimeFreeAllowed, LayerNextProfiles, layerNextIncomingProfile, shape,
      layerRegimePreviousOpen, previous]
    omega
  | singleton => simp [LayerRegimeFreeAllowed, shape, layerRegimePreviousOpen]

theorem layer_next_older_source_allowed (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (f : F) (active : 0 < plan.position (.inr f)) (older : plan.position (.inr f) < plan.depth)
    (ordinary : plan.ret ≠ some f) (target : {v : Sum C F // selected v}) :
    LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target ↔
      layerRegimeOlderOpen (regimes target) := by
  have notPrevious : plan.position (.inr f) ≠ plan.depth := by omega
  cases shape : regimes target with
  | first => simp [LayerRegimeFreeAllowed, shape, layerRegimeOlderOpen]
  | unconstrained direct =>
    simp [LayerRegimeFreeAllowed, LayerNextProfiles, layerNextIncomingProfile, shape,
      layerRegimeOlderOpen, active, ordinary]
  | pinned direct =>
    simp [LayerRegimeFreeAllowed, LayerNextProfiles, layerNextIncomingProfile, shape,
      layerRegimeOlderOpen, active, ordinary, notPrevious]
  | singleton => simp [LayerRegimeFreeAllowed, shape, layerRegimeOlderOpen]

theorem layer_next_unplaced_source_never_allowed (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (unplaced : plan.position (.inr f) = 0) (target : {v : Sum C F // selected v}) :
    ¬ LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target := by
  intro allowed
  have active := allowed.1.1
  change 0 < plan.position (.inr f) at active
  omega

theorem layer_next_return_source_never_allowed (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) (isReturn : plan.ret = some f)
    (target : {v : Sum C F // selected v}) :
    ¬ LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target :=
  fun allowed => allowed.1.2 isReturn

noncomputable def layerNextTargetListing (cones : FiniteListing C) (frees : FiniteListing F)
    (selected : Sum C F → Prop) : FiniteListing {v : Sum C F // selected v} :=
  subtypeListing (sumListing cones frees) selected

theorem layer_next_regime_source_rows_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected) regimes)
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected) → Int) :
    ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected) frees
      (LayerNextProfiles plan selected) regimes).elements.map (fun config => weight config.val)).sum =
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected)
        (LayerNextProfiles plan selected) regimes).elements.map (fun rows =>
          weight (freeMatrixToRegimeConfiguration (LayerNextProfiles plan selected) regimes enabled
            (layer_next_first_regime_no_forced plan selected unplaced ready regimes enabled)
            (regimeSourceRowsToMatrix (LayerNextProfiles plan selected) regimes rows)).val)).sum :=
  layer_regime_configuration_source_rows_sum frees (layerNextTargetListing cones frees selected)
    (LayerNextProfiles plan selected) regimes enabled
    (layer_next_first_regime_no_forced plan selected unplaced ready regimes enabled) weight

/-- Actual next-target neighborhoods have exactly the signed source-row
expansion used by the DP, for any edge/direct/return-key weight. -/
theorem layer_next_enabled_source_row_sieve (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected) → Int) :
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected)
      (LayerNextProfiles plan selected)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected) regimes.val *
          ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected)
            (LayerNextProfiles plan selected) regimes.val).elements.map (fun rows =>
              weight (freeMatrixToRegimeConfiguration (LayerNextProfiles plan selected) regimes.val regimes.property
                (layer_next_first_regime_no_forced plan selected unplaced ready regimes.val regimes.property)
                (regimeSourceRowsToMatrix (LayerNextProfiles plan selected) regimes.val rows)).val)).sum)).sum =
      ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected) frees
        (LayerNextProfiles plan selected)).elements.map (fun config => weight config.val)).sum := by
  have original := layer_enabled_regime_weighted_sieve (layerNextTargetListing cones frees selected)
    frees (LayerNextProfiles plan selected) weight
  refine Eq.trans ?_ original
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  exact congrArg (fun subtotal => layerRegimeAssignmentSign
    (layerNextTargetListing cones frees selected) regimes.val * subtotal)
    (layer_next_regime_source_rows_sum cones frees plan selected unplaced ready regimes.val regimes.property weight).symm

end ReducibleFlow.Formal

