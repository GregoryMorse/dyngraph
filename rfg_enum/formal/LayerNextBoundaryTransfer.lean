module
public import LayerNextSourceRows
public import LayerPrefixBoundaryCases

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_next_depth_zero_no_forced (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (unplaced : ∀ v, selected v → plan.position v = 0)
    (ready : LayerNextFocusReady plan selected) (depthZero : plan.depth = 0)
    (target : {v : Sum C F // selected v}) :
    ∀ c, ¬ (LayerNextProfiles plan selected target).forced c := by
  have same := layer_next_incoming_profile_actual plan selected unplaced ready target
  have actualFirst : (layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready)
      (layerPrefixNextTarget plan selected unplaced ready target)).first = true := by
    rw [same]
    simp [layerNextIncomingProfile, depthZero]
  have absent := layer_prefix_first_no_forced (layerPrefixNextPlan plan selected unplaced ready)
    (layerPrefixNextTarget plan selected unplaced ready target) actualFirst
  rw [same] at absent
  exact absent

theorem layer_next_first_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (depthZero : plan.depth = 0)
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected) → Int) :
    ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected) frees
      (LayerNextProfiles plan selected)).elements.map (fun config => weight config.val)).sum =
        weight (layerRootOnlyConfiguration (LayerNextProfiles plan selected)) := by
  apply layer_first_configuration_weighted_sum
  · intro target
    simp [LayerNextProfiles, layerNextIncomingProfile, depthZero]
  · exact layer_next_depth_zero_no_forced plan selected unplaced ready depthZero

theorem layer_next_no_previous_target_cancellation (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (later : 0 < plan.depth)
    (noPreviousFree : ∀ f, ¬ (0 < plan.position (.inr f) ∧ plan.position (.inr f) = plan.depth))
    (target : {v : Sum C F // selected v})
    (noForcedPrevious : ¬ LayerForcedPrevious (LayerNextProfiles plan selected target))
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected) → Int) :
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected)
      (LayerNextProfiles plan selected)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected) regimes.val *
          ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected) frees
            (LayerNextProfiles plan selected) regimes.val).elements.map
              (fun config => weight config.val)).sum)).sum = 0 := by
  apply layer_no_previous_target_signed_zero _ _ _ target
  · simp [LayerNextProfiles, layerNextIncomingProfile, Nat.ne_of_gt later]
  · exact noForcedPrevious
  · exact noPreviousFree

theorem layer_next_free_target_no_forced_previous (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (target : {v : Sum C F // selected v}) (f : F)
    (freeTarget : target.val = .inr f) :
    ¬ LayerForcedPrevious (LayerNextProfiles plan selected target) := by
  rintro ⟨c, forced, _⟩
  change (match target.val with | .inl t => plan.focus c = some t | .inr _ => False) at forced
  rw [freeTarget] at forced
  exact forced

/-- When no previous-layer ordinary free exists, selecting any fresh
free or the return gives a zero signed next-layer contribution. -/
theorem layer_next_unfed_free_target_cancellation (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (later : 0 < plan.depth)
    (noPreviousFree : ∀ f, ¬ (0 < plan.position (.inr f) ∧ plan.position (.inr f) = plan.depth))
    (target : {v : Sum C F // selected v}) (f : F) (freeTarget : target.val = .inr f)
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected) → Int) :
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected)
      (LayerNextProfiles plan selected)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected) regimes.val *
          ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected) frees
            (LayerNextProfiles plan selected) regimes.val).elements.map
              (fun config => weight config.val)).sum)).sum = 0 :=
  layer_next_no_previous_target_cancellation cones frees plan selected later noPreviousFree target
    (layer_next_free_target_no_forced_previous plan selected target f freeTarget) weight

end ReducibleFlow.Formal

