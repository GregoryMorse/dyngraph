module
public import LayerRefinedProductionPrefixSelection
public import LayerPlainProductionSelectionSizes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Every allowed physical target is a selected placement, including
selected cone targets. The bound is not just the fresh-free count. -/
theorem layer_refined_production_literal_target_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (source : F) :
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes source)
      (LayerCurrentSourcePhysical plan selected regimes source)).elements.length ≤
      selectionSize (sumListing cones frees).elements selected := by
  rw [layer_current_source_normal_target_count]
  have bound := selection_size_bound (layerNextTargetListing cones frees selected).elements
    (fun target => LevelPhysicalNode plan.ret target.val ∧
      LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes source target)
  simpa only [layerNextTargetListing, selection_size_listing] using bound

theorem layer_refined_production_previous_packet_target_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) :
    selectionSize (layerNextTargetListing cones frees selected).elements
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimePreviousOpen (regimes target)) ≤
      selectionSize (sumListing cones frees).elements selected := by
  simpa only [layerNextTargetListing, selection_size_listing] using
    selection_size_bound (layerNextTargetListing cones frees selected).elements
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimePreviousOpen (regimes target))

theorem layer_refined_production_older_packet_target_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) :
    selectionSize (layerNextTargetListing cones frees selected).elements
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimeOlderOpen (regimes target)) ≤
      selectionSize (sumListing cones frees).elements selected := by
  simpa only [layerNextTargetListing, selection_size_listing] using
    selection_size_bound (layerNextTargetListing cones frees selected).elements
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimeOlderOpen (regimes target))

theorem layer_refined_production_literal_return_guard (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (source : F) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes source) = true →
      layerSelectionReturnBit plan selected = true := by
  intro eligible
  obtain ⟨ret, named, chosen, _⟩ :=
    (layer_current_source_return_eligible plan selected regimes source).mp eligible
  exact (layer_selection_return_bit_at plan selected ret named).mpr chosen

theorem layer_refined_production_old_shot_return_guard (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (oldSource source : F) (shot : value.returnShots oldSource ≠ 0) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected.val regimes source) = false := by
  have placed : LayerReturnPlaced plan :=
    Classical.byContradiction (fun absent => shot ((returns.shots oldSource).2 absent))
  obtain ⟨ret, named, active⟩ := placed
  exact layer_current_placed_return_ineligible plan selected.val selected.property.1 regimes source ret named active


variable {G : Type}

/-- The literal cardinality bounds become the production's numerical
bounds as soon as the explicitly checked selection key matches. -/
theorem layer_refined_production_numeric_target_bound (cones : FiniteListing C)
    (frees : FiniteListing G) (plan : LayerPrefixPlan C G) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C G // selected.val v} → LayerIncomingRegime) (source : G)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected.val regimes source)
      (LayerCurrentSourcePhysical plan selected.val regimes source)).elements.length ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn := by
  have size := layer_plain_selected_target_size_key cones frees plan selected chosen fresh pickedReturn keyMatch
  have literal := layer_refined_production_literal_target_bound cones frees plan selected.val regimes source
  have cardinal : selectionSize (sumListing cones frees).elements selected.val =
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    (selection_size_listing (sumListing cones frees) selected.val).symm.trans size
  rw [← cardinal]
  exact literal

theorem layer_refined_production_numeric_previous_target_bound (cones : FiniteListing C)
    (frees : FiniteListing G) (plan : LayerPrefixPlan C G) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C G // selected.val v} → LayerIncomingRegime)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    selectionSize (layerNextTargetListing cones frees selected.val).elements
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimePreviousOpen (regimes target)) ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn := by
  have size := layer_plain_selected_target_size_key cones frees plan selected chosen fresh pickedReturn keyMatch
  have cardinal : selectionSize (sumListing cones frees).elements selected.val =
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    (selection_size_listing (sumListing cones frees) selected.val).symm.trans size
  rw [← cardinal]
  exact layer_refined_production_previous_packet_target_bound cones frees plan selected.val regimes

theorem layer_refined_production_numeric_older_target_bound (cones : FiniteListing C)
    (frees : FiniteListing G) (plan : LayerPrefixPlan C G) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C G // selected.val v} → LayerIncomingRegime)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    selectionSize (layerNextTargetListing cones frees selected.val).elements
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimeOlderOpen (regimes target)) ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn := by
  have size := layer_plain_selected_target_size_key cones frees plan selected chosen fresh pickedReturn keyMatch
  have cardinal : selectionSize (sumListing cones frees).elements selected.val =
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    (selection_size_listing (sumListing cones frees) selected.val).symm.trans size
  rw [← cardinal]
  exact layer_refined_production_older_packet_target_bound cones frees plan selected.val regimes

theorem layer_refined_production_numeric_return_guard (frees : FiniteListing G)
    (plan : LayerPrefixPlan C G) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C G // selected.val v} → LayerIncomingRegime) (source : G)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected.val regimes source) = true →
      pickedReturn = true := by
  intro eligible
  have returnMatch : layerSelectionReturnBit plan selected.val = pickedReturn :=
    congrArg (fun key : LayerRawSelectionParameter C => key.fst.snd) keyMatch
  exact returnMatch.symm.trans
    (layer_refined_production_literal_return_guard plan selected.val regimes source eligible)


end ReducibleFlow.Formal

