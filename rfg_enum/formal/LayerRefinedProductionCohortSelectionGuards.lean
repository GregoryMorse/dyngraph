module
public import LayerRefinedProductionPrefixPlainInterfaces

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_cohort_previous_numeric_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected = layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn := by
  rw [layerRefinedProductionCohortTargetListing, selection_size_listing]
  exact layer_refined_production_numeric_previous_target_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch

theorem layer_refined_production_cohort_older_numeric_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected = layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn := by
  rw [layerRefinedProductionCohortTargetListing, selection_size_listing]
  exact layer_refined_production_numeric_older_target_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch

/-- This guard does not require a nonempty cohort. It follows from the
actual selected return target even when that cohort has no sources. -/
theorem layer_refined_production_cohort_numeric_return_guard (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (cohort : LayerPlacementCohort)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected = layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort = true → pickedReturn = true := by
  intro eligible
  obtain ⟨ret, named, picked, _⟩ := of_decide_eq_true eligible
  have actual := (layer_selection_return_bit_at plan selected.val ret named).mpr picked
  have same : layerSelectionReturnBit plan selected.val = pickedReturn :=
    congrArg (fun key : LayerRawSelectionParameter C => key.fst.snd) keyMatch
  exact same.symm.trans actual

end ReducibleFlow.Formal

