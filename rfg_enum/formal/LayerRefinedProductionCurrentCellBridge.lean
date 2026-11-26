module
public import LayerRefinedProductionClassSequence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerRefinedCurrentTargetCount (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (f : F) : Nat :=
  (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected.val regimes f)
    (LayerCurrentSourcePhysical plan selected.val regimes f)).elements.length

theorem layer_refined_current_effective_eligibility (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old) (f : F) :
    layerRefinedProductionReturnEligible (layerDegreePositiveBit (old.returnShots f))
      (singleReturnEligible (LayerCurrentSourcePhysical plan selected.val regimes f)) =
      singleReturnEligible (LayerCurrentSourcePhysical plan selected.val regimes f) := by
  cases bit : layerDegreePositiveBit (old.returnShots f) with
  | false => simp [layerRefinedProductionReturnEligible]
  | true =>
    have shot : old.returnShots f ≠ 0 := of_decide_eq_true bit
    obtain ⟨r, named, active⟩ := layer_refined_return_flag_implies_placed plan old valid f shot
    have ineligible := layer_current_placed_return_ineligible plan selected.val selected.property.1
      regimes f r named active
    simp [layerRefinedProductionReturnEligible, ineligible]

/-- A supported literal degree cell becomes a legal numerical cell.
The old-shot exclusion follows from return placement, not an extra
assumption imposed on successor states. -/
noncomputable def layerRefinedCurrentNumericCell (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (support : layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f cell ≠ 0) :
    LayerRefinedProductionDegreeCell (layerRefinedCurrentTargetCount cones frees plan selected regimes f)
      (layerDegreePositiveBit (old.returnShots f))
      (singleReturnEligible (LayerCurrentSourcePhysical plan selected.val regimes f)) := by
  refine ⟨cell, ?_⟩
  intro shooting
  have allowed := layer_refined_degree_cell_return_permitted cones frees plan selected regimes f cell support shooting
  refine ⟨?_, allowed⟩
  cases bit : layerDegreePositiveBit (old.returnShots f) with
  | false => rfl
  | true =>
    have effective := layer_refined_current_effective_eligibility plan selected regimes old valid f
    rw [bit, allowed] at effective
    change false = true at effective
    cases effective

theorem layer_refined_current_numeric_cell_coefficient (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (support : layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f cell ≠ 0) :
    layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f cell =
      layerRefinedProductionDegreeCellWeight
        (layerRefinedCurrentNumericCell cones frees plan selected regimes old valid f cell support) := by
  have allowed := layer_refined_degree_cell_return_permitted cones frees plan selected regimes f cell support
  simp only [layerCurrentDegreeCellCoefficient, layerOutgoingDegreeCoefficient, if_pos allowed]
  rfl

theorem layer_refined_small_shot_as_bit (count : Nat) (bound : count ≤ 1) :
    bitValue (layerDegreePositiveBit count) = count := by
  have alternatives : count = 0 ∨ count = 1 := by omega
  rcases alternatives with zero | one
  · rw [zero]
    rfl
  · rw [one]
    rfl

theorem layer_refined_current_numeric_cell_shot_update (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (support : layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f cell ≠ 0) :
    old.returnShots f + bitValue cell.snd =
      bitValue (layerRefinedProductionDegreeCellClass (old.degree f)
        (layerDegreePositiveBit (old.returnShots f))
        (layerRefinedCurrentNumericCell cones frees plan selected regimes old valid f cell support)).snd := by
  have added := layer_refined_production_cell_shot_add
    (layerRefinedCurrentNumericCell cones frees plan selected regimes old valid f cell support)
  rw [layer_refined_small_shot_as_bit _ (valid.shots f).1] at added
  exact added.symm

theorem layer_refined_current_degree_shot_query_shift (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (direct : Nat) (returnDirect : Bool) (key : Nat × Nat × Bool) :
    layerRefinedRelativeQuery (layerTrackedReturnIndegree frees old)
      (layerPlainKeyShift
        (direct, (frees.elements.map (fun f => bitValue (cells f).snd)).sum, returnDirect) key) =
      layerPlainKeyShift (direct, 0, returnDirect)
        (layerRefinedRelativeQuery
          (layerTrackedReturnIndegree frees
            (layerCurrentDegreeValues cones frees plan selected regimes old cells)) key) := by
  rw [layer_refined_degree_values_shot_total]
  exact layer_refined_relative_query_shift _ _ _ _ _

end ReducibleFlow.Formal

