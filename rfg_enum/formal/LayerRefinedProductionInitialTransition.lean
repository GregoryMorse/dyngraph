module
public import LayerRefinedProductionRelativeChildLookup
public import LayerRefinedProductionPrefixRoot
public import LayerPlainProductionInitialRootFields

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- The first phase places the selected nodes using only root edges.
The virtual return is kept outside the physical class dictionary. -/
def layerRefinedProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) :
    LayerRefinedProductionCacheData C × (Nat × Nat × Bool) :=
  (layerRefinedProductionCacheNext cache chosen fresh [] pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))

theorem layer_refined_production_initial_child_valid (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    LayerRefinedProductionCacheValid cones focus ownerWidth
      (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn).fst := by
  have decreases := layer_refined_production_cache_next_decreases cones focus cache chosen fresh []
    pickedReturn legal
  constructor
  · exact layer_refined_production_cache_next_plain_valid focus cache valid.plain
      chosen fresh [] pickedReturn legal
  · intro entry member; cases member
  · exact List.Pairwise.nil
  · intro entry member; cases member
  · have bound := valid.remainingBound
    exact Nat.le_trans (Nat.le_of_lt decreases) bound
  · intro entry member; cases member

/-- Erased proofs make the first transition usable by the decreasing
recursive evaluator, just like each noninitial dictionary entry. -/
def layerRefinedProductionInitialChild (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) : LayerRefinedProductionDescendingChild cones focus ownerWidth cache :=
  ⟨layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn,
    layer_refined_production_initial_child_valid cones focus ownerWidth cache valid chosen fresh
      pickedReturn legal,
    layer_refined_production_cache_next_decreases cones focus cache chosen fresh [] pickedReturn legal⟩

theorem layer_refined_production_initial_signed_root_step (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (first : plan.depth = 0)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected value key histogram =
      layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerRawTrackedNext cones frees plan selected
          (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value) key histogram := by
  unfold layerFutureRefinedSignedStep
  rw [layer_next_signed_rows_sum_good]
  exact layer_next_first_weighted_sum cones frees plan selected.val selected.property.1
    selected.property.2.1 first (fun config =>
      layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerRawTrackedNext cones frees plan selected config value) key histogram)

theorem layer_refined_production_initial_source_counters (plan : LayerPrefixPlan C F)
    (first : plan.depth = 0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) :
    ∀ source, value.degree source = 0 ∧ value.returnShots source = 0 := by
  intro source
  exact idle source (Or.inl (layer_refined_production_root_position_zero plan first (.inr source)))

theorem layer_refined_production_initial_older_empty (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth = 0) (selected : LayerNextSelection plan) :
    (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements = [] := by
  apply List.length_eq_zero_iff.mp
  rw [layerRefinedProductionCohortSourceListing, selection_size_listing]
  apply (selection_size_zero_iff_absent frees _).mpr
  intro source older
  have placed := (layer_refined_production_next_older_source plan selected source).mp older
  exact placed.2 (layer_refined_production_root_cohort plan first (.inr source))

/-- The singleton literal first configuration has the exact numerical
successor representation, idle counters and return-shot invariant. -/
theorem layer_refined_production_initial_child_state (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (first : plan.depth = 0)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    let after := layerRawTrackedNext cones frees plan selected
      (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value
    LayerRefinedProductionPrefixRep frees (layerSelectionSuccessor plan selected) after
      (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn).fst ∧
    LayerIdleSourceCounterInvariant (layerSelectionSuccessor plan selected) after ∧
    LayerReturnCounterInvariant (layerSelectionSuccessor plan selected) after := by
  dsimp only
  have zero := layer_refined_production_initial_source_counters plan first value idle
  have afterZero : ∀ source,
      (layerRawTrackedNext cones frees plan selected
        (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value).degree source = 0 ∧
      (layerRawTrackedNext cones frees plan selected
        (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value).returnShots source = 0 := by
    intro source
    rw [layer_plain_root_only_degree, layer_plain_root_only_return_shots]
    exact zero source
  refine ⟨?_, fun source _ => afterZero source, ?_⟩
  · apply layer_refined_production_child_prefix_rep frees plan selected value _ cache rep
      chosen fresh pickedReturn keyMatch []
    · exact fun source _ => afterZero source
    · intro output
      rw [layer_refined_production_initial_older_empty frees plan first selected]
      rfl
  · exact layer_raw_return_counter_invariant_next cones frees plan selected
      (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) value returns

end ReducibleFlow.Formal

