module
public import LayerRefinedProductionPrefixPlainCache
public import LayerPlainProductionSelectionDomain
public import LayerPlainProductionCacheSpecification

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_refined_production_prefix_selection_realized (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    (∃ selected : LayerNextSelection plan,
      layerFreshSelectionKey frees plan selected = layerPlainProductionSelectionKey chosen fresh pickedReturn) ↔
      LayerPlainProductionSelectionSpec plan.focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn := by
  have actual := layer_plain_production_selection_realized_iff frees plan value idle
    (layer_refined_production_prefix_plain_population_guard frees plan value idle cache rep)
    chosen fresh pickedReturn
  rw [← layer_refined_production_prefix_plain_cache frees plan value idle cache rep] at actual
  exact actual

/-- The numerical selection guard is a consequence of the actual
nonempty legal selection and its checked key, not a new assumption. -/
theorem layer_refined_production_prefix_actual_selection_legal (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (selected : LayerNextSelection plan) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    LayerPlainProductionSelectionSpec plan.focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn :=
  (layer_refined_production_prefix_selection_realized frees plan value idle cache rep chosen fresh pickedReturn).mp
    ⟨selected, keyMatch⟩

theorem layer_refined_production_prefix_terminal_projection (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    LayerPlainProductionCacheTerminal (layerRefinedProductionCachePlain cache) ↔
      LayerPlainProductionTerminal (layerPlainCountStateOfPlan frees plan value) := by
  rw [layer_refined_production_prefix_plain_cache frees plan value idle cache rep]
  exact layer_plain_actual_cache_terminal _
    (layer_refined_production_prefix_plain_population_guard frees plan value idle cache rep)

theorem layer_refined_production_prefix_first_projection (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value)) :
    LayerPlainProductionCacheFirst (layerRefinedProductionCachePlain cache) ↔ plan.depth = 0 := by
  have guard := layer_refined_production_prefix_plain_population_guard frees plan value idle cache rep
  rw [layer_refined_production_prefix_plain_cache frees plan value idle cache rep]
  exact (layer_plain_actual_cache_first _ guard).trans (layer_plain_production_first_iff _ guard occupied)

theorem layer_refined_production_prefix_root_occupied (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (root : plan.depth = 0) :
    LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value) := Or.inl root

/-- Reachability supplies the first-phase invariant at every actual
nonempty successor; artificial empty historical layers are excluded. -/
theorem layer_refined_production_prefix_successor_occupied (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (value : LayerTrackedValues F) :
    LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (layerSelectionSuccessor plan selected) value) :=
  layer_plain_actual_nonempty_successor_occupied frees plan selected value

end ReducibleFlow.Formal


