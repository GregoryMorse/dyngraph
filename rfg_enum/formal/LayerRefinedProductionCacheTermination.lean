module
public import LayerRefinedProductionCacheData

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_refined_production_cache_remaining_balance (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    layerRefinedProductionCacheRemaining cones cache =
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn +
        layerRefinedProductionCacheRemaining cones
          (layerRefinedProductionCacheNext cache chosen fresh merged pickedReturn) :=
  layer_plain_cache_remaining_balance cones focus (layerRefinedProductionCachePlain cache)
    chosen fresh (layerRefinedProductionPlainCounts merged) pickedReturn legal

theorem layer_refined_production_cache_next_decreases (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    layerRefinedProductionCacheRemaining cones
      (layerRefinedProductionCacheNext cache chosen fresh merged pickedReturn) <
        layerRefinedProductionCacheRemaining cones cache :=
  layer_plain_cache_next_decreases cones focus (layerRefinedProductionCachePlain cache)
    chosen fresh (layerRefinedProductionPlainCounts merged) pickedReturn legal

def LayerRefinedProductionCacheSuccessor (focus : C → Option C)
    (current next : LayerRefinedProductionCacheData C) : Prop :=
  ∃ chosen fresh merged pickedReturn,
    LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain current)
      chosen fresh pickedReturn ∧
      next = layerRefinedProductionCacheNext current chosen fresh merged pickedReturn

theorem layer_refined_production_cache_successor_decreases (cones : FiniteListing C)
    (focus : C → Option C) (current next : LayerRefinedProductionCacheData C)
    (step : LayerRefinedProductionCacheSuccessor focus current next) :
    layerRefinedProductionCacheRemaining cones next < layerRefinedProductionCacheRemaining cones current := by
  obtain ⟨chosen, fresh, merged, pickedReturn, legal, rfl⟩ := step
  exact layer_refined_production_cache_next_decreases cones focus current
    chosen fresh merged pickedReturn legal

/-- Termination is derived from placement depletion, not from a fuel
bound or an assumption about a chosen semantic future. -/
theorem layer_refined_production_cache_accessible (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerRefinedProductionCacheData C) :
    Acc (fun next current => LayerRefinedProductionCacheSuccessor focus current next) cache := by
  have all : ∀ n current, layerRefinedProductionCacheRemaining cones current = n →
      Acc (fun next previous => LayerRefinedProductionCacheSuccessor focus previous next) current := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current size
      apply Acc.intro
      intro next step
      have decreases := layer_refined_production_cache_successor_decreases cones focus current next step
      have smaller : layerRefinedProductionCacheRemaining cones next < n := by omega
      exact ih (layerRefinedProductionCacheRemaining cones next) smaller next rfl
  exact all (layerRefinedProductionCacheRemaining cones cache) cache rfl

theorem layer_refined_production_cache_well_founded (cones : FiniteListing C) (focus : C → Option C) :
    WellFounded (fun (next current : LayerRefinedProductionCacheData C) =>
      LayerRefinedProductionCacheSuccessor focus current next) :=
  ⟨layer_refined_production_cache_accessible cones focus⟩

theorem layer_refined_production_cache_next_plain_valid (focus : C → Option C)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache))
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain
      (layerRefinedProductionCacheNext cache chosen fresh merged pickedReturn)) :=
  layer_plain_cache_next_valid focus (layerRefinedProductionCachePlain cache) valid
    chosen fresh (layerRefinedProductionPlainCounts merged) pickedReturn legal

theorem layer_refined_production_cache_next_not_first (focus : C → Option C)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (merged : LayerRefinedProductionClasses) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    ¬ LayerPlainProductionCacheFirst (layerRefinedProductionCachePlain
      (layerRefinedProductionCacheNext cache chosen fresh merged pickedReturn)) :=
  layer_plain_cache_next_not_first focus (layerRefinedProductionCachePlain cache)
    chosen fresh (layerRefinedProductionPlainCounts merged) pickedReturn legal

theorem layer_refined_production_cache_remaining_zero (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) :
    layerRefinedProductionCacheRemaining cones cache = 0 ↔
      LayerPlainProductionCacheTerminal (layerRefinedProductionCachePlain cache) :=
  layer_plain_cache_remaining_zero cones (layerRefinedProductionCachePlain cache)

end ReducibleFlow.Formal

