module
public import LayerPlainProductionCacheConePacket

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- The terminal escape exponent is the older positive physical
population. Virtual-return and newest physical nodes have degree zero. -/
theorem layer_plain_count_positive_physical_count (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    selectionSize (layerPlainCountFreeListing state).elements
      (fun f => (layerPlainCountValues state).degree f ≠ 0) =
        (layerPlainProductionCacheData state).olderPhysical true := by
  classical
  have mask :
      (fun f : LayerPlainCountFree state => decide ((layerPlainCountValues state).degree f ≠ 0)) =
        (fun f => (layerPlainCountFreeTag state f).snd) := by
    funext f
    exact layer_plain_count_free_positive state f
  rw [selection_size_computable_filter, mask]
  change ((numericPopulationIndexListing layerPlainMergedSourceTagListing state.populations).elements.filter
    (fun f => (numericPopulationIndexTag layerPlainMergedSourceTagListing state.populations f).snd)).length = _
  rw [numeric_population_index_marked_count layerPlainMergedSourceTagListing state.populations Prod.snd]
  have unplacedZero := layer_plain_guard_physical_unplaced_positive_zero state guard
  have previousZero := layer_plain_guard_physical_previous_positive_zero state guard
  change state.populations ((.unplaced, false), true) = 0 at unplacedZero
  change state.populations ((.previous, false), true) = 0 at previousZero
  simp [numericPopulationMarkedCount, layerPlainMergedSourceTagListing, productListing, listProduct,
    layerPlacementCohortListing, boolListing, unplacedZero, previousZero,
    layer_plain_guard_virtual_positive_zero state guard] <;> rfl

def layerPlainProductionCacheTerminalWeight (cache : LayerPlainProductionCacheData C) : Nat :=
  2 ^ cache.olderPhysical true

theorem layer_plain_cache_terminal_weight_exact (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerTrackedPlainTerminalWeight (layerPlainCountFreeListing state) (layerPlainCountValues state) =
      layerPlainProductionCacheTerminalWeight (layerPlainProductionCacheData state) := by
  unfold layerTrackedPlainTerminalWeight layerPlainProductionCacheTerminalWeight
  rw [layer_plain_count_positive_physical_count state guard]

theorem layer_plain_count_relative_key_zero (state : LayerPlainCountState C) :
    layerTrackedPlainKey (layerPlainCountFreeListing state) (layerPlainCountValues state) =
      (0, 0, false) := by
  simp [layerTrackedPlainKey, layerPlainCountValues, layerTrackedReturnIndegree, sum_map_zero_weights]

def layerPlainProductionCacheTerminalTable (cache : LayerPlainProductionCacheData C) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  [((0, 0, false), (layerPlainProductionCacheTerminalWeight cache : Int))]

theorem layer_plain_cache_terminal_output_lookup (cache : LayerPlainProductionCacheData C)
    (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionCacheTerminalTable cache) key =
      if (0, 0, false) = key then (layerPlainProductionCacheTerminalWeight cache : Int) else 0 := by
  by_cases same : (0, 0, false) = key <;>
    simp [layerPlainProductionCacheTerminalTable, weightedTableLookup, weightedTableObservation, same]

/-- The numeric terminal predicate places every literal cone and free
vertex, rather than only declaring the remaining measure zero. -/
theorem layer_plain_cache_terminal_positions (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (terminal : LayerPlainProductionCacheTerminal (layerPlainProductionCacheData state)) :
    ∀ node, 0 < (layerPlainCountPlan state).position node := by
  classical
  have zero : layerPlacementRemaining (sumListing cones (layerPlainCountFreeListing state))
      (layerPlainCountPlan state).position = 0 := by
    rw [layer_plain_cache_actual_remaining cones state guard]
    exact (layer_plain_cache_remaining_zero cones _).mpr terminal
  intro node
  by_cases unplaced : (layerPlainCountPlan state).position node = 0
  · have positive := finite_listing_positive
      (subtypeListing (sumListing cones (layerPlainCountFreeListing state))
        (fun v => (layerPlainCountPlan state).position v = 0)) ⟨node, unplaced⟩
    rw [selection_size_listing] at positive
    change 0 < layerPlacementRemaining (sumListing cones (layerPlainCountFreeListing state))
      (layerPlainCountPlan state).position at positive
    omega
  · omega

/-- The executable singleton terminal output agrees with the actual
zero-layer semantic table. The terminal predicate is proved sufficient
for the completed-placement token to exist. -/
theorem layer_plain_cache_terminal_zero_future (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (terminal : LayerPlainProductionCacheTerminal (layerPlainProductionCacheData state))
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing state) 0
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
        weightedTableLookup (layerPlainProductionCacheTerminalTable (layerPlainProductionCacheData state)) key := by
  classical
  have placed := layer_plain_cache_terminal_positions cones state guard terminal
  rw [layer_plain_cache_terminal_output_lookup]
  unfold layerFuturePlainTable
  change ((layerCompletedPlacementListing (layerPlainCountPlan state)).elements.map
    (fun _ => if layerTrackedPlainKey (layerPlainCountFreeListing state) (layerPlainCountValues state) = key
      then (layerTrackedPlainTerminalWeight (layerPlainCountFreeListing state) (layerPlainCountValues state) : Int)
      else 0)).sum = _
  rw [layer_plain_count_relative_key_zero, layer_plain_cache_terminal_weight_exact state guard]
  unfold layerCompletedPlacementListing
  have sum := weighted_subtype_sum_integer
    (⟨[PUnit.unit], by simp, by intro token; cases token; simp⟩ : FiniteListing PUnit.{u + 1})
    (fun _ => ∀ node, 0 < (layerPlainCountPlan state).position node)
    (fun _ => if (0, 0, false) = key then
      (layerPlainProductionCacheTerminalWeight (layerPlainProductionCacheData state) : Int) else 0)
  simpa [placed] using sum

/-- At the terminal phase the complete semantic evaluation has cap
zero, so the singleton output is the whole result, not a truncation. -/
theorem layer_plain_cache_terminal_complete_evaluation (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (terminal : LayerPlainProductionCacheTerminal (layerPlainProductionCacheData state))
    (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing state)
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
        weightedTableLookup (layerPlainProductionCacheTerminalTable (layerPlainProductionCacheData state)) key := by
  unfold layerFuturePlainEvaluation
  rw [layer_plain_cache_actual_remaining cones state guard,
    (layer_plain_cache_remaining_zero cones _).mpr terminal]
  change layerFuturePlainTable cones (layerPlainCountFreeListing state) 0
    (layerPlainCountPlan state) (layerPlainCountValues state) key + 0 = _
  rw [Int.add_zero]
  exact layer_plain_cache_terminal_zero_future cones state guard terminal key

theorem layer_plain_cache_terminal_complete_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (terminal : LayerPlainProductionCacheTerminal cache) (key : Nat × Nat × Bool) :
    layerPlainProductionCacheCompleteSpec cones focus acyclic cache valid key =
      weightedTableLookup (layerPlainProductionCacheTerminalTable cache) key := by
  let state := layerPlainProductionCanonicalState cones focus acyclic cache valid
  have same : layerPlainProductionCacheData state = cache :=
    layer_plain_canonical_state_cache_exact cones focus acyclic cache valid
  have actualTerminal : LayerPlainProductionCacheTerminal (layerPlainProductionCacheData state) := by
    rw [same]
    exact terminal
  have result := layer_plain_cache_terminal_complete_evaluation cones state
    (layer_plain_canonical_state_population_guard cones focus acyclic cache valid) actualTerminal key
  rw [same] at result
  exact result

end ReducibleFlow.Formal

