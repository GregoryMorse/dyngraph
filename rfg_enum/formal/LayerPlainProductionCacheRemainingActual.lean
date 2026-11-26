module
public import LayerPlainProductionCacheNextValidity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_plain_count_unplaced_free_mask (state : LayerPlainCountState C) :
    (fun f : LayerPlainCountFree state =>
      decide ((layerPlainCountPlan state).position (.inr f) = 0)) =
        (fun f => decide ((layerPlainCountFreeTag state f).fst.fst = .unplaced)) := by
  funext f
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← layer_placement_cohort_unplaced, layer_plain_count_free_cohort]

/-- The literal canonical free-vertex count reduces to u plus the
pending-return indicator, including zero-population classes. -/
theorem layer_plain_count_unplaced_free_count (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    selectionSize (layerPlainCountFreeListing state).elements
      (fun f => (layerPlainCountPlan state).position (.inr f) = 0) =
        (layerPlainProductionCacheData state).unplacedPhysical +
          (if (layerPlainProductionCacheData state).returnStatus = 1 then 1 else 0) := by
  classical
  rw [selection_size_computable_filter, layer_plain_count_unplaced_free_mask]
  change ((numericPopulationIndexListing layerPlainMergedSourceTagListing state.populations).elements.filter
    (fun f => decide ((numericPopulationIndexTag layerPlainMergedSourceTagListing state.populations f).fst.fst =
      .unplaced))).length = _
  rw [numeric_population_index_marked_count layerPlainMergedSourceTagListing state.populations
    (fun tag => decide (tag.fst.fst = .unplaced))]
  have total :
      numericPopulationMarkedCount layerPlainMergedSourceTagListing state.populations
        (fun tag => decide (tag.fst.fst = .unplaced)) =
          state.populations ((.unplaced, false), false) +
          state.populations ((.unplaced, false), true) +
          state.populations ((.unplaced, true), false) +
          state.populations ((.unplaced, true), true) := by
    simp [numericPopulationMarkedCount, layerPlainMergedSourceTagListing, productListing, listProduct,
      layerPlacementCohortListing, boolListing, Nat.add_assoc]
  have physicalZero := layer_plain_guard_physical_unplaced_positive_zero state guard
  change state.populations ((.unplaced, false), true) = 0 at physicalZero
  have virtualZero := layer_plain_guard_virtual_positive_zero state guard .unplaced
  rw [total, physicalZero, virtualZero]
  simp only [Nat.add_zero]
  change layerPlainPhysicalPopulation state .unplaced false + layerPlainVirtualCohortCount state .unplaced =
    layerPlainPhysicalPopulation state .unplaced false + (if layerPlainReturnStatus state = 1 then 1 else 0)
  rw [layer_plain_pending_population_from_status state guard]

theorem layer_plain_count_unplaced_cone_mask (state : LayerPlainCountState C) :
    (fun c => decide (state.conePosition c = 0)) =
      (fun c => !((layerPlainProductionCacheData state).previousCones c ||
        (layerPlainProductionCacheData state).olderCones c)) := by
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have unplaced := layer_plain_production_cone_unplaced state c
  cases previous : (layerPlainProductionCacheData state).previousCones c <;>
    cases older : (layerPlainProductionCacheData state).olderCones c <;>
    simpa [previous, older] using unplaced

/-- Cache depletion is the actual number of unplaced vertices in the
count-state plan, not an unrelated abstract termination potential. -/
theorem layer_plain_cache_actual_remaining (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlacementRemaining (sumListing cones (layerPlainCountFreeListing state))
      (layerPlainCountPlan state).position =
        layerPlainProductionCacheRemaining cones (layerPlainProductionCacheData state) := by
  classical
  have freeCount := layer_plain_count_unplaced_free_count state guard
  rw [selection_size_computable_filter] at freeCount
  unfold layerPlacementRemaining
  rw [selection_size_computable_filter]
  simp only [sumListing, List.filter_append, List.filter_map, List.length_append, List.length_map]
  change (cones.elements.filter (fun c => decide (state.conePosition c = 0))).length +
    ((layerPlainCountFreeListing state).elements.filter
      (fun f => decide ((layerPlainCountPlan state).position (.inr f) = 0))).length = _
  rw [layer_plain_count_unplaced_cone_mask, freeCount]
  unfold layerPlainProductionCacheRemaining
  exact (Nat.add_assoc _ _ _).symm

theorem layer_plain_cache_canonical_remaining [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    let state := layerPlainProductionCanonicalState cones focus acyclic cache valid
    layerPlacementRemaining (sumListing cones (layerPlainCountFreeListing state))
      (layerPlainCountPlan state).position = layerPlainProductionCacheRemaining cones cache := by
  dsimp only
  rw [layer_plain_cache_actual_remaining cones _
    (layer_plain_canonical_state_population_guard cones focus acyclic cache valid),
    layer_plain_canonical_state_cache_exact]

end ReducibleFlow.Formal

