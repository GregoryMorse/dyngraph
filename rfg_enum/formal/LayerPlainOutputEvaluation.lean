module
public import LayerPlainOutputTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

theorem weighted_table_append_observation {K : Type u}
    (first second : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (first ++ second) observe =
      weightedTableObservation first observe + weightedTableObservation second observe := by
  simp only [weightedTableObservation, List.map_append, List.sum_append]

theorem weighted_table_flatmap_observation {K : Type u} {I : Type w}
    (indices : List I) (table : I → FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (indices.flatMap table) observe =
      (indices.map (fun index => weightedTableObservation (table index) observe)).sum := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
    change weightedTableObservation (table index ++ rest.flatMap table) observe =
      weightedTableObservation (table index) observe +
        (rest.map (fun next => weightedTableObservation (table next) observe)).sum
    rw [weighted_table_append_observation, ih]

theorem weighted_table_pushforward_append {K : Type u} {J : Type w}
    (mapping : K → J) (first second : FiniteWeightedTable K) :
    weightedTablePushforward mapping (first ++ second) =
      weightedTablePushforward mapping first ++ weightedTablePushforward mapping second := by
  exact List.map_append

theorem weighted_table_pushforward_flatmap {K : Type u} {J : Type w} {I : Type u}
    (mapping : K → J) (indices : List I) (table : I → FiniteWeightedTable K) :
    weightedTablePushforward mapping (indices.flatMap table) =
      indices.flatMap (fun index => weightedTablePushforward mapping (table index)) := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
    change weightedTablePushforward mapping (table index ++ rest.flatMap table) =
      weightedTablePushforward mapping (table index) ++
        rest.flatMap (fun next => weightedTablePushforward mapping (table next))
    rw [weighted_table_pushforward_append, ih]

open Classical

/-- All concrete continuation lengths through an explicit finite cap.
This remains a semantic table, not a claimed fast implementation. -/
noncomputable def layerFuturePlainBoundedOutputTable (cones : FiniteListing C) (frees : FiniteListing F)
    (bound : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  (finListing (bound + 1)).elements.flatMap (fun layers =>
    layerFuturePlainOutputTable cones frees layers.val plan value)

theorem layer_future_plain_bounded_output_lookup (cones : FiniteListing C) (frees : FiniteListing F)
    (bound : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerFuturePlainBoundedOutputTable cones frees bound plan value) key =
      layerFuturePlainBoundedTable cones frees bound plan value key := by
  unfold layerFuturePlainBoundedOutputTable weightedTableLookup layerFuturePlainBoundedTable
  rw [weighted_table_flatmap_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro layers _
  exact layer_future_plain_output_lookup cones frees layers.val plan value key

theorem layer_future_plain_bounded_output_relative (cones : FiniteListing C) (frees : FiniteListing F)
    (bound : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    layerFuturePlainBoundedOutputTable cones frees bound plan value =
      weightedTablePushforward (layerPlainKeyShift (layerTrackedPlainKey frees value))
        (layerFuturePlainBoundedOutputTable cones frees bound plan (layerRelativePlainValue value)) := by
  unfold layerFuturePlainBoundedOutputTable
  rw [weighted_table_pushforward_flatmap]
  apply congrArg (fun table => (finListing (bound + 1)).elements.flatMap table)
  funext layers
  exact layer_future_plain_output_table_relative cones frees layers.val plan value

/-- The bound is the already proved placement measure: no future
longer than this cap can exist. -/
noncomputable def layerFuturePlainCompleteOutputTable (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  layerFuturePlainBoundedOutputTable cones frees
    (layerPlacementRemaining (sumListing cones frees) plan.position) plan value

theorem layer_future_plain_complete_output_lookup (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerFuturePlainCompleteOutputTable cones frees plan value) key =
      layerFuturePlainEvaluation cones frees plan value key :=
  layer_future_plain_bounded_output_lookup cones frees _ plan value key

theorem layer_future_plain_complete_relative_compact_shift (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones frees plan value key =
      weightedTableLookup
        (weightedTableCompact (weightedTablePushforward (layerPlainKeyShift (layerTrackedPlainKey frees value))
          (weightedTableCompact
            (layerFuturePlainCompleteOutputTable cones frees plan (layerRelativePlainValue value))))) key := by
  rw [weighted_table_compact_pushforward_compact_lookup, weighted_table_compact_lookup]
  unfold layerFuturePlainCompleteOutputTable
  rw [← layer_future_plain_bounded_output_relative]
  exact (layer_future_plain_bounded_output_lookup cones frees _ plan value key).symm

end ReducibleFlow.Formal

