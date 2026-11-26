module
public import LayerRefinedProductionChildRequests

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Updated memo correctness is required only on the ACTUAL finite request
support, rather than on arbitrary descending-child subtype values. -/
theorem layer_refined_production_child_requests_exact_on_support [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C)
    (query : LayerRefinedProductionDescendingChild cones focus ownerWidth parent →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth)
    (requests : FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth parent))
    (queryExact : ∀ entry, entry ∈ requests → ∀ memo, LayerRefinedProductionMemoValid cones focus ownerWidth memo →
      LayerRefinedProductionTableExact cones focus ownerWidth entry.fst.val.fst entry.fst.property.1
        (query entry.fst memo).fst ∧
        LayerRefinedProductionMemoValid cones focus ownerWidth (query entry.fst memo).snd)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth)
    (memoValid : LayerRefinedProductionMemoValid cones focus ownerWidth memo) :
    (∀ key histogram, weightedTableObservation
      (layerRefinedProductionChildRequests cones focus ownerWidth parent query requests memo).fst
      (layerRefinedProductionOutputTest key histogram) =
    weightedTableObservation requests
      (layerRefinedProductionRecursiveChildObservation cones focus ownerWidth parent key histogram)) ∧
    LayerRefinedProductionMemoValid cones focus ownerWidth
      (layerRefinedProductionChildRequests cones focus ownerWidth parent query requests memo).snd := by
  induction requests generalizing memo with
  | nil => exact ⟨fun _ _ => rfl, memoValid⟩
  | cons entry rest ih =>
    have current := queryExact entry List.mem_cons_self memo memoValid
    have suffix := ih (fun next present nextMemo nextValid =>
      queryExact next (List.mem_cons.mpr (Or.inr present)) nextMemo nextValid)
      (query entry.fst memo).snd current.2
    constructor
    · intro key histogram
      change weightedTableObservation
        (weightedTableScale entry.snd
          (weightedTablePushforward (layerRefinedProductionOutputShift entry.fst.val.snd)
            (query entry.fst memo).fst) ++
          (layerRefinedProductionChildRequests cones focus ownerWidth parent query rest
            (query entry.fst memo).snd).fst) (layerRefinedProductionOutputTest key histogram) =
        entry.snd * layerRefinedProductionRecursiveChildObservation cones focus ownerWidth parent
          key histogram entry.fst + weightedTableObservation rest
            (layerRefinedProductionRecursiveChildObservation cones focus ownerWidth parent key histogram)
      rw [weighted_table_observation_append, weighted_table_scale_observation,
        layer_refined_production_full_output_shift_lookup, suffix.1 key histogram]
      apply congrArg (fun total => entry.snd * total + weightedTableObservation rest
        (layerRefinedProductionRecursiveChildObservation cones focus ownerWidth parent key histogram))
      apply layer_plain_shift_lookup_congr
      intro leaf
      exact current.1 leaf histogram
    · exact suffix.2

end ReducibleFlow.Formal

