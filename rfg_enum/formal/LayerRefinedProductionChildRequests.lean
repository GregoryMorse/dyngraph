module
public import LayerRefinedProductionMemoCache

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- One memo is threaded through all signed child requests. Each child
table is shifted and scaled once; later requests reuse the updated memo. -/
def layerRefinedProductionChildRequests (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (query : LayerRefinedProductionDescendingChild cones focus ownerWidth parent →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth parent) →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth
  | [], memo => ([], memo)
  | entry :: rest, memo =>
      let queried := query entry.fst memo
      let suffix := layerRefinedProductionChildRequests cones focus ownerWidth parent query rest queried.snd
      (weightedTableScale entry.snd
        (weightedTablePushforward (layerRefinedProductionOutputShift entry.fst.val.snd) queried.fst) ++
          suffix.fst, suffix.snd)

noncomputable def layerRefinedProductionRecursiveChildObservation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat)
    (child : LayerRefinedProductionDescendingChild cones focus ownerWidth parent) : Int :=
  layerPlainProductionShiftLookup child.val.snd key
    (fun leaf => weightedTableObservation
      (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst child.property.1)
      (layerRefinedProductionOutputTest leaf histogram))

theorem layer_refined_production_recursive_table_equation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionRecursiveTable cones focus ownerWidth cache valid)
      (layerRefinedProductionOutputTest key histogram) =
    weightedTableObservation (layerRefinedProductionZeroTable cones cache)
      (layerRefinedProductionOutputTest key histogram) +
    weightedTableObservation (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid)
      (layerRefinedProductionRecursiveChildObservation cones focus ownerWidth cache key histogram) := by
  rw [layerRefinedProductionRecursiveTable, weighted_table_compact_observation,
    weighted_table_observation_append, weighted_table_bind_observation]
  apply congrArg (fun total => weightedTableObservation (layerRefinedProductionZeroTable cones cache)
    (layerRefinedProductionOutputTest key histogram) + total)
  apply weighted_table_observation_congr
  intro child
  exact layer_refined_production_full_output_shift_lookup _ child.val.snd key histogram

/-- Every child result and the updated memo are exact for any valid
incoming memo, including repeated requests and negative signed weights. -/
theorem layer_refined_production_child_requests_exact [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C)
    (query : LayerRefinedProductionDescendingChild cones focus ownerWidth parent →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth)
    (queryExact : ∀ child memo, LayerRefinedProductionMemoValid cones focus ownerWidth memo →
      LayerRefinedProductionTableExact cones focus ownerWidth child.val.fst child.property.1 (query child memo).fst ∧
        LayerRefinedProductionMemoValid cones focus ownerWidth (query child memo).snd)
    (requests : FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth parent))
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
    have current := queryExact entry.fst memo memoValid
    have suffix := ih (query entry.fst memo).snd current.2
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

