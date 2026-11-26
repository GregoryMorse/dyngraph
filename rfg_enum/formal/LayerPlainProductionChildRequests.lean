module
public import LayerPlainProductionMemoCache

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Thread one owned memo through every compiled child request. A
child's complete table is shifted and scaled once for this transition;
subsequent requests receive the memo returned by previous requests. -/
def layerPlainProductionChildRequests (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : LayerPlainProductionDescendingChild cones focus parent →
      LayerPlainProductionMemo focus → FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus parent) →
      LayerPlainProductionMemo focus →
        FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus
  | [], memo => ([], memo)
  | entry :: rest, memo =>
      let queried := query entry.fst memo
      let suffix := layerPlainProductionChildRequests cones focus parent query rest queried.snd
      (weightedTableScale entry.snd (weightedTablePushforward (layerPlainKeyShift entry.fst.val.snd) queried.fst) ++
        suffix.fst, suffix.snd)

theorem layer_plain_child_requests_exact [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : LayerPlainProductionDescendingChild cones focus parent →
      LayerPlainProductionMemo focus → FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus)
    (queryExact : ∀ child memo, LayerPlainProductionMemoValid cones focus memo →
      LayerPlainProductionTableExact cones focus child.val.fst child.property.1 (query child memo).fst ∧
        LayerPlainProductionMemoValid cones focus (query child memo).snd)
    (requests : FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus parent))
    (memo : LayerPlainProductionMemo focus) (memoValid : LayerPlainProductionMemoValid cones focus memo) :
    (∀ key, weightedTableLookup (layerPlainProductionChildRequests cones focus parent query requests memo).fst key =
      weightedTableObservation requests
        (layerPlainProductionChildObservation cones focus parent (layerPlainProductionRecursiveLookup cones focus) key)) ∧
      LayerPlainProductionMemoValid cones focus (layerPlainProductionChildRequests cones focus parent query requests memo).snd := by
  induction requests generalizing memo with
  | nil => exact ⟨fun _ => rfl, memoValid⟩
  | cons entry rest ih =>
    have current := queryExact entry.fst memo memoValid
    have suffix := ih (query entry.fst memo).snd current.2
    constructor
    · intro key
      change weightedTableLookup
        (weightedTableScale entry.snd
          (weightedTablePushforward (layerPlainKeyShift entry.fst.val.snd) (query entry.fst memo).fst) ++
          (layerPlainProductionChildRequests cones focus parent query rest (query entry.fst memo).snd).fst) key =
        entry.snd * layerPlainProductionChildObservation cones focus parent
          (layerPlainProductionRecursiveLookup cones focus) key entry.fst +
            weightedTableObservation rest
              (layerPlainProductionChildObservation cones focus parent (layerPlainProductionRecursiveLookup cones focus) key)
      rw [weighted_table_lookup_append, weighted_table_scale_lookup,
        layer_plain_table_shift_lookup, suffix.1 key]
      apply congrArg (fun value => entry.snd * value +
        weightedTableObservation rest
          (layerPlainProductionChildObservation cones focus parent (layerPlainProductionRecursiveLookup cones focus) key))
      exact layer_plain_shift_lookup_congr entry.fst.val.snd key _ _ current.1
    · exact suffix.2

end ReducibleFlow.Formal


