module
public import LayerPlainProductionCycleTable
public import LayerPlainProductionMemoGeneral

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_plain_cycle_recursive_lookup_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (older : cache.olderCones first = false) (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones focus cache valid key = 0 :=
  (layer_plain_recursive_table_lookup_any_focus cones focus cache valid key).symm.trans
    (layer_plain_cycle_recursive_table_zero cones focus first next edge back cache valid older
      (fun candidate => if candidate = key then 1 else 0))

/-- Every sound incoming memo history, with actual updated-memo reuse,
preserves the full zero table on the unplaced-cycle invariant. -/
theorem layer_plain_cycle_memo_table_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (older : cache.olderCones first = false) (memo : LayerPlainProductionMemo focus)
    (memoValid : LayerPlainProductionMemoValid cones focus memo) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (layerPlainProductionMemoEvaluate cones focus cache valid memo).fst observe = 0 := by
  have exactTable := (layer_plain_memo_evaluate_exact_any_focus cones focus cache valid memo memoValid).1
  have entire := weighted_table_lookup_observation_ext
    (layerPlainProductionMemoEvaluate cones focus cache valid memo).fst []
    (fun key => (exactTable key).trans
      (layer_plain_cycle_recursive_lookup_zero cones focus first next edge back cache valid older key)) observe
  exact entire

theorem layer_plain_nonacyclic_memo_root_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cyclic : ¬ Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (layerPlainProductionMemoRootTable cones focus physical returnPresent) observe = 0 := by
  classical
  have witness : ∃ first next, focus first = some next ∧ Reach (fun a b => focus a = some b) next first := by
    apply Classical.byContradiction
    intro absent
    exact cyclic (fun first next edge back => absent ⟨first, next, edge, back⟩)
  obtain ⟨first, next, edge, back⟩ := witness
  exact layer_plain_cycle_memo_table_zero cones focus first next edge back _
    (layer_plain_raw_root_cache_valid focus physical returnPresent) rfl []
    (layer_plain_empty_memo_valid cones focus) observe

end ReducibleFlow.Formal

