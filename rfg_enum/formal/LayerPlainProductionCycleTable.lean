module
public import LayerProductionCycleInvariant
public import FiniteWeightedObservationExt

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_plain_cycle_record_child_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (first next : C)
    (edge : focus first = some next) (back : Reach (fun a b => focus a = some b) next first)
    (older : cache.olderCones first = false) (record : LayerPlainProductionRecord cones focus cache)
    (observe : LayerPlainProductionDescendingChild cones focus cache → Int)
    (zero : ∀ child, child.val.fst.olderCones first = false → observe child = 0) :
    weightedTableObservation (layerPlainProductionRecordChildTable cones focus cache valid record) observe = 0 := by
  dsimp only [layerPlainProductionRecordChildTable]
  split
  · simp only [weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero]
    apply zero
    exact layer_plain_cache_cycle_next_older_false focus cache valid first next edge back older
      record.val.fst.fst record.val.snd.val (fun _ => 0) record.val.fst.snd
  · rw [weighted_table_bind_observation]
    have each : ∀ summary, weightedTableObservation
        (layerPlainProductionClassChildTable cones focus cache valid record.val.fst.fst record.val.snd.val
          record.val.fst.snd (layer_plain_cache_record_legal cones focus cache record) summary) observe = 0 := by
      intro summary
      unfold layerPlainProductionClassChildTable
      rw [weighted_table_pushforward_observation]
      refine (weighted_table_observation_congr _ _ (fun _ => 0) ?_).trans ?_
      · intro outcome
        apply zero
        exact layer_plain_cache_cycle_next_older_false focus cache valid first next edge back older
          record.val.fst.fst record.val.snd.val
          (fun positive => layerPlainProductionClassLookup outcome.fst positive) record.val.fst.snd
      · simp only [weightedTableObservation, Int.mul_zero, sum_map_zero_integer]
    rw [funext each]
    simp only [weightedTableObservation, Int.mul_zero, sum_map_zero_integer]

theorem layer_plain_cycle_compact_child_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (first next : C)
    (edge : focus first = some next) (back : Reach (fun a b => focus a = some b) next first)
    (older : cache.olderCones first = false) (observe : LayerPlainProductionDescendingChild cones focus cache → Int)
    (zero : ∀ child, child.val.fst.olderCones first = false → observe child = 0) :
    weightedTableObservation (layerPlainProductionCompactChildTable cones focus cache valid) observe = 0 := by
  letI := layerPlainProductionDescendingChildDecidableEq cones focus cache
  unfold layerPlainProductionCompactChildTable
  rw [weighted_table_compact_observation]
  unfold layerPlainProductionRawChildTable
  rw [weighted_table_bind_observation]
  refine (weighted_table_observation_congr _ _ (fun _ => 0) ?_).trans ?_
  · intro record
    split
    · exact layer_plain_cycle_record_child_zero cones focus cache valid first next edge back older record observe zero
    · rfl
  · simp only [weightedTableObservation, Int.mul_zero, sum_map_zero_integer]

theorem layer_plain_cycle_zero_table (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false) :
    layerPlainProductionZeroTable cones cache = [] := by
  have rejected : layerPlainProductionCacheTerminalCheck cones cache ≠ true := fun checked =>
    layer_plain_cache_cycle_nonterminal focus cache valid first next edge back older
      ((layer_plain_cache_terminal_check_iff cones cache).mp checked)
  exact ite_eq_right rejected

/-- A directed cycle is never placed by the actual native transition
recursion. Its complete signed output has zero under EVERY observation. -/
theorem layer_plain_cycle_recursive_table_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (older : cache.olderCones first = false) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (layerPlainProductionRecursiveTable cones focus cache valid) observe = 0 := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current),
      layerPlainProductionCacheRemaining cones current = n → current.olderCones first = false →
      ∀ weight, weightedTableObservation (layerPlainProductionRecursiveTable cones focus current currentValid) weight = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size absent weight
      rw [layerPlainProductionRecursiveTable, weighted_table_compact_observation,
        weighted_table_observation_append, layer_plain_cycle_zero_table cones focus current currentValid first next edge back absent]
      change 0 + weightedTableObservation _ weight = 0
      rw [Int.zero_add, weighted_table_bind_observation]
      apply layer_plain_cycle_compact_child_zero cones focus current currentValid first next edge back absent
      intro child childAbsent
      rw [weighted_table_pushforward_observation]
      exact ih (layerPlainProductionCacheRemaining cones child.val.fst) (by
        have smaller := child.property.2
        omega) child.val.fst child.property.1 rfl childAbsent _
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid rfl older observe

theorem layer_plain_nonacyclic_root_table_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cyclic : ¬ Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (layerPlainProductionRootTable cones focus physical returnPresent) observe = 0 := by
  classical
  have witness : ∃ first next, focus first = some next ∧ Reach (fun a b => focus a = some b) next first := by
    apply Classical.byContradiction
    intro absent
    exact cyclic (fun first next edge back => absent ⟨first, next, edge, back⟩)
  obtain ⟨first, next, edge, back⟩ := witness
  exact layer_plain_cycle_recursive_table_zero cones focus first next edge back _
    (layer_plain_raw_root_cache_valid focus physical returnPresent) rfl observe

end ReducibleFlow.Formal

