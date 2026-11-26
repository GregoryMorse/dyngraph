module
public import LayerProductionCycleInvariant
public import LayerRefinedProductionPrunedTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_refined_cache_cycle_next_older_false (focus : C → Option C)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache))
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses) (pickedReturn : Bool) :
    (layerRefinedProductionCacheNext cache chosen fresh merged pickedReturn).olderCones first = false := by
  have previous : cache.previousCones first = false :=
    layer_plain_cache_cycle_previous_false focus (layerRefinedProductionCachePlain cache) valid first next edge back older
  change (cache.previousCones first || cache.olderCones first) = false
  rw [previous, older]
  rfl

theorem layer_refined_cycle_class_child_zero (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh) pickedReturn summary)
    (observe : LayerRefinedProductionDescendingChild cones focus ownerWidth cache → Int)
    (zero : ∀ child, child.val.fst.olderCones first = false → observe child = 0) :
    weightedTableObservation
      (layerRefinedProductionClassChildTable cones focus ownerWidth cache valid chosen fresh pickedReturn legal summary guard)
      observe = 0 := by
  unfold layerRefinedProductionClassChildTable weightedTableObservation
  rw [List.map_map]
  refine (congrArg List.sum (List.map_congr_left (g := fun _ => 0) ?_)).trans (sum_map_zero_integer _)
  intro entry _
  dsimp only [Function.comp_def]
  have blank := zero (layerRefinedProductionClassChild cones focus ownerWidth cache valid chosen fresh pickedReturn
    legal summary guard entry)
    (layer_refined_cache_cycle_next_older_false focus cache valid.plain first next edge back older
      chosen fresh entry.val.fst.fst pickedReturn)
  rw [blank, Int.mul_zero]

theorem layer_refined_cycle_record_child_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (observe : LayerRefinedProductionDescendingChild cones focus ownerWidth cache → Int)
    (zero : ∀ child, child.val.fst.olderCones first = false → observe child = 0) :
    weightedTableObservation (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record) observe = 0 := by
  dsimp only [layerRefinedProductionRecordChildTable]
  split
  · simp only [weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero]
    apply zero
    exact layer_refined_cache_cycle_next_older_false focus cache valid.plain first next edge back older
      record.val.fst.fst record.val.snd.val [] record.val.fst.snd
  · letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
    unfold layerRefinedProductionCompactIncomingChildTable
    rw [weighted_table_compact_observation]
    dsimp only [layerRefinedProductionIncomingChildTable]
    rw [weighted_table_bind_observation]
    refine (weighted_table_observation_congr _ _ (fun _ => 0) ?_).trans ?_
    · intro entry
      exact layer_refined_cycle_class_child_zero cones focus ownerWidth cache valid first next edge back older
        record.val.fst.fst record.val.snd.val record.val.fst.snd
        (layer_plain_cache_record_legal cones focus (layerRefinedProductionCachePlain cache) record)
        entry.val.fst _ observe zero
    · simp only [weightedTableObservation, Int.mul_zero, sum_map_zero_integer]

theorem layer_refined_cycle_compact_child_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (observe : LayerRefinedProductionDescendingChild cones focus ownerWidth cache → Int)
    (zero : ∀ child, child.val.fst.olderCones first = false → observe child = 0) :
    weightedTableObservation (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid) observe = 0 := by
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  unfold layerRefinedProductionCompactChildTable
  rw [weighted_table_compact_observation]
  unfold layerRefinedProductionRawChildTable
  rw [weighted_table_bind_observation]
  refine (weighted_table_observation_congr _ _ (fun _ => 0) ?_).trans ?_
  · intro record
    exact layer_refined_cycle_record_child_zero cones focus ownerWidth cache valid first next edge back older record observe zero
  · simp only [weightedTableObservation, Int.mul_zero, sum_map_zero_integer]

theorem layer_refined_cycle_pruned_child_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (observe : LayerRefinedProductionDescendingChild cones focus ownerWidth cache → Int)
    (zero : ∀ child, child.val.fst.olderCones first = false → observe child = 0) :
    weightedTableObservation (layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid) observe = 0 := by
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  unfold layerRefinedProductionPrunedChildTable
  rw [weighted_table_compact_observation]
  unfold layerRefinedProductionPrunedRawChildTable
  rw [weighted_table_bind_observation]
  refine (weighted_table_observation_congr _ _ (fun _ => 0) ?_).trans ?_
  · intro record
    split
    · exact layer_refined_cycle_record_child_zero cones focus ownerWidth cache valid first next edge back older record observe zero
    · rfl
  · simp only [weightedTableObservation, Int.mul_zero, sum_map_zero_integer]

theorem layer_refined_cycle_zero_table (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false) :
    layerRefinedProductionZeroTable cones cache = [] := by
  have rejected : layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache) ≠ true :=
    fun checked => layer_plain_cache_cycle_nonterminal focus (layerRefinedProductionCachePlain cache) valid.plain
      first next edge back older ((layer_plain_cache_terminal_check_iff cones _).mp checked)
  exact ite_eq_right rejected

/-- Every whole refined output observation vanishes under the actual
cycle invariant, before querying or marginalizing its histogram. -/
theorem layer_refined_cycle_recursive_table_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (older : cache.olderCones first = false) (observe : LayerRefinedProductionOutputKey → Int) :
    weightedTableObservation (layerRefinedProductionRecursiveTable cones focus ownerWidth cache valid) observe = 0 := by
  have all : ∀ n current (currentValid : LayerRefinedProductionCacheValid cones focus ownerWidth current),
      layerRefinedProductionCacheRemaining cones current = n → current.olderCones first = false →
      ∀ weight, weightedTableObservation
        (layerRefinedProductionRecursiveTable cones focus ownerWidth current currentValid) weight = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size absent weight
      rw [layerRefinedProductionRecursiveTable, weighted_table_compact_observation,
        weighted_table_observation_append,
        layer_refined_cycle_zero_table cones focus ownerWidth current currentValid first next edge back absent]
      change 0 + weightedTableObservation _ weight = 0
      rw [Int.zero_add, weighted_table_bind_observation]
      apply layer_refined_cycle_compact_child_zero cones focus ownerWidth current currentValid first next edge back absent
      intro child childAbsent
      rw [weighted_table_pushforward_observation]
      exact ih (layerRefinedProductionCacheRemaining cones child.val.fst) (by
        have smaller := child.property.2
        omega) child.val.fst child.property.1 rfl childAbsent _
  exact all (layerRefinedProductionCacheRemaining cones cache) cache valid rfl older observe

theorem layer_refined_nonacyclic_root_table_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cyclic : ¬ Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (observe : LayerRefinedProductionOutputKey → Int) :
    weightedTableObservation (layerRefinedProductionRootTable cones focus physical returnPresent) observe = 0 := by
  classical
  have witness : ∃ first next, focus first = some next ∧ Reach (fun a b => focus a = some b) next first := by
    apply Classical.byContradiction
    intro absent
    exact cyclic (fun first next edge back => absent ⟨first, next, edge, back⟩)
  obtain ⟨first, next, edge, back⟩ := witness
  exact layer_refined_cycle_recursive_table_zero cones focus _ first next edge back _
    (layer_refined_production_raw_root_valid cones focus physical returnPresent) rfl observe

end ReducibleFlow.Formal

