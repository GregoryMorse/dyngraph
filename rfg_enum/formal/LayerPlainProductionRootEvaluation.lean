module
public import LayerPlainProductionRecursiveLookup
public import CompleteFocusAssemblyTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Proof-only reconstruction of the literal empty prefix as count
data. The numerical evaluator itself has no dependency on this wrapper;
a fast raw initial-cache constructor is a separate program bridge. -/
noncomputable def layerPlainProductionRootState (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) : LayerPlainCountState C :=
  layerPlainCountStateOfPlan frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F)

theorem layer_plain_root_state_guard (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    LayerNumericPlainPopulationGuard (layerPlainProductionRootState frees forest ret).populations :=
  layer_plain_zero_degree_population_guard frees (layerEmptyPrefixPlan forest ret)
    (layerZeroTrackedValues F) (fun _ => rfl)

theorem layer_plain_root_state_occupied (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    LayerPlainCountOccupied (layerPlainProductionRootState frees forest ret) := Or.inl rfl

theorem layer_plain_root_state_cache_valid (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    LayerPlainProductionCacheValid forest.val
      (layerPlainProductionCacheData (layerPlainProductionRootState frees forest ret)) :=
  layer_plain_actual_cache_valid (layerPlainProductionRootState frees forest ret)
    (layer_plain_root_state_guard frees forest ret) (layer_plain_root_state_occupied frees forest ret)

open Classical

/-- Initial-prefix evaluation equals the graph-free decreasing-cache
program, for every finite cone/free family and optional return. -/
theorem layer_plain_root_recursive_evaluation [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (ret : Option F) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key =
      layerPlainProductionRecursiveLookup cones forest.val
        (layerPlainProductionCacheData (layerPlainProductionRootState frees forest ret))
        (layer_plain_root_state_cache_valid frees forest ret) key := by
  have relative := layer_plain_count_relative_evaluation cones frees
    (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key
  have zero : layerRelativePlainValue (layerZeroTrackedValues F) = layerZeroTrackedValues F := by
    apply layer_tracked_values_ext
    · rfl
    · rfl
    · funext f; rfl
    · funext f; rfl
  rw [zero] at relative
  exact relative.trans
    (layer_plain_actual_recursive_lookup cones (layerPlainProductionRootState frees forest ret)
      (layer_plain_root_state_guard frees forest ret) (layer_plain_root_state_occupied frees forest ret) key).symm

/-- This is a complete independent-assembly count, not a check of one
graph or one schedule. The literal portal hypothesis is retained. -/
theorem layer_plain_fixed_focus_recursive_table [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones forest.val
      (layerPlainProductionCacheData (layerPlainProductionRootState frees forest ret))
      (layer_plain_root_state_cache_valid frees forest ret) key =
        fixedFocusAssemblyPlainTable cones frees forest allowed ret key :=
  (layer_plain_root_recursive_evaluation cones frees forest ret key).symm.trans
    (layer_empty_future_plain_evaluation_assembly_table cones frees forest allowed ret portals key)

/-- The outer sum retains both the portal filter and the exact exit
mask. Replacing every literal future by the numeric evaluator preserves
the complete plain assembly table, including empty and invalid fibers. -/
theorem layer_plain_all_focus_recursive_table [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (allowed : C → Prop) (ret : Option F) (up : C → Prop)
    (key : Nat × Nat × Bool) :
    ((forestListing cones).elements.map (fun forest =>
      if (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) then
        if (fun c => forest.val c = none) = up then
          layerPlainProductionRecursiveLookup cones forest.val
            (layerPlainProductionCacheData (layerPlainProductionRootState frees forest ret))
            (layer_plain_root_state_cache_valid frees forest ret) key
        else 0
      else 0)).sum =
        levelAssemblyExitMaskedTable cones frees allowed ret up (levelPlainDataWeight cones frees ret key) := by
  refine Eq.trans ?_ (level_future_plain_root_table_exact cones frees allowed ret up key)
  unfold levelFuturePlainRootTable
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  by_cases portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c
  · rw [if_pos portals, if_pos portals]
    by_cases exits : (fun c => forest.val c = none) = up
    · rw [if_pos exits, if_pos exits]
      exact (layer_plain_root_recursive_evaluation cones frees forest ret key).symm
    · rw [if_neg exits, if_neg exits]
  · rw [if_neg portals, if_neg portals]

end ReducibleFlow.Formal

