module
public import LayerPlainProductionTransitionTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {K : Type w} {F : Type}

theorem weighted_table_lookup_append [DecidableEq K] (first second : FiniteWeightedTable K) (key : K) :
    weightedTableLookup (first ++ second) key = weightedTableLookup first key + weightedTableLookup second key :=
  weighted_table_observation_append first second _

def layerPlainProductionZeroTable (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : FiniteWeightedTable (Nat × Nat × Bool) :=
  if layerPlainProductionCacheTerminalCheck cones cache = true then layerPlainProductionCacheTerminalTable cache
  else []

theorem layer_plain_zero_table_lookup (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionZeroTable cones cache) key =
      layerPlainProductionZeroLookup cones cache key := by
  unfold layerPlainProductionZeroTable layerPlainProductionZeroLookup
  split <;> rfl

/-- Entire plain output dictionary, compiled from numeric child
transitions. Both transition and output keys are coalesced; no graph,
future path or labeled source configuration is enumerated. -/
def layerPlainProductionRecursiveTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) : FiniteWeightedTable (Nat × Nat × Bool) :=
  weightedTableCompact
    (layerPlainProductionZeroTable cones cache ++
      weightedTableBind (layerPlainProductionCompactChildTable cones focus cache valid) (fun child =>
        weightedTablePushforward (layerPlainKeyShift child.val.snd)
          (layerPlainProductionRecursiveTable cones focus child.val.fst child.property.1)))
termination_by layerPlainProductionCacheRemaining cones cache
decreasing_by exact child.property.2

open Classical

/-- Every output-table lookup equals the proved decreasing-cache
scalar evaluator. This includes all preimages of Boolean-OR shifts. -/
theorem layer_plain_recursive_table_lookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionRecursiveTable cones focus cache valid) key =
      layerPlainProductionRecursiveLookup cones focus cache valid key := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current),
      layerPlainProductionCacheRemaining cones current = n → ∀ leaf,
        weightedTableLookup (layerPlainProductionRecursiveTable cones focus current currentValid) leaf =
          layerPlainProductionRecursiveLookup cones focus current currentValid leaf := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size leaf
      refine Eq.trans ?_ (layer_plain_recursive_compact_transition_equation cones focus acyclic current currentValid leaf).symm
      rw [layerPlainProductionRecursiveTable, weighted_table_compact_lookup, weighted_table_lookup_append,
        layer_plain_zero_table_lookup, weighted_table_bind_lookup]
      apply congrArg (fun value => layerPlainProductionZeroLookup cones current leaf + value)
      apply weighted_table_observation_congr
      intro child
      refine (layer_plain_table_shift_lookup _ _ leaf).trans ?_
      apply layer_plain_shift_lookup_congr
      intro childKey
      exact ih (layerPlainProductionCacheRemaining cones child.val.fst) (by
        have smaller := child.property.2
        omega) child.val.fst child.property.1 rfl childKey
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid rfl key

theorem layer_plain_recursive_table_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionRecursiveTable cones focus cache valid) key =
      layerPlainProductionCacheCompleteSpec cones focus acyclic cache valid key :=
  (layer_plain_recursive_table_lookup cones focus acyclic cache valid key).trans
    (layer_plain_recursive_lookup_spec cones focus acyclic cache valid key)

def layerPlainProductionRootTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (physical : Nat) (returnPresent : Bool) : FiniteWeightedTable (Nat × Nat × Bool) :=
  layerPlainProductionRecursiveTable cones focus (layerPlainProductionRootCache C physical returnPresent)
    (layer_plain_raw_root_cache_valid focus physical returnPresent)

theorem layer_plain_root_table_lookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionRootTable cones focus physical returnPresent) key =
      layerPlainProductionRootLookup cones focus physical returnPresent key :=
  layer_plain_recursive_table_lookup cones focus acyclic _ _ key

theorem layer_plain_root_dictionary_fixed_focus [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionRootTable cones forest.val
      (frees.elements.length - bitValue ret.isSome) ret.isSome) key =
        fixedFocusAssemblyPlainTable cones frees forest allowed ret key :=
  (layer_plain_root_table_lookup cones forest.val forest.property _ _ key).trans
    (layer_plain_raw_root_fixed_focus_table cones frees forest allowed ret portals key)

end ReducibleFlow.Formal


