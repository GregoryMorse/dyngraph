module
public import LayerPlainProductionLookupStep

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Literal zero-layer output, with the exact terminal predicate. -/
def layerPlainProductionZeroLookup (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C)
    (key : Nat × Nat × Bool) : Int :=
  if layerPlainProductionCacheTerminalCheck cones cache = true then
    weightedTableLookup (layerPlainProductionCacheTerminalTable cache) key
  else 0

open Classical

attribute [local irreducible] numericPopulationTotal

theorem layer_plain_count_nonterminal_zero_future (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (nonterminal : ¬ LayerPlainProductionCacheTerminal (layerPlainProductionCacheData state))
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing state) 0
      (layerPlainCountPlan state) (layerPlainCountValues state) key = 0 := by
  have noPlacement : ¬ ∀ node, 0 < (layerPlainCountPlan state).position node := by
    intro complete
    exact nonterminal ((layer_plain_actual_cache_terminal state guard).mpr
      ((layer_plain_production_terminal_iff state guard).mpr complete))
  have empty : (layerCompletedPlacementListing (layerPlainCountPlan state)).elements = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro token _
    exact noPlacement token.property
  unfold layerFuturePlainTable
  change ((layerCompletedPlacementListing (layerPlainCountPlan state)).elements.map _).sum = 0
  rw [empty]
  rfl

theorem layer_plain_count_zero_lookup (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing state) 0
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
      layerPlainProductionZeroLookup cones (layerPlainProductionCacheData state) key := by
  unfold layerPlainProductionZeroLookup
  by_cases terminal : layerPlainProductionCacheTerminalCheck cones (layerPlainProductionCacheData state) = true
  · rw [if_pos terminal]
    exact layer_plain_cache_terminal_zero_future cones state guard
      ((layer_plain_cache_terminal_check_iff cones (layerPlainProductionCacheData state)).mp terminal) key
  · rw [if_neg terminal]
    exact layer_plain_count_nonterminal_zero_future cones state guard
      (fun complete => terminal ((layer_plain_cache_terminal_check_iff cones (layerPlainProductionCacheData state)).mpr complete))
      key

theorem layer_plain_cache_zero_lookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionCacheFutureSpec cones focus acyclic cache valid 0 key =
      layerPlainProductionZeroLookup cones cache key := by
  let state := layerPlainProductionCanonicalState cones focus acyclic cache valid
  have actual := layer_plain_count_zero_lookup cones state
    (layer_plain_canonical_state_population_guard cones focus acyclic cache valid) key
  refine actual.trans ?_
  exact congrArg (fun next => layerPlainProductionZeroLookup cones next key)
    (layer_plain_canonical_state_cache_exact cones focus acyclic cache valid)

theorem layer_plain_cache_future_above_remaining [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (key : Nat × Nat × Bool)
    (tooMany : layerPlainProductionCacheRemaining cones cache < layers) :
    layerPlainProductionCacheFutureSpec cones focus acyclic cache valid layers key = 0 := by
  let state := layerPlainProductionCanonicalState cones focus acyclic cache valid
  apply layer_future_plain_table_above_bound cones (layerPlainCountFreeListing state) layers
    (layerPlainCountPlan state) (layerPlainCountValues state) key
  rw [layer_plain_cache_canonical_remaining]
  exact tooMany

end ReducibleFlow.Formal


