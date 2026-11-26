module
public import LayerRefinedProductionInitialCompiler
public import LayerRefinedProductionPrefixTerminal

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- The literal cache terminal guard is exactly complete placement of
every cone, physical source and optional virtual return. -/
theorem layer_refined_production_prefix_terminal_placement (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    LayerPlainProductionCacheTerminal (layerRefinedProductionCachePlain cache) ↔
      ∀ node, 0 < plan.position node := by
  let labels := layerPlainCountStateLabels frees plan value
  exact (layer_refined_production_prefix_terminal_projection frees plan value idle cache rep).trans
    ((layer_plain_production_terminal_iff (layerPlainCountStateOfPlan frees plan value)
      (layer_refined_production_prefix_plain_population_guard frees plan value idle cache rep)).trans
      (layer_cohort_all_placed_transport labels.val plan
        (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value)) labels.property.1))

/-- Complete terminal lookup retains the whole histogram, including
the virtual return contribution, while emitting zero new key counters. -/
theorem layer_refined_production_terminal_relative_lookup (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (terminal : LayerPlainProductionCacheTerminal (layerRefinedProductionCachePlain cache))
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRelativeTable cones frees 0 plan value key histogram =
      weightedTableObservation (layerRefinedProductionCacheTerminalTable cache)
        (fun output => if output.fst = key then
          if (fun tag => layerRefinedProductionClassHistogram output.snd tag +
              levelReturnHistogram plan.ret tag) = histogram then 1 else 0
          else 0) := by
  have placed := (layer_refined_production_prefix_terminal_placement frees plan value idle cache rep).mp terminal
  have stored := layer_refined_production_prefix_stored_shots frees plan value idle returns cache rep
  have terminalKey := layer_refined_production_prefix_terminal_relative_key frees plan value idle returns
    cache rep terminal.2.1
  rw [← stored] at terminalKey
  have zeroFuture : layerRefinedRelativeTable cones frees 0 plan value key histogram =
      if (0, 0, false) = key then layerTrackedRefinedTerminalWeight frees value histogram else 0 := by
    unfold layerRefinedRelativeTable
    change ((layerCompletedPlacementListing plan).elements.map
      (fun _ => if layerTrackedPlainKey frees (layerRelativeRefinedValue value) =
          layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key then
        layerTrackedRefinedTerminalWeight frees value histogram else 0)).sum = _
    rw [terminalKey]
    simp only [layer_refined_relative_query_injective]
    unfold layerCompletedPlacementListing
    have sum := weighted_subtype_sum_integer
      (⟨[PUnit.unit], by simp, by intro token; cases token; simp⟩ : FiniteListing PUnit.{u + 1})
      (fun _ => ∀ node, 0 < plan.position node)
      (fun _ => if (0, 0, false) = key then layerTrackedRefinedTerminalWeight frees value histogram else 0)
    simpa [placed] using sum
  rw [zeroFuture]
  have dictionary := layer_refined_production_prefix_terminal_dictionary frees plan value idle cache rep
    terminal.2.1 (fun output full => if output = key then if full = histogram then 1 else 0 else 0)
  refine Eq.trans ?_ dictionary
  by_cases same : (0, 0, false) = key
  · simp only [same, ite_true, layerTrackedRefinedTerminalWeight]
  · simp only [same, ite_false, sum_map_zero_integer]

theorem layer_refined_production_nonterminal_zero_lookup (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (nonterminal : ¬ LayerPlainProductionCacheTerminal (layerRefinedProductionCachePlain cache))
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRelativeTable cones frees 0 plan value key histogram = 0 := by
  have absent : ¬ ∀ node, 0 < plan.position node :=
    fun complete => nonterminal
      ((layer_refined_production_prefix_terminal_placement frees plan value idle cache rep).mpr complete)
  have empty : (layerCompletedPlacementListing plan).elements = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro token _
    exact absent token.property
  unfold layerRefinedRelativeTable
  change ((layerCompletedPlacementListing plan).elements.map _).sum = 0
  rw [empty]
  rfl

/-- Zero-layer cache specification is exactly the executable terminal
escape table; the canonical return restores its full histogram weight. -/
theorem layer_refined_production_cache_zero_lookup [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache 0 histogram) key =
    if layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache) = true then
      weightedTableObservation (layerRefinedProductionCacheTerminalTable cache)
        (fun output => if output.fst = key then
          if (fun tag => layerRefinedProductionClassHistogram output.snd tag +
              levelReturnHistogram (layerRefinedCanonicalReturn cache) tag) = histogram then 1 else 0
          else 0)
    else 0 := by
  let plan := layerRefinedCanonicalPlan cones focus acyclic cache valid.plain
  let value := layerRefinedCanonicalValues cache
  let frees := layerRefinedCanonicalSourceListing cache
  have idle := layer_refined_canonical_idle cones focus acyclic cache valid.plain
  have returns := layer_refined_canonical_return_invariant cones focus acyclic ownerWidth cache valid
  have rep := layer_refined_canonical_prefix_rep cones focus acyclic ownerWidth cache valid
  have occupied := layer_refined_canonical_occupied cones focus acyclic ownerWidth cache valid
  have lookup := layer_refined_actual_cache_relative_lookup cones frees plan value idle returns ownerWidth cache
    valid rep occupied 0 key histogram
  dsimp only [plan] at lookup
  simp only [layer_refined_canonical_plan_focus] at lookup
  rw [lookup]
  by_cases terminal : layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache) = true
  · rw [ite_eq_left terminal]
    exact layer_refined_production_terminal_relative_lookup cones frees plan value idle returns cache rep
      ((layer_plain_cache_terminal_check_iff cones _).mp terminal) key histogram
  · rw [ite_eq_right terminal]
    exact layer_refined_production_nonterminal_zero_lookup cones frees plan value idle cache rep
      (fun complete => terminal ((layer_plain_cache_terminal_check_iff cones _).mpr complete)) key histogram

end ReducibleFlow.Formal

