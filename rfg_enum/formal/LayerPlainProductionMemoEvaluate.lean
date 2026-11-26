module
public import LayerPlainProductionChildRequests

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Memoized decreasing-cache table evaluation. A miss compiles and
coalesces transitions, threads one memo through all child evaluations,
coalesces the resulting output table, and stores that complete table.
A hit returns the previously stored table without expanding children. -/
def layerPlainProductionMemoEvaluate [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (memo : LayerPlainProductionMemo focus) :
    FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus :=
  match layerPlainProductionMemoFind cones focus cache memo with
  | some table => (table, memo)
  | none =>
      let queried := layerPlainProductionChildRequests cones focus cache
        (fun child nextMemo => layerPlainProductionMemoEvaluate cones focus child.val.fst child.property.1 nextMemo)
        (layerPlainProductionCompactChildTable cones focus cache valid) memo
      let table := weightedTableCompact (layerPlainProductionZeroTable cones cache ++ queried.fst)
      (table, ⟨cache, valid, table⟩ :: queried.snd)
termination_by layerPlainProductionCacheRemaining cones cache
decreasing_by exact child.property.2

open Classical

/-- Every returned table is exact and every stored table remains exact.
The induction quantifies over ALL valid incoming memo histories, so
child reuse and updated-memo threading are covered, not merely a cold
top-level call. -/
theorem layer_plain_memo_evaluate_exact [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (memo : LayerPlainProductionMemo focus) (memoValid : LayerPlainProductionMemoValid cones focus memo) :
    LayerPlainProductionTableExact cones focus cache valid (layerPlainProductionMemoEvaluate cones focus cache valid memo).fst ∧
      LayerPlainProductionMemoValid cones focus (layerPlainProductionMemoEvaluate cones focus cache valid memo).snd := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current)
      currentMemo, LayerPlainProductionMemoValid cones focus currentMemo →
      layerPlainProductionCacheRemaining cones current = n →
        LayerPlainProductionTableExact cones focus current currentValid
          (layerPlainProductionMemoEvaluate cones focus current currentValid currentMemo).fst ∧
        LayerPlainProductionMemoValid cones focus
          (layerPlainProductionMemoEvaluate cones focus current currentValid currentMemo).snd := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid currentMemo validMemo size
      rw [layerPlainProductionMemoEvaluate]
      cases found : layerPlainProductionMemoFind cones focus current currentMemo with
      | some table =>
        exact ⟨layer_plain_memo_find_exact cones focus current currentValid currentMemo validMemo table found, validMemo⟩
      | none =>
        dsimp only
        let query := fun (child : LayerPlainProductionDescendingChild cones focus current) nextMemo =>
          layerPlainProductionMemoEvaluate cones focus child.val.fst child.property.1 nextMemo
        have queryExact : ∀ child nextMemo, LayerPlainProductionMemoValid cones focus nextMemo →
            LayerPlainProductionTableExact cones focus child.val.fst child.property.1 (query child nextMemo).fst ∧
              LayerPlainProductionMemoValid cones focus (query child nextMemo).snd := by
          intro child nextMemo nextValid
          exact ih (layerPlainProductionCacheRemaining cones child.val.fst) (by
            have smaller := child.property.2
            omega) child.val.fst child.property.1 nextMemo nextValid rfl
        have processed := layer_plain_child_requests_exact cones focus current query queryExact
          (layerPlainProductionCompactChildTable cones focus current currentValid) currentMemo validMemo
        let queried := layerPlainProductionChildRequests cones focus current query
          (layerPlainProductionCompactChildTable cones focus current currentValid) currentMemo
        let output := weightedTableCompact (layerPlainProductionZeroTable cones current ++ queried.fst)
        have outputExact : LayerPlainProductionTableExact cones focus current currentValid output := by
          intro key
          rw [weighted_table_compact_lookup, weighted_table_lookup_append, layer_plain_zero_table_lookup,
            processed.1 key]
          exact (layer_plain_recursive_compact_transition_equation cones focus acyclic current currentValid key).symm
        exact ⟨outputExact, layer_plain_memo_insert_valid cones focus queried.snd processed.2 current currentValid output outputExact⟩
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid memo memoValid rfl

def layerPlainProductionMemoRootTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (physical : Nat) (returnPresent : Bool) : FiniteWeightedTable (Nat × Nat × Bool) :=
  (layerPlainProductionMemoEvaluate cones focus (layerPlainProductionRootCache C physical returnPresent)
    (layer_plain_raw_root_cache_valid focus physical returnPresent) []).fst

theorem layer_plain_memo_root_lookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionMemoRootTable cones focus physical returnPresent) key =
      layerPlainProductionRootLookup cones focus physical returnPresent key :=
  (layer_plain_memo_evaluate_exact cones focus acyclic _ _ [] (layer_plain_empty_memo_valid cones focus)).1 key

end ReducibleFlow.Formal


