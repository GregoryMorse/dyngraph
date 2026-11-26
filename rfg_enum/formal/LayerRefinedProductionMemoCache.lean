module
public import LayerRefinedProductionRootAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- A memo is owned by one cone listing, focus map and degree domain.
Every entry stores the full output table for its entire refined cache. -/
structure LayerRefinedProductionMemoEntry (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) where
  cache : LayerRefinedProductionCacheData C
  valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache
  table : FiniteWeightedTable LayerRefinedProductionOutputKey

abbrev LayerRefinedProductionMemo (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) :=
  List (LayerRefinedProductionMemoEntry cones focus ownerWidth)

def LayerRefinedProductionTableExact [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey) : Prop :=
  ∀ key histogram, weightedTableObservation table (layerRefinedProductionOutputTest key histogram) =
    weightedTableObservation (layerRefinedProductionRecursiveTable cones focus ownerWidth cache valid)
      (layerRefinedProductionOutputTest key histogram)

def LayerRefinedProductionMemoValid [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth) : Prop :=
  ∀ entry, entry ∈ memo → LayerRefinedProductionTableExact cones focus ownerWidth
    entry.cache entry.valid entry.table

/-- Lookup compares both full cone masks, the whole degree/shot class
dictionary, fresh/previous counts and virtual-return status. -/
def layerRefinedProductionMemoFind (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedProductionMemo cones focus ownerWidth → Option (FiniteWeightedTable LayerRefinedProductionOutputKey)
  | [] => none
  | entry :: rest =>
      if layerRefinedProductionEncodeCache cones entry.cache = layerRefinedProductionEncodeCache cones cache then
        some entry.table
      else layerRefinedProductionMemoFind cones focus ownerWidth cache rest

theorem layer_refined_production_recursive_cache_congr [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (first second : LayerRefinedProductionCacheData C)
    (firstValid : LayerRefinedProductionCacheValid cones focus ownerWidth first)
    (secondValid : LayerRefinedProductionCacheValid cones focus ownerWidth second)
    (same : first = second) :
    layerRefinedProductionRecursiveTable cones focus ownerWidth first firstValid =
      layerRefinedProductionRecursiveTable cones focus ownerWidth second secondValid := by
  cases same
  rfl

theorem layer_refined_production_empty_memo_valid [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) :
    LayerRefinedProductionMemoValid cones focus ownerWidth [] := by
  intro entry member
  cases member

theorem layer_refined_production_memo_find_exact [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (cacheValid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth)
    (memoValid : LayerRefinedProductionMemoValid cones focus ownerWidth memo)
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (found : layerRefinedProductionMemoFind cones focus ownerWidth cache memo = some table) :
    LayerRefinedProductionTableExact cones focus ownerWidth cache cacheValid table := by
  induction memo with
  | nil => cases found
  | cons entry rest ih =>
    by_cases same : layerRefinedProductionEncodeCache cones entry.cache = layerRefinedProductionEncodeCache cones cache
    · rw [layerRefinedProductionMemoFind, ite_eq_left same] at found
      have tables : entry.table = table := Option.some.inj found
      intro key histogram
      rw [← tables]
      refine (memoValid entry List.mem_cons_self key histogram).trans ?_
      rw [layer_refined_production_recursive_cache_congr cones focus ownerWidth entry.cache cache
        entry.valid cacheValid (layer_refined_production_encode_cache_injective cones entry.cache cache same)]
    · rw [layerRefinedProductionMemoFind, ite_eq_right same] at found
      exact ih (fun entry member => memoValid entry (List.mem_cons.mpr (Or.inr member))) found

theorem layer_refined_production_memo_insert_valid [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth)
    (memoValid : LayerRefinedProductionMemoValid cones focus ownerWidth memo)
    (cache : LayerRefinedProductionCacheData C)
    (cacheValid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (exactTable : LayerRefinedProductionTableExact cones focus ownerWidth cache cacheValid table) :
    LayerRefinedProductionMemoValid cones focus ownerWidth (⟨cache, cacheValid, table⟩ :: memo) := by
  intro entry member
  rcases List.mem_cons.mp member with same | old
  · subst entry
    exact exactTable
  · exact memoValid entry old

theorem layer_refined_production_table_exact_compact [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (exactTable : LayerRefinedProductionTableExact cones focus ownerWidth cache valid table) :
    LayerRefinedProductionTableExact cones focus ownerWidth cache valid (weightedTableCompact table) := by
  intro key histogram
  exact (weighted_table_compact_observation table _).trans (exactTable key histogram)

theorem layer_refined_production_recursive_table_exact [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    LayerRefinedProductionTableExact cones focus ownerWidth cache valid
      (layerRefinedProductionRecursiveTable cones focus ownerWidth cache valid) := fun _ _ => rfl

/-- Memo exactness is tied to the complete original mathematical count,
using the independently proved native recursive table specification. -/
theorem layer_refined_production_exact_table_complete_spec [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (exactTable : LayerRefinedProductionTableExact cones focus ownerWidth cache valid table)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation table (layerRefinedProductionOutputTest key histogram) =
      layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth cache key histogram :=
  (exactTable key histogram).trans
    (layer_refined_production_recursive_table_spec cones focus acyclic ownerWidth cache valid key histogram)

end ReducibleFlow.Formal

