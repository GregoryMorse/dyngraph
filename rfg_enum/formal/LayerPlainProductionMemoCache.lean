module
public import LayerPlainProductionRecursiveTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- A memo entry stores a whole relative output table for one valid
numeric cache. Focus and the cone ordering are fixed by the memo owner. -/
structure LayerPlainProductionMemoEntry (focus : C → Option C) where
  cache : LayerPlainProductionCacheData C
  valid : LayerPlainProductionCacheValid focus cache
  table : FiniteWeightedTable (Nat × Nat × Bool)

abbrev LayerPlainProductionMemo (focus : C → Option C) :=
  List (LayerPlainProductionMemoEntry focus)

def LayerPlainProductionTableExact [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (table : FiniteWeightedTable (Nat × Nat × Bool)) : Prop :=
  ∀ key, weightedTableLookup table key = layerPlainProductionRecursiveLookup cones focus cache valid key

def LayerPlainProductionMemoValid [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (memo : LayerPlainProductionMemo focus) : Prop :=
  ∀ entry, entry ∈ memo → LayerPlainProductionTableExact cones focus entry.cache entry.valid entry.table

/-- Concrete-key search. Equal aggregate counts alone are not enough:
both full masks and all population/return fields are compared. -/
def layerPlainProductionMemoFind (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) :
    LayerPlainProductionMemo focus → Option (FiniteWeightedTable (Nat × Nat × Bool))
  | [] => none
  | entry :: rest =>
      if layerPlainProductionEncodeCache cones entry.cache = layerPlainProductionEncodeCache cones cache then
        some entry.table
      else layerPlainProductionMemoFind cones focus cache rest

theorem layer_plain_empty_memo_valid [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) :
    LayerPlainProductionMemoValid cones focus [] := by
  intro entry member
  cases member

theorem layer_plain_memo_find_exact [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (cacheValid : LayerPlainProductionCacheValid focus cache) (memo : LayerPlainProductionMemo focus)
    (memoValid : LayerPlainProductionMemoValid cones focus memo)
    (table : FiniteWeightedTable (Nat × Nat × Bool))
    (found : layerPlainProductionMemoFind cones focus cache memo = some table) :
    LayerPlainProductionTableExact cones focus cache cacheValid table := by
  induction memo with
  | nil => cases found
  | cons entry rest ih =>
    by_cases same : layerPlainProductionEncodeCache cones entry.cache = layerPlainProductionEncodeCache cones cache
    · rw [layerPlainProductionMemoFind, if_pos same] at found
      have tables : entry.table = table := Option.some.inj found
      intro key
      rw [← tables]
      exact (memoValid entry (List.mem_cons_self) key).trans
        (layer_plain_recursive_cache_congr cones focus entry.cache cache entry.valid cacheValid
          (layer_plain_encode_cache_injective cones entry.cache cache same) key)
    · rw [layerPlainProductionMemoFind, if_neg same] at found
      exact ih (fun entry member => memoValid entry (List.mem_cons.mpr (Or.inr member))) found

theorem layer_plain_memo_insert_valid [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (memo : LayerPlainProductionMemo focus)
    (memoValid : LayerPlainProductionMemoValid cones focus memo)
    (cache : LayerPlainProductionCacheData C) (cacheValid : LayerPlainProductionCacheValid focus cache)
    (table : FiniteWeightedTable (Nat × Nat × Bool))
    (exactTable : LayerPlainProductionTableExact cones focus cache cacheValid table) :
    LayerPlainProductionMemoValid cones focus (⟨cache, cacheValid, table⟩ :: memo) := by
  intro entry member
  rcases List.mem_cons.mp member with same | old
  · subst entry
    exact exactTable
  · exact memoValid entry old

theorem layer_plain_table_exact_compact [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (table : FiniteWeightedTable (Nat × Nat × Bool))
    (exactTable : LayerPlainProductionTableExact cones focus cache valid table) :
    LayerPlainProductionTableExact cones focus cache valid (weightedTableCompact table) := by
  intro key
  exact (weighted_table_compact_lookup table key).trans (exactTable key)

theorem layer_plain_recursive_table_exact [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) :
    LayerPlainProductionTableExact cones focus cache valid (layerPlainProductionRecursiveTable cones focus cache valid) :=
  layer_plain_recursive_table_lookup cones focus acyclic cache valid

end ReducibleFlow.Formal


