module
public import LayerPlainProductionSuccessorClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Literal canonical plain class representation: omit zero counts and
list the Boolean emission classes in false/true order. -/
def layerPlainProductionClassList (counts : Bool → Nat) : List (Bool × Nat) :=
  (if counts false = 0 then [] else [(false, counts false)]) ++
    (if counts true = 0 then [] else [(true, counts true)])

def layerPlainProductionClassLookup (classes : List (Bool × Nat)) (positive : Bool) : Nat :=
  (classes.map (fun entry => if entry.fst = positive then entry.snd else 0)).sum

theorem layer_plain_production_class_lookup (counts : Bool → Nat) (positive : Bool) :
    layerPlainProductionClassLookup (layerPlainProductionClassList counts) positive = counts positive := by
  cases positive <;> by_cases zero : counts false = 0 <;> by_cases one : counts true = 0 <;>
    simp [layerPlainProductionClassLookup, layerPlainProductionClassList, zero, one]

theorem layer_plain_production_class_keys_nodup (counts : Bool → Nat) :
    ((layerPlainProductionClassList counts).map Prod.fst).Nodup := by
  by_cases zero : counts false = 0 <;> by_cases one : counts true = 0 <;>
    simp [layerPlainProductionClassList, zero, one]

theorem layer_plain_production_class_entries_positive (counts : Bool → Nat) (entry : Bool × Nat)
    (member : entry ∈ layerPlainProductionClassList counts) : 0 < entry.snd := by
  by_cases zero : counts false = 0 <;> by_cases one : counts true = 0 <;>
    simp [layerPlainProductionClassList, zero, one] at member <;>
    rcases member with rfl | rfl <;> simp_all <;> omega

theorem layer_plain_production_class_list_length (counts : Bool → Nat) :
    (layerPlainProductionClassList counts).length ≤ 2 := by
  by_cases zero : counts false = 0 <;> by_cases one : counts true = 0 <;>
    simp [layerPlainProductionClassList, zero, one]

theorem layer_plain_production_class_list_ext (first second : Bool → Nat)
    (same : ∀ positive, first positive = second positive) :
    layerPlainProductionClassList first = layerPlainProductionClassList second := by
  rw [funext same]

theorem layer_plain_production_class_lookup_append (first second : List (Bool × Nat)) (positive : Bool) :
    layerPlainProductionClassLookup (first ++ second) positive =
      layerPlainProductionClassLookup first positive + layerPlainProductionClassLookup second positive := by
  simp [layerPlainProductionClassLookup, List.map_append, List.sum_append]

/-- Sorting and merging _both_cls outputs is exactly addition of the
two class-count vectors. Repeated keys are combined; zero keys vanish. -/
def layerPlainProductionMergeClasses (first second : List (Bool × Nat)) : List (Bool × Nat) :=
  layerPlainProductionClassList (fun positive =>
    layerPlainProductionClassLookup first positive + layerPlainProductionClassLookup second positive)

theorem layer_plain_production_merge_lookup (first second : List (Bool × Nat)) (positive : Bool) :
    layerPlainProductionClassLookup (layerPlainProductionMergeClasses first second) positive =
      layerPlainProductionClassLookup (first ++ second) positive := by
  rw [layer_plain_production_class_lookup_append]
  exact layer_plain_production_class_lookup _ positive

theorem layer_plain_production_merge_vectors (first second : Bool → Nat) :
    layerPlainProductionMergeClasses (layerPlainProductionClassList first) (layerPlainProductionClassList second) =
      layerPlainProductionClassList (fun positive => first positive + second positive) := by
  unfold layerPlainProductionMergeClasses
  apply layer_plain_production_class_list_ext
  intro positive
  rw [layer_plain_production_class_lookup, layer_plain_production_class_lookup]

/-- The other coordinate of _both_cls: physical return-shot increments
from the previous and older rows are added, not recomputed from the
merged emission class. -/
def layerPlainProductionPlacedReturnIncrement (counts : LayerPlainSourceTag → Bool × Bool → Nat) : Nat :=
  counts ((.previous, false), (false, false)) (false, true) +
    counts ((.previous, false), (false, false)) (true, true) +
    counts ((.previous, false), (true, false)) (false, true) +
    counts ((.previous, false), (true, false)) (true, true) +
    counts ((.older, false), (false, false)) (false, true) +
    counts ((.older, false), (false, false)) (true, true) +
    counts ((.older, false), (true, false)) (false, true) +
    counts ((.older, false), (true, false)) (true, true)

theorem layer_plain_production_return_increment_exact (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0) :
    layerNumericPlainRawReturnIncrement counts = layerPlainProductionPlacedReturnIncrement counts := by
  have selected := layer_plain_guarded_matrix_selected_placed_zero summary populations counts guard supported
  have idle := layer_plain_guarded_matrix_idle_wrong_cell_zero summary populations counts guard supported
  simp [layerNumericPlainRawReturnIncrement, layerPlainProductionPlacedReturnIncrement,
    layerPlainSourceTagListing, layerOutgoingCellClasses, productListing, listProduct, boolListing,
    layerPlacementCohortListing, bitValue, selected .previous (by decide), selected .older (by decide),
    idle .unplaced false false false (Or.inl rfl) (false, true) (by decide),
    idle .unplaced false false false (Or.inl rfl) (true, true) (by decide),
    idle .unplaced false false true (Or.inl rfl) (false, true) (by decide),
    idle .unplaced false false true (Or.inl rfl) (true, true) (by decide),
    idle .unplaced false true false (Or.inl rfl) (false, true) (by decide),
    idle .unplaced false true false (Or.inl rfl) (true, true) (by decide),
    idle .unplaced false true true (Or.inl rfl) (false, true) (by decide),
    idle .unplaced false true true (Or.inl rfl) (true, true) (by decide),
    idle .unplaced true false false (Or.inl rfl) (false, true) (by decide),
    idle .unplaced true false false (Or.inl rfl) (true, true) (by decide),
    idle .unplaced true false true (Or.inl rfl) (false, true) (by decide),
    idle .unplaced true false true (Or.inl rfl) (true, true) (by decide),
    idle .unplaced true true false (Or.inl rfl) (false, true) (by decide),
    idle .unplaced true true false (Or.inl rfl) (true, true) (by decide),
    idle .unplaced true true true (Or.inl rfl) (false, true) (by decide),
    idle .unplaced true true true (Or.inl rfl) (true, true) (by decide),
    idle .previous true false false (Or.inr rfl) (false, true) (by decide),
    idle .previous true false false (Or.inr rfl) (true, true) (by decide),
    idle .previous true true false (Or.inr rfl) (false, true) (by decide),
    idle .previous true true false (Or.inr rfl) (true, true) (by decide),
    idle .older true false false (Or.inr rfl) (false, true) (by decide),
    idle .older true false false (Or.inr rfl) (true, true) (by decide),
    idle .older true true false (Or.inr rfl) (false, true) (by decide),
    idle .older true true false (Or.inr rfl) (true, true) (by decide), Nat.add_assoc]

theorem layer_plain_supported_successor_class_list [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    let child := layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch
    layerPlainProductionClassList (layerPlainProductionCacheData child).olderPhysical =
      layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)) := by
  have classes := (layer_plain_supported_successor_physical_cache frees plan selected old valid summary matrix
    supported chosen selectionMatch).2.1
  exact congrArg layerPlainProductionClassList classes

end ReducibleFlow.Formal

