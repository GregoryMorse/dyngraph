module
public import LabeledTableDependencies
public import Init.Data.List.Sort.Lemmas

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

instance labeledTableWithinDecidable (bound : Nat) (address : LabeledTableAddress) :
    Decidable (LabeledTableWithin bound address) := by
  cases address <;> unfold LabeledTableWithin <;> infer_instance

def labeledTableRawCells (bound : Nat) : List LabeledTableAddress :=
  let points := List.range (bound + 1)
  let pairs := listProduct points points
  let triples := listProduct points pairs
  let quadruples := listProduct points triples
  ((List.range (bound * bound + 1)).map LabeledTableAddress.dyadic) ++
    pairs.map (fun p => .binomial p.1 p.2) ++
    points.map LabeledTableAddress.strong ++
    pairs.map (fun p => .blocks p.1 p.2) ++
    pairs.map (fun p => .acyclic p.1 p.2) ++
    triples.map (fun p => .reachable p.1 p.2.1 p.2.2) ++
    triples.map (fun p => .marked p.1 p.2.1 p.2.2) ++
    quadruples.map (fun p => .markedReachable p.1 p.2.1 p.2.2.1 p.2.2.2) ++
    points.map LabeledTableAddress.source ++ points.map LabeledTableAddress.rooted

def labeledTableCells (bound : Nat) : List LabeledTableAddress :=
  (labeledTableRawCells bound).filter (fun address => decide (LabeledTableWithin bound address))

def labeledTableOrderedCells (bound : Nat) : List LabeledTableAddress :=
  (labeledTableCells bound).mergeSort (fun first second => decide (labeledTableRank bound first ≤ labeledTableRank bound second))

theorem labeled_table_raw_cells_complete (bound : Nat) (address : LabeledTableAddress)
    (bounded : LabeledTableWithin bound address) : address ∈ labeledTableRawCells bound := by
  cases address <;>
    simp only [LabeledTableWithin] at bounded <;>
    simp [labeledTableRawCells, mem_listProduct, List.mem_range, Nat.lt_succ_iff] <;>
    first
    | omega
    | (refine ⟨_, _, _, ?_, rfl, rfl, rfl⟩; omega)
    | (refine ⟨_, _, _, _, ?_, rfl, rfl, rfl, rfl⟩; omega)

theorem labeled_table_cells_member (bound : Nat) (address : LabeledTableAddress) :
    address ∈ labeledTableCells bound ↔ LabeledTableWithin bound address := by
  simp only [labeledTableCells, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun member => member.2, fun bounded => ⟨labeled_table_raw_cells_complete _ _ bounded, bounded⟩⟩

theorem labeled_table_ordered_cells_member (bound : Nat) (address : LabeledTableAddress) :
    address ∈ labeledTableOrderedCells bound ↔ LabeledTableWithin bound address := by
  rw [labeledTableOrderedCells, List.mem_mergeSort, labeled_table_cells_member]

theorem labeled_table_ordered_cells_sorted (bound : Nat) :
    (labeledTableOrderedCells bound).Pairwise (fun first second => labeledTableRank bound first ≤ labeledTableRank bound second) := by
  have sorted := List.pairwise_mergeSort
    (le := fun first second => decide (labeledTableRank bound first ≤ labeledTableRank bound second))
    (by intro first second third; simp only [decide_eq_true_eq]; omega)
    (by intro first second; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (labeledTableCells bound)
  simpa only [labeledTableOrderedCells, decide_eq_true_eq] using sorted

theorem labeled_table_raw_cells_length (bound : Nat) :
    (labeledTableRawCells bound).length = bound * bound + 1 + 3 * (bound + 1) +
      3 * (bound + 1) ^ 2 + 2 * (bound + 1) ^ 3 + (bound + 1) ^ 4 := by
  simp only [labeledTableRawCells, List.length_append, List.length_map, listProduct_length, List.length_range]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  omega

theorem positive_power_step (base exponent : Nat) (positive : 1 ≤ base) : base ^ exponent ≤ base ^ (exponent + 1) := by
  rw [Nat.pow_succ]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (base ^ exponent) positive

theorem labeled_table_cells_length_bound (bound : Nat) :
    (labeledTableCells bound).length ≤ 10 * (bound + 1) ^ 4 := by
  have filterBound := List.length_filter_le (fun address => decide (LabeledTableWithin bound address)) (labeledTableRawCells bound)
  have first := positive_power_step (bound + 1) 1 (by omega)
  have second := positive_power_step (bound + 1) 2 (by omega)
  have third := positive_power_step (bound + 1) 3 (by omega)
  have square : bound * bound + 1 ≤ (bound + 1) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega
  rw [labeled_table_raw_cells_length] at filterBound
  simp only [Nat.pow_one, Nat.reduceAdd] at first second third
  change ((labeledTableRawCells bound).filter (fun address => decide (LabeledTableWithin bound address))).length ≤ _
  omega

theorem labeled_table_ordered_cells_length_bound (bound : Nat) :
    (labeledTableOrderedCells bound).length ≤ 10 * (bound + 1) ^ 4 := by
  rw [labeledTableOrderedCells, List.length_mergeSort]
  exact labeled_table_cells_length_bound bound

end ReducibleFlow.Formal

