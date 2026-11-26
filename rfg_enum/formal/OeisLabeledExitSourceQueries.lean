module
public import OeisLabeledExitExports
public import StandaloneLabeledCfgOperators

@[expose] public section

/-! Written positive-column sums and the actual core tuple rows 4/5 and
n-1 getters. This is a mathematical/core-native entry bridge; the separate
hand-written standalone PROGRAM's full six-row execution remains required. -/
namespace ReducibleFlow.Formal

theorem oeis_labeled_exit_g3_positive_sum (bound a n : Nat) (positive : 0 < bound)
    (frame : a + n ≤ bound) :
    IntPrefixSum (n + 1) (fun k => oeisLabeledExitG3 bound a n k) =
      ((List.range' 1 n).map (fun k => oeisLabeledExitG3 bound a n k)).sum := by
  rw [int_prefix_sum_head, oeis_labeled_exit_g3_count bound a n 0 positive frame (Nat.zero_le _),
    region_co_reach_pointed_number_zero_blocks, Int.natCast_zero, Int.zero_add,
    standalone_cfg_prefix_as_range, List.range'_eq_map_range, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp_def]
  rw [Nat.add_comm 1 k]

theorem oeis_labeled_exit_g2_positive_sum (bound n : Nat) (nonempty : 0 < n)
    (frame : 1 + n ≤ bound) :
    IntPrefixSum (n + 1) (fun k => oeisLabeledExitG2 bound n k) =
      ((List.range' 1 n).map (fun k => oeisLabeledExitG2 bound n k)).sum := by
  rw [int_prefix_sum_head, oeis_labeled_exit_g2_count bound n 0 frame (Nat.zero_le _),
    region_co_reach_sink_zero_column, ite_eq_right (show n ≠ 0 by omega), Int.natCast_zero, Int.zero_add,
    standalone_cfg_prefix_as_range, List.range'_eq_map_range, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp_def]
  rw [Nat.add_comm 1 k]

theorem oeis_labeled_exit_r2_written_sum (bound n : Nat) (frame : n + 2 ≤ bound) :
    oeisLabeledExitR2 bound (n + 2) = labeledTableCache bound (.strong (n + 2)) +
      ((List.range' 1 (n + 1)).map (fun a => (Binomial n (a - 1) : Int) *
        labeledTableCache bound (.strong a) *
          ((List.range' 1 (n + 2 - a)).map (fun k => oeisLabeledExitG3 bound a (n + 2 - a) k)).sum)).sum := by
  rw [oeisLabeledExitR2]
  apply congrArg (fun count : Int => labeledTableCache bound (.strong (n + 2)) + count)
  rw [standalone_cfg_prefix_as_range, List.range'_eq_map_range, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m member
  have smaller := List.mem_range.mp member
  dsimp only [Function.comp_def]
  rw [Nat.add_comm 1 m, Nat.add_sub_cancel]
  rw [oeis_labeled_exit_g3_positive_sum bound (m + 1) (n + 2 - (m + 1)) (by omega) (by omega)]

theorem oeis_labeled_exit_s2_written_sum (bound n : Nat) (frame : n + 3 ≤ bound) :
    oeisLabeledExitS2 bound (n + 3) = 2 *
      ((List.range' 1 (n + 1)).map (fun k => oeisLabeledExitG2 bound (n + 1) k)).sum := by
  rw [oeisLabeledExitS2, oeis_labeled_exit_g2_positive_sum bound (n + 1) (by omega) (by omega)]

def oeisLabeledCoreNativeRows (bound : Nat) : List (List Nat) :=
  [A398465NativeTable bound, A394955NativeTable bound, A397470NativeTable bound,
    List.ofFn (fun i : Fin bound =>
      (((List.range' 1 (i.val + 1)).map (fun k => labeledTableCache bound (.acyclic (i.val + 1) k))).sum).toNat),
    A397655NativeTable bound, A397967NativeTable bound]

theorem oeis_labeled_core_native_row_count (bound : Nat) : (oeisLabeledCoreNativeRows bound).length = 6 := rfl

theorem oeis_labeled_core_r2_row (bound : Nat) :
    (oeisLabeledCoreNativeRows bound).getD 4 [] = A397655NativeTable bound := rfl

theorem oeis_labeled_core_s2_row (bound : Nat) :
    (oeisLabeledCoreNativeRows bound).getD 5 [] = A397967NativeTable bound := rfl

def A397655CoreNativeQuery (n : Nat) : Nat :=
  if n = 0 then 1 else
    ((oeisLabeledCoreNativeRows (oeisLabeledReferenceCapacity n)).getD 4 []).getD (n - 1) 0

def A397967CoreNativeQuery (n : Nat) : Nat :=
  if n = 0 then 1 else
    ((oeisLabeledCoreNativeRows (oeisLabeledReferenceCapacity n)).getD 5 []).getD (n - 1) 0

theorem a397655_core_native_export (n : Nat) : A397655CoreNativeQuery n = A397655EntryNumber n := by
  by_cases empty : n = 0
  · subst n
    rfl
  · rw [A397655CoreNativeQuery, ite_eq_right empty, oeis_labeled_core_r2_row,
      a397655_reference_query n (by omega), a397655_reference_capacity_export, a397655_native_export]

theorem a397967_core_native_export (n : Nat) : A397967CoreNativeQuery n = A397967EntryNumber n := by
  by_cases empty : n = 0
  · subst n
    rfl
  · rw [A397967CoreNativeQuery, ite_eq_right empty, oeis_labeled_core_s2_row,
      a397967_reference_query n (by omega), a397967_reference_capacity_export, a397967_native_export]

def oeisLabeledExitNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "labeled_reducible_cfgs_single_sink" then some (A397655NativeTable bound) else
  if name = "labeled_reducible_ss_single_sink" then some (A397967NativeTable bound) else none

theorem a397655_literal_name (bound : Nat) :
    oeisLabeledExitNativeSequence "labeled_reducible_cfgs_single_sink" bound =
      some (List.ofFn (fun i : Fin bound => A397655EntryNumber (i.val + 1))) := by
  rw [oeisLabeledExitNativeSequence, ite_eq_left rfl, a397655_complete_native_table]

theorem a397967_literal_name (bound : Nat) :
    oeisLabeledExitNativeSequence "labeled_reducible_ss_single_sink" bound =
      some (List.ofFn (fun i : Fin bound => A397967EntryNumber (i.val + 1))) := by
  rw [oeisLabeledExitNativeSequence,
    ite_eq_right (show "labeled_reducible_ss_single_sink" ≠ "labeled_reducible_cfgs_single_sink" by decide),
    ite_eq_left rfl, a397967_complete_native_table]

end ReducibleFlow.Formal

