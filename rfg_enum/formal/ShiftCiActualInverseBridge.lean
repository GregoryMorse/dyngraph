module
public import ShiftCiSourceExecution

@[expose] public section

/-! The ACTUAL _inv_ggf(D) producer supplies canonical unique dictionaries
to the literal _shift_ci loop. Whole shifted rows, full length, initial
zero dictionary and every supported prior-profile getter are proved;
source correctness is not assumed from a hash or finite controls. -/
namespace ReducibleFlow.Formal

theorem ggf_accumulate_canonical_keys (steps dictionary : GgfWordTable)
    (stepKeys : ∀ entry, entry ∈ steps → sortedMassList entry.fst = entry.fst)
    (oldKeys : ∀ entry, entry ∈ dictionary → sortedMassList entry.fst = entry.fst) :
    ∀ entry, entry ∈ ggfDictionaryAccumulate steps dictionary → sortedMassList entry.fst = entry.fst := by
  induction steps generalizing dictionary with
  | nil => exact oldKeys
  | cons head tail ih =>
    exact ih (weightedTableInsert head dictionary)
      (fun entry member => stepKeys entry (List.mem_cons.mpr (Or.inr member)))
      (weighted_table_insert_preserves_key_property head dictionary (fun key => sortedMassList key = key)
        (stepKeys head List.mem_cons_self) oldKeys)

theorem ggf_inverse_source_steps_canonical (blocks previous : List GgfWordTable) (row : Nat) :
    ∀ entry, entry ∈ ggfSourceInverseSteps blocks previous row → sortedMassList entry.fst = entry.fst := by
  intro entry member
  unfold ggfSourceInverseSteps at member
  obtain ⟨index, _, localMember⟩ := List.mem_flatMap.mp member
  obtain ⟨right, _, localMember⟩ := List.mem_flatMap.mp localMember
  obtain ⟨left, _, equal⟩ := List.mem_map.mp localMember
  cases equal
  change sortedMassList (sortedMassList (left.fst ++ right.fst)) = sortedMassList (left.fst ++ right.fst)
  exact sorted_mass_permutation_equal (sorted_mass_list_permutation (left.fst ++ right.fst))

theorem ggf_inverse_source_level_canonical (blocks previous : List GgfWordTable) (row : Nat) :
    ∀ entry, entry ∈ ggfSourceInverseLevel blocks previous row → sortedMassList entry.fst = entry.fst :=
  ggf_accumulate_canonical_keys _ [] (ggf_inverse_source_steps_canonical blocks previous row)
    (fun _ member => False.elim (List.not_mem_nil member))

theorem ggf_inverse_source_output_canonical (blocks : List GgfWordTable) (row : Nat)
    (bounded : row < (ggfSourceInverse blocks).length) :
    ∀ entry, entry ∈ (ggfSourceInverse blocks).getD row [] → sortedMassList entry.fst = entry.fst := by
  cases row with
  | zero =>
    rw [ggf_source_inverse_zero_row]
    intro entry member
    have same : entry = ([], 1) := List.mem_singleton.mp member
    cases same
    simp [sortedMassList]
  | succ row =>
    rw [ggf_source_inverse_succ_row blocks row bounded]
    exact ggf_inverse_source_level_canonical _ _ _

def shiftCiActualSignedInverse (loops : Bool) (bound : Nat) (mult : Int) : List GgfWordTable :=
  shiftCiSourceLevels (ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))) mult

theorem shift_ci_actual_signed_inverse_length (loops : Bool) (bound : Nat) (mult : Int) :
    (shiftCiActualSignedInverse loops bound mult).length = bound + 2 := by
  rw [shiftCiActualSignedInverse, shift_ci_source_levels_length, ggf_source_inverse_length, ggf_profile_levels_length,
    Nat.max_eq_right (by omega)]

theorem shift_ci_actual_signed_inverse_initial (loops : Bool) (bound : Nat) (mult : Int) :
    (shiftCiActualSignedInverse loops bound mult).getD 0 [] = [([], 0)] := rfl

theorem shift_ci_actual_signed_inverse_complete_written_row (loops : Bool) (bound : Nat) (mult : Int)
    (row : Nat) (bounded : row < bound + 1) :
    (shiftCiActualSignedInverse loops bound mult).getD (row + 1) [] =
      shiftCiSourceSteps (row + 1) mult
        ((ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))).getD row []) := by
  let blocks := ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)
  have before : row < (ggfSourceInverse blocks).length := by
    simpa only [blocks, ggf_source_inverse_length, ggf_profile_levels_length, Nat.max_eq_right (by omega : 1 ≤ bound + 1)] using bounded
  rw [shiftCiActualSignedInverse, shift_ci_source_written_row _ mult row before]
  exact shift_ci_actual_assignment_row_complete _ _ _
    (ggf_source_inverse_output_unique blocks row before) (ggf_inverse_source_output_canonical blocks row before)

theorem shift_ci_actual_signed_inverse_profile_getter (loops : Bool) (bound : Nat) (mult : Int)
    (row : Nat) (bounded : row < bound + 1) (partition : CyclePartition row) :
    ggfDictionaryLookup ((shiftCiActualSignedInverse loops bound mult).getD (row + 1) [])
      (shiftCiSourceKey (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition))) =
      ((row + 1 : Nat) : Int) * sccSourceProfileSignedCell loops (cyclePartitionNumericProfile row partition) * mult := by
  let blocks := ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)
  have before : row < (ggfSourceInverse blocks).length := by
    simpa only [blocks, ggf_source_inverse_length, ggf_profile_levels_length, Nat.max_eq_right (by omega : 1 ≤ bound + 1)] using bounded
  have canonical : sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition)) =
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ one two => Nat.le_antisymm one two)
      (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) (sorted_mass_list_permutation _)
  rw [shiftCiActualSignedInverse, shift_ci_source_written_row _ mult row before,
    shift_ci_source_entire_row_lookup _ _ _ (ggf_source_inverse_output_unique blocks row before)
      (ggf_inverse_source_output_canonical blocks row before) _ canonical,
    ggf_source_inverse_actual_scc_profile_getter loops bound row bounded partition]

theorem shift_ci_actual_signed_inverse_no_unit_zero (loops : Bool) (bound : Nat) (mult : Int)
    (row : Nat) (bounded : row < bound + 1) (key : List Nat) (noUnit : 1 ∉ key) :
    ggfDictionaryLookup ((shiftCiActualSignedInverse loops bound mult).getD (row + 1) []) key = 0 := by
  let blocks := ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)
  have before : row < (ggfSourceInverse blocks).length := by
    simpa only [blocks, ggf_source_inverse_length, ggf_profile_levels_length, Nat.max_eq_right (by omega : 1 ≤ bound + 1)] using bounded
  rw [shiftCiActualSignedInverse, shift_ci_source_written_row _ mult row before]
  exact shift_ci_source_no_unit_key_zero _ _ _ (ggf_source_inverse_output_unique blocks row before)
    (ggf_inverse_source_output_canonical blocks row before) key noUnit

def shiftCiActualSignedInverseSlice (loops : Bool) (bound : Nat) (mult : Int) : List GgfWordTable :=
  (shiftCiActualSignedInverse loops bound mult).take (bound + 1)

theorem shift_ci_actual_signed_inverse_slice_length (loops : Bool) (bound : Nat) (mult : Int) :
    (shiftCiActualSignedInverseSlice loops bound mult).length = bound + 1 := by
  rw [shiftCiActualSignedInverseSlice, List.length_take, shift_ci_actual_signed_inverse_length,
    Nat.min_eq_left (by omega)]

theorem shift_ci_actual_signed_inverse_slice_read (loops : Bool) (bound : Nat) (mult : Int)
    (index : Nat) (bounded : index < bound + 1) :
    (shiftCiActualSignedInverseSlice loops bound mult).getD index [] =
      (shiftCiActualSignedInverse loops bound mult).getD index [] := by
  simp only [shiftCiActualSignedInverseSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt bounded]

theorem shift_ci_actual_signed_inverse_slice_profile_getter (loops : Bool) (bound : Nat) (mult : Int)
    (row : Nat) (bounded : row + 1 < bound + 1) (partition : CyclePartition row) :
    ggfDictionaryLookup ((shiftCiActualSignedInverseSlice loops bound mult).getD (row + 1) [])
      (shiftCiSourceKey (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition))) =
      ((row + 1 : Nat) : Int) * sccSourceProfileSignedCell loops (cyclePartitionNumericProfile row partition) * mult := by
  rw [shift_ci_actual_signed_inverse_slice_read loops bound mult (row + 1) bounded]
  exact shift_ci_actual_signed_inverse_profile_getter loops bound mult row (by omega) partition

end ReducibleFlow.Formal

