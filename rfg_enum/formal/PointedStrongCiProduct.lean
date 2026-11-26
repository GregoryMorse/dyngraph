module
public import PointedStrongCiCounts
public import CiSourceConvolution

@[expose] public section

/-! Complete actual Point(S)*exp(-S) input of _pointed_initially and
_doubly_pointed. Every signed profile/word/order, including all zero
and unsupported cells, uses genuine native Strong and SCC inverse counts. -/
namespace ReducibleFlow.Formal

noncomputable def actualStrongCiProfileSeries (loops : Bool) : GgfProfileSeries :=
  fun row output => if row = 0 then 0 else actualStrongClassCoefficient loops (cyclePartitionNumericProfile row output)

noncomputable def actualPointedStrongCiProfileSeries (loops : Bool) : GgfProfileSeries :=
  fun row output => actualStrongCiProfileSeries loops row output * (output.val 1 : Int)

theorem ci_profile_table_whole_unsupported_zero (series : GgfProfileSeries) (row : Nat) (key : List Nat)
    (unsupported : ∀ output : CyclePartition row,
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) ≠ key) :
    weightedTableLookup (ggfProfileTable series row) key = 0 := by
  unfold weightedTableLookup weightedTableObservation ggfProfileTable
  rw [List.map_map]
  have zero := List.map_congr_left (l := (oeisArithmeticCyclePartitionListing row).elements)
    (fun output _ => by
      change series row output * (if unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) = key then 1 else 0) = (0 : Int)
      rw [ite_eq_right (unsupported output), Int.mul_zero])
  exact (congrArg List.sum zero).trans (sum_map_zero_integer _)

theorem strong_ci_source_whole_actual_profile_table (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((strongCiSource loops bound).getD row []) key =
      weightedTableLookup (ggfProfileTable (actualStrongCiProfileSeries loops) row) key := by
  classical
  cases row with
  | zero =>
    rw [strong_ci_source_empty_native_getter]
    unfold weightedTableLookup weightedTableObservation ggfProfileTable
    rw [List.map_map]
    simp only [Function.comp_def, actualStrongCiProfileSeries, ite_true, Int.zero_mul]
    exact (sum_map_zero_integer _).symm
  | succ n =>
    by_cases represented : ∃ output : CyclePartition (n + 1),
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n + 1) output) = key
    · obtain ⟨output, same⟩ := represented
      rw [← same, strong_ci_source_actual_profile_getter loops bound (n + 1) (Nat.zero_lt_succ _) bounded output,
        ggf_profile_table_whole_supported_getter]
      simp only [actualStrongCiProfileSeries, Nat.add_one_ne_zero, ite_false]
    · rw [strong_ci_source_whole_unsupported_key_zero loops bound (n + 1) (Nat.zero_lt_succ _) bounded key
        (fun output same => represented ⟨output, same⟩),
        ci_profile_table_whole_unsupported_zero _ _ key (fun output same => represented ⟨output, same⟩)]

theorem point_ci_source_complete_profile_table (series : GgfProfileSeries) (row : Nat) :
    ciSourceMarkTable (fun key => key.count 1) (ggfProfileTable series row) =
      ggfProfileTable (fun order output => series order output * (output.val 1 : Int)) row := by
  unfold ciSourceMarkTable ggfProfileTable
  rw [List.map_map]
  apply List.map_congr_left
  intro output _
  simp only [Function.comp_def, unrestricted_profile_word_multiplicity]
  rfl

theorem pointed_strong_ci_source_whole_actual_profile_table (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pointedStrongCiSource loops bound).getD row []) key =
      weightedTableLookup (ggfProfileTable (actualPointedStrongCiProfileSeries loops) row) key := by
  rw [pointedStrongCiSource, point_ci_source_whole_getter _ _ _ (strong_ci_source_output_unique loops bound row bounded),
    strong_ci_source_whole_actual_profile_table loops bound row bounded key]
  unfold actualPointedStrongCiProfileSeries
  rw [← point_ci_source_complete_profile_table, ci_source_mark_table_weighted_lookup]

def pointedStrongInverseCiSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ciSourceMultiply (pointedStrongCiSource loops bound) (strongPrimitiveSourceInput loops bound)

theorem pointed_strong_ci_source_length (loops : Bool) (bound : Nat) :
    (pointedStrongCiSource loops bound).length = bound + 1 := by
  rw [pointedStrongCiSource, pointCiSource, ci_source_mark_length, strong_ci_source_length]

theorem pointed_strong_ci_source_output_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((pointedStrongCiSource loops bound).getD row []).map Prod.fst).Nodup := by
  rw [pointedStrongCiSource, pointCiSource, ci_source_mark_complete_row]
  exact ci_source_mark_table_unique _ _ (strong_ci_source_output_unique loops bound row bounded)

theorem pointed_strong_inverse_ci_source_length (loops : Bool) (bound : Nat) :
    (pointedStrongInverseCiSource loops bound).length = bound + 1 := by
  rw [pointedStrongInverseCiSource, ci_source_multiply_length, pointed_strong_ci_source_length,
    strong_primitive_source_input_length, Nat.min_self]

theorem pointed_strong_inverse_ci_source_complete_actual_count (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pointedStrongInverseCiSource loops bound).getD row []) key =
      ciProfileConvolution (actualPointedStrongCiProfileSeries loops) (sccSourceSignedProfileSeries loops) row key := by
  let left := pointedStrongCiSource loops bound
  let right := strongPrimitiveSourceInput loops bound
  let leftModel := ggfProfileLevels (actualPointedStrongCiProfileSeries loops) (bound + 1)
  let rightModel := ggfProfileLevels (sccSourceSignedProfileSeries loops) (bound + 1)
  have first : ∀ order, order ≤ row → ∀ word,
      weightedTableLookup (left.getD order []) word = weightedTableLookup (leftModel.getD order []) word := by
    intro order within word
    have valid : order < bound + 1 := by omega
    rw [← ggf_dictionary_lookup_model _ word (pointed_strong_ci_source_output_unique loops bound order valid),
      pointed_strong_ci_source_whole_actual_profile_table loops bound order valid word]
    exact (congrArg (fun table => weightedTableLookup table word)
      (ggf_profile_levels_getter (actualPointedStrongCiProfileSeries loops) (bound + 1) order valid)).symm
  have second : ∀ order, order ≤ row → ∀ word,
      weightedTableLookup (right.getD order []) word = weightedTableLookup (rightModel.getD order []) word := by
    intro order within word
    have valid : order < bound + 1 := by omega
    have sourceBound : order < (ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))).length := by
      rw [ggf_source_inverse_length, ggf_profile_levels_length]
      omega
    dsimp only [right, strongPrimitiveSourceInput, rightModel]
    rw [← ggf_dictionary_lookup_model _ word (ggf_source_inverse_output_unique _ order sourceBound)]
    exact ggf_source_inverse_actual_scc_count loops bound order valid word
  have real := ci_source_multiply_native_getter left right row
    (by rw [pointed_strong_ci_source_length, strong_primitive_source_input_length, Nat.min_self]; exact bounded) key
  have changed := ci_source_convolution_complete_lookup_ext left leftModel right rightModel row first second key
  have model := ci_complete_profile_source_export (actualPointedStrongCiProfileSeries loops) (sccSourceSignedProfileSeries loops)
    (bound + 1) (bound + 1) row (by simpa only [Nat.min_self] using bounded) key
  exact real.trans (changed.trans ((ci_source_multiply_native_getter leftModel rightModel row
    (by rw [ggf_profile_levels_length, ggf_profile_levels_length, Nat.min_self]; exact bounded) key).symm.trans model))

end ReducibleFlow.Formal

