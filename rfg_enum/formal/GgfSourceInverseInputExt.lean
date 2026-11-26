module
public import PythonGraphCiSource

@[expose] public section

/-! Entire actual inverse recurrence covaries with EVERY block getter,
including signed/unsupported keys and arbitrary dictionary order. -/
namespace ReducibleFlow.Formal

theorem ggf_source_inverse_observe_block_lookup_ext (first second : List GgfWordTable) (n i : Nat)
    (same : ∀ key, weightedTableLookup (first.getD i []) key = weightedTableLookup (second.getD i []) key)
    (key word : List Nat) : ggfSourceInverseObserve first n i key word = ggfSourceInverseObserve second n i key word := by
  have observed := weighted_table_lookup_observation_ext _ _ same
    (fun added => if sortedMassList (added ++ word) = key then
      (Binomial n i : Int) * (2 ^ unrestrictedCycleCross added word : Nat) else 0)
  have expand : ∀ blocks : List GgfWordTable,
      ggfSourceInverseObserve blocks n i key word = weightedTableObservation (blocks.getD i [])
        (fun added => if sortedMassList (added ++ word) = key then
          (Binomial n i : Int) * (2 ^ unrestrictedCycleCross added word : Nat) else 0) := by
    intro blocks
    unfold ggfSourceInverseObserve weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    dsimp only
    by_cases hit : sortedMassList (entry.fst ++ word) = key
    · rw [ite_eq_left hit, ite_eq_left hit]
      simp only [Int.mul_assoc, Int.mul_comm]
    · rw [ite_eq_right hit, ite_eq_right hit, Int.mul_zero]
  exact (expand first).trans (observed.trans (expand second).symm)

theorem ggf_source_inverse_coefficient_complete_input_ext
    (firstBlocks secondBlocks firstPrevious secondPrevious : List GgfWordTable) (n : Nat)
    (blocks : ∀ row, row ≤ n → ∀ key, weightedTableLookup (firstBlocks.getD row []) key = weightedTableLookup (secondBlocks.getD row []) key)
    (previous : ∀ row, row < n → ∀ key, weightedTableLookup (firstPrevious.getD row []) key = weightedTableLookup (secondPrevious.getD row []) key)
    (key : List Nat) :
    ggfSourceInverseCoefficient firstBlocks firstPrevious n key = ggfSourceInverseCoefficient secondBlocks secondPrevious n key := by
  rw [ggf_source_inverse_coefficient_observation, ggf_source_inverse_coefficient_observation]
  apply congrArg (fun value : Int => -value)
  apply int_prefix_sum_congr
  intro index bound
  have first := weighted_table_lookup_observation_ext _ _ (previous (n - (index + 1)) (by omega))
    (ggfSourceInverseObserve firstBlocks n (index + 1) key)
  refine first.trans ?_
  apply congrArg (weightedTableObservation (secondPrevious.getD (n - (index + 1)) []))
  funext word
  exact ggf_source_inverse_observe_block_lookup_ext firstBlocks secondBlocks n (index + 1)
    (blocks _ (by omega)) key word

theorem ggf_source_inverse_every_input_getter_ext (first second : List GgfWordTable) (row : Nat)
    (firstBound : row < (ggfSourceInverse first).length) (secondBound : row < (ggfSourceInverse second).length)
    (same : ∀ index, index ≤ row → ∀ key, weightedTableLookup (first.getD index []) key = weightedTableLookup (second.getD index []) key)
    (key : List Nat) :
    ggfDictionaryLookup ((ggfSourceInverse first).getD row []) key = ggfDictionaryLookup ((ggfSourceInverse second).getD row []) key := by
  induction row using Nat.strongRecOn generalizing key with
  | ind row ih =>
    cases row with
    | zero => rw [ggf_source_inverse_zero_row, ggf_source_inverse_zero_row]
    | succ n =>
      rw [ggf_source_inverse_whole_cached_recurrence first n firstBound,
        ggf_source_inverse_whole_cached_recurrence second n secondBound,
        ggf_source_inverse_complete_coefficient, ggf_source_inverse_complete_coefficient]
      apply ggf_source_inverse_coefficient_complete_input_ext _ _ _ _ (n + 1) same
      intro earlier before word
      have firstValid : earlier < (ggfSourceInverse first).length := by omega
      have secondValid : earlier < (ggfSourceInverse second).length := by omega
      rw [← ggf_dictionary_lookup_model _ word (ggf_source_inverse_output_unique first earlier firstValid),
        ← ggf_dictionary_lookup_model _ word (ggf_source_inverse_output_unique second earlier secondValid)]
      exact ih earlier before firstValid secondValid (fun index within => same index (by omega)) word

end ReducibleFlow.Formal

