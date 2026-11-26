module
public import GgfSourceInverseExecution
public import FiniteWeightedObservationExt

@[expose] public section

/-! The actual inverse recurrence depends only on complete earlier-row
coefficients, regardless of dictionary order or retained zero cells.
Its causal solution is unique at every supported native query. -/
namespace ReducibleFlow.Formal

def ggfSourceInverseObserve (blocks : List GgfWordTable) (n i : Nat) (key word : List Nat) : Int :=
  ((blocks.getD i []).map (fun leftEntry =>
    if sortedMassList (leftEntry.fst ++ word) = key then
      (Binomial n i : Int) * leftEntry.snd * (2 ^ unrestrictedCycleCross leftEntry.fst word : Nat)
    else 0)).sum

theorem ggf_source_inverse_coefficient_observation (blocks previous : List GgfWordTable) (n : Nat) (key : List Nat) :
    ggfSourceInverseCoefficient blocks previous n key =
      -IntPrefixSum n (fun index => weightedTableObservation (previous.getD (n - (index + 1)) [])
        (ggfSourceInverseObserve blocks n (index + 1) key)) := by
  unfold ggfSourceInverseCoefficient
  apply congrArg (fun value : Int => -value)
  apply int_prefix_sum_congr
  intro index _
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightEntry _
  unfold ggfSourceInverseObserve
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftEntry _
  by_cases hit : sortedMassList (leftEntry.fst ++ rightEntry.fst) = key
  · rw [ite_eq_left hit, ite_eq_left hit]
    simp only [Int.mul_assoc]
  · rw [ite_eq_right hit, ite_eq_right hit, Int.mul_zero]

theorem ggf_source_inverse_coefficient_earlier_lookup_ext (blocks first second : List GgfWordTable) (n : Nat)
    (earlier : ∀ row, row < n → ∀ key,
      weightedTableLookup (first.getD row []) key = weightedTableLookup (second.getD row []) key)
    (key : List Nat) :
    ggfSourceInverseCoefficient blocks first n key = ggfSourceInverseCoefficient blocks second n key := by
  rw [ggf_source_inverse_coefficient_observation, ggf_source_inverse_coefficient_observation]
  apply congrArg (fun value : Int => -value)
  apply int_prefix_sum_congr
  intro index bounded
  exact weighted_table_lookup_observation_ext _ _
    (earlier _ (by omega)) (ggfSourceInverseObserve blocks n (index + 1) key)

theorem ggf_source_inverse_whole_coefficient_unique (blocks model : List GgfWordTable)
    (initial : ∀ key, weightedTableLookup (model.getD 0 []) key = weightedTableLookup [([], 1)] key)
    (recurrence : ∀ n, n + 1 < (ggfSourceInverse blocks).length → ∀ key,
      weightedTableLookup (model.getD (n + 1) []) key =
        ggfSourceInverseCoefficient blocks model (n + 1) key)
    (row : Nat) (bounded : row < (ggfSourceInverse blocks).length) (key : List Nat) :
    ggfDictionaryLookup ((ggfSourceInverse blocks).getD row []) key =
      weightedTableLookup (model.getD row []) key := by
  induction row using Nat.strongRecOn generalizing key with
  | ind row ih =>
    cases row with
    | zero =>
      rw [ggf_source_inverse_zero_row, ggf_dictionary_lookup_model _ key (by simp)]
      exact (initial key).symm
    | succ n =>
      rw [ggf_source_inverse_whole_cached_recurrence blocks n bounded, ggf_source_inverse_complete_coefficient]
      have same := ggf_source_inverse_coefficient_earlier_lookup_ext blocks (ggfSourceInverse blocks) model (n + 1)
        (by
          intro earlier before word
          have valid : earlier < (ggfSourceInverse blocks).length := by omega
          exact (ggf_dictionary_lookup_model ((ggfSourceInverse blocks).getD earlier []) word
            (ggf_source_inverse_output_unique blocks earlier valid)).symm.trans (ih earlier before valid word)) key
      exact same.trans (recurrence n bounded key).symm

end ReducibleFlow.Formal

