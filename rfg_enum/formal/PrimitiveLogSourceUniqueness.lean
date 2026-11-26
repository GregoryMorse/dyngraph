module
public import PrimitiveLogSourceExecution
public import FiniteWeightedObservationExt

@[expose] public section

/-! Full all-key causal uniqueness and representation independence.
Dictionary order and retained zero cells do not change observations. -/
namespace ReducibleFlow.Formal

def primitiveLogSourceObserve (input : List GgfWordTable) (n i : Nat) (key word : List Nat) : Int :=
  weightedTableObservation (input.getD i []) (fun added =>
    if sortedMassList (added ++ word) = key then (Binomial (n - 1) i : Int) else 0)

theorem primitive_log_source_coefficient_observation (input previous : List GgfWordTable) (n : Nat) (key : List Nat) :
    primitiveLogSourceCoefficient input previous n key =
      weightedTableLookup (input.getD n []) key -
        IntPrefixSum (n - 1) (fun index => weightedTableObservation (previous.getD (n - (index + 1)) [])
          (primitiveLogSourceObserve input n (index + 1) key)) := by
  unfold primitiveLogSourceCoefficient
  apply congrArg (weightedTableLookup (input.getD n []) key - ·)
  apply int_prefix_sum_congr
  intro index _
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro old _
  unfold primitiveLogSourceObserve weightedTableObservation
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro added _
  dsimp only
  by_cases hit : sortedMassList (added.fst ++ old.fst) = key
  · rw [ite_eq_left hit, ite_eq_left hit]
    simp only [Int.mul_comm, Int.mul_left_comm]
  · rw [ite_eq_right hit, ite_eq_right hit, Int.mul_zero, Int.mul_zero]

theorem primitive_log_source_coefficient_complete_lookup_ext
    (firstInput secondInput firstPrevious secondPrevious : List GgfWordTable) (n : Nat)
    (inputSame : ∀ row, row ≤ n → ∀ key,
      weightedTableLookup (firstInput.getD row []) key = weightedTableLookup (secondInput.getD row []) key)
    (previousSame : ∀ row, 0 < row → row < n → ∀ key,
      weightedTableLookup (firstPrevious.getD row []) key = weightedTableLookup (secondPrevious.getD row []) key)
    (key : List Nat) :
    primitiveLogSourceCoefficient firstInput firstPrevious n key =
      primitiveLogSourceCoefficient secondInput secondPrevious n key := by
  rw [primitive_log_source_coefficient_observation, primitive_log_source_coefficient_observation,
    inputSame n (Nat.le_refl n)]
  apply congrArg (weightedTableLookup (secondInput.getD n []) key - ·)
  apply int_prefix_sum_congr
  intro index bounded
  have inputBefore : index + 1 ≤ n := by omega
  have previousPositive : 0 < n - (index + 1) := by omega
  have previousBefore : n - (index + 1) < n := by omega
  have first := weighted_table_lookup_observation_ext
    (firstPrevious.getD (n - (index + 1)) []) (secondPrevious.getD (n - (index + 1)) [])
    (previousSame _ previousPositive previousBefore) (primitiveLogSourceObserve firstInput n (index + 1) key)
  refine first.trans ?_
  apply congrArg (weightedTableObservation (secondPrevious.getD (n - (index + 1)) []))
  funext word
  exact weighted_table_lookup_observation_ext _ _ (inputSame _ inputBefore)
    (fun added => if sortedMassList (added ++ word) = key then (Binomial (n - 1) (index + 1) : Int) else 0)

theorem primitive_log_source_whole_coefficient_unique (input reference model : List GgfWordTable)
    (inputUnique : ∀ row, row < input.length → ((input.getD row []).map Prod.fst).Nodup)
    (inputSame : ∀ row, row < input.length → ∀ key,
      weightedTableLookup (input.getD row []) key = weightedTableLookup (reference.getD row []) key)
    (initial : ∀ key, weightedTableLookup (model.getD 0 []) key = weightedTableLookup [([], 0)] key)
    (recurrence : ∀ n, n + 1 < (primitiveLogSource input).length → ∀ key,
      weightedTableLookup (model.getD (n + 1) []) key = primitiveLogSourceCoefficient reference model (n + 1) key)
    (row : Nat) (bounded : row < (primitiveLogSource input).length) (key : List Nat) :
    ggfDictionaryLookup ((primitiveLogSource input).getD row []) key = weightedTableLookup (model.getD row []) key := by
  induction row using Nat.strongRecOn generalizing key with
  | ind row ih =>
    cases row with
    | zero =>
      rw [primitive_log_source_zero_row, ggf_dictionary_lookup_model _ key (by simp)]
      exact (initial key).symm
    | succ n =>
      rw [primitive_log_source_complete_native_selector input inputUnique n bounded key]
      have same := primitive_log_source_coefficient_complete_lookup_ext input reference
        (primitiveLogSource input) model (n + 1) (by
          intro earlier within word
          have last : n + 1 < input.length := by rw [primitive_log_source_length] at bounded; omega
          exact inputSame earlier (by omega) word) (by
          intro earlier _ before word
          have valid : earlier < (primitiveLogSource input).length := by omega
          exact (ggf_dictionary_lookup_model ((primitiveLogSource input).getD earlier []) word
            (primitive_log_source_output_unique input inputUnique earlier valid)).symm.trans (ih earlier before valid word)) key
      exact same.trans (recurrence n bounded key).symm

end ReducibleFlow.Formal

