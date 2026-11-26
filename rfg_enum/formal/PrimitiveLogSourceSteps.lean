module
public import RawStrongProfileConvolution
public import GgfSourceDictionary
public import WeightedIntegerPiSums

@[expose] public section

/-! The literal _prim_log dictionary row: copy inp[n], i=1..n-1,
earlier res[j] before inp[i], and negative additive full-key writes. -/
namespace ReducibleFlow.Formal

def primitiveLogSourceEntry (n i : Nat) (previous input : List Nat × Int) : List Nat × Int :=
  (sortedMassList (input.fst ++ previous.fst), -(previous.snd * (Binomial (n - 1) i : Int) * input.snd))

def primitiveLogSourceSteps (input previous : List GgfWordTable) (n : Nat) : GgfWordTable :=
  (List.finRange (n - 1)).flatMap (fun index =>
    let i := index.val + 1
    (previous.getD (n - i) []).flatMap (fun old =>
      (input.getD i []).map (primitiveLogSourceEntry n i old)))

def primitiveLogSourceLevel (input previous : List GgfWordTable) (n : Nat) : GgfWordTable :=
  ggfDictionaryAccumulate (primitiveLogSourceSteps input previous n) (input.getD n [])

def primitiveLogSourceCoefficient (input previous : List GgfWordTable) (n : Nat) (key : List Nat) : Int :=
  weightedTableLookup (input.getD n []) key -
    IntPrefixSum (n - 1) (fun index =>
      ((previous.getD (n - (index + 1)) []).map (fun old =>
        ((input.getD (index + 1) []).map (fun added =>
          if sortedMassList (added.fst ++ old.fst) = key then
            old.snd * (Binomial (n - 1) (index + 1) : Int) * added.snd else 0)).sum)).sum)

theorem primitive_log_source_step_complete_weight (input previous : List GgfWordTable) (n : Nat) (key : List Nat) :
    weightedTableLookup (primitiveLogSourceSteps input previous n) key =
      -IntPrefixSum (n - 1) (fun index =>
        ((previous.getD (n - (index + 1)) []).map (fun old =>
          ((input.getD (index + 1) []).map (fun added =>
            if sortedMassList (added.fst ++ old.fst) = key then
              old.snd * (Binomial (n - 1) (index + 1) : Int) * added.snd else 0)).sum)).sum) := by
  unfold weightedTableLookup weightedTableObservation primitiveLogSourceSteps IntPrefixSum
  rw [flat_map_weight_sum_integer, ← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  rw [flat_map_weight_sum_integer, ← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro old _
  rw [List.map_map, ← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro added _
  by_cases hit : sortedMassList (added.fst ++ old.fst) = key
  · simp only [Function.comp_def, primitiveLogSourceEntry, hit, ite_eq_left, Int.mul_one]
  · simp only [Function.comp_def, primitiveLogSourceEntry, hit, ite_false, Int.mul_zero, Int.neg_zero]

theorem primitive_log_source_level_unique (input previous : List GgfWordTable) (n : Nat)
    (unique : ((input.getD n []).map Prod.fst).Nodup) :
    ((primitiveLogSourceLevel input previous n).map Prod.fst).Nodup :=
  ggf_dictionary_accumulate_unique _ _ unique

theorem primitive_log_source_level_complete_lookup (input previous : List GgfWordTable) (n : Nat) (key : List Nat)
    (unique : ((input.getD n []).map Prod.fst).Nodup) :
    ggfDictionaryLookup (primitiveLogSourceLevel input previous n) key =
      primitiveLogSourceCoefficient input previous n key := by
  rw [ggf_dictionary_lookup_model _ key (primitive_log_source_level_unique input previous n unique)]
  change weightedTableLookup (ggfDictionaryAccumulate (primitiveLogSourceSteps input previous n) (input.getD n [])) key = _
  have observation := ggf_dictionary_accumulate_observation (primitiveLogSourceSteps input previous n)
    (input.getD n []) (fun word => if word = key then 1 else 0)
  change weightedTableLookup (ggfDictionaryAccumulate (primitiveLogSourceSteps input previous n) (input.getD n [])) key =
    weightedTableLookup (input.getD n []) key + weightedTableLookup (primitiveLogSourceSteps input previous n) key at observation
  rw [observation, primitive_log_source_step_complete_weight]
  rfl

theorem primitive_log_source_reads_positive_earlier (n : Nat) (index : Fin (n - 1)) :
    0 < index.val + 1 ∧ index.val + 1 < n ∧ 0 < n - (index.val + 1) ∧ n - (index.val + 1) < n := by
  have bound := index.isLt
  omega

theorem primitive_log_source_level_earlier_dependencies (input first second : List GgfWordTable) (n : Nat)
    (earlier : ∀ j, 0 < j → j < n → first.getD j [] = second.getD j []) :
    primitiveLogSourceLevel input first n = primitiveLogSourceLevel input second n := by
  unfold primitiveLogSourceLevel
  apply congrArg (fun steps => ggfDictionaryAccumulate steps (input.getD n []))
  unfold primitiveLogSourceSteps
  apply congrArg (List.flatMap · (List.finRange (n - 1)))
  funext index
  dsimp only
  rw [earlier _ (primitive_log_source_reads_positive_earlier n index).2.2.1
    (primitive_log_source_reads_positive_earlier n index).2.2.2]

theorem primitive_log_source_singleton_row (input previous : List GgfWordTable) :
    primitiveLogSourceLevel input previous 1 = input.getD 1 [] := rfl

end ReducibleFlow.Formal

