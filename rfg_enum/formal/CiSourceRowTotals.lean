module
public import EndpointSignedCorrection
public import PrimitiveLogSourceSteps

@[expose] public section

/-! ACTUAL whole dictionary row totals of CI multiplication and primitive
logarithm. All entries/zero cells/full stored rows contribute exactly once. -/
namespace ReducibleFlow.Formal

def ciSourceRowTotal (table : GgfWordTable) : Int := (table.map Prod.snd).sum

theorem ci_source_row_total_observation (table : GgfWordTable) :
    weightedTableObservation table (fun _ => 1) = ciSourceRowTotal table := by
  unfold weightedTableObservation ciSourceRowTotal
  simp only [Int.mul_one]

theorem ci_source_accumulate_whole_row_total (steps dictionary : GgfWordTable) :
    ciSourceRowTotal (ggfDictionaryAccumulate steps dictionary) = ciSourceRowTotal dictionary + ciSourceRowTotal steps := by
  rw [← ci_source_row_total_observation, ggf_dictionary_accumulate_observation,
    ci_source_row_total_observation, ci_source_row_total_observation]

def ciSourceRowConvolution (left right : List GgfWordTable) (n : Nat) : Int :=
  IntPrefixSum (n + 1) (fun i => ciSourceRowTotal (right.getD (n - i) []) * (Binomial n i : Int) * ciSourceRowTotal (left.getD i []))

theorem ci_source_multiply_entire_row_total (left right : List GgfWordTable) (n : Nat) :
    ciSourceRowTotal (ciSourceMultiplyLevel left right n) = ciSourceRowConvolution left right n := by
  unfold ciSourceMultiplyLevel
  rw [ci_source_accumulate_whole_row_total]
  change 0 + _ = _
  rw [Int.zero_add]
  unfold ciSourceRowTotal ciSourceMultiplySteps ciSourceRowConvolution IntPrefixSum
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [flat_map_weight_sum_integer]
  simp only [List.map_map, Function.comp_def, ciSourceProductEntry]
  change ((right.getD (n - i.val) []).map (fun rightEntry =>
    ((left.getD i.val []).map (fun leftEntry => rightEntry.snd * (Binomial n i.val : Int) * leftEntry.snd)).sum)).sum =
      ((right.getD (n - i.val) []).map Prod.snd).sum * (Binomial n i.val : Int) * ((left.getD i.val []).map Prod.snd).sum
  have rows : ∀ rightEntry : List Nat × Int,
      ((left.getD i.val []).map (fun leftEntry => rightEntry.snd * (Binomial n i.val : Int) * leftEntry.snd)).sum =
        rightEntry.snd * (Binomial n i.val : Int) * ((left.getD i.val []).map Prod.snd).sum :=
    fun _ => sum_map_mul_left_integer _ _ _
  refine (congrArg List.sum (List.map_congr_left (fun rightEntry _ => rows rightEntry))).trans ?_
  rw [sum_map_mul_right_integer, sum_map_mul_right_integer]

theorem ci_source_multiply_native_whole_row_total (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) :
    ciSourceRowTotal ((ciSourceMultiply left right).getD n []) = ciSourceRowConvolution left right n := by
  rw [ci_source_multiply_level_getter left right n bounded]
  exact ci_source_multiply_entire_row_total left right n

def primitiveLogSourceRowCoefficient (input previous : List GgfWordTable) (n : Nat) : Int :=
  ciSourceRowTotal (input.getD n []) - IntPrefixSum (n - 1) (fun index =>
    ciSourceRowTotal (previous.getD (n - (index + 1)) []) * (Binomial (n - 1) (index + 1) : Int) *
      ciSourceRowTotal (input.getD (index + 1) []))

theorem primitive_log_source_entire_row_total (input previous : List GgfWordTable) (n : Nat) :
    ciSourceRowTotal (primitiveLogSourceLevel input previous n) = primitiveLogSourceRowCoefficient input previous n := by
  unfold primitiveLogSourceLevel
  rw [ci_source_accumulate_whole_row_total]
  unfold primitiveLogSourceRowCoefficient
  have steps : ciSourceRowTotal (primitiveLogSourceSteps input previous n) =
      -IntPrefixSum (n - 1) (fun index =>
        ciSourceRowTotal (previous.getD (n - (index + 1)) []) * (Binomial (n - 1) (index + 1) : Int) *
          ciSourceRowTotal (input.getD (index + 1) [])) := by
    unfold ciSourceRowTotal primitiveLogSourceSteps IntPrefixSum
    rw [flat_map_weight_sum_integer, ← sum_map_neg_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro index _
    rw [flat_map_weight_sum_integer]
    simp only [List.map_map, Function.comp_def, primitiveLogSourceEntry]
    change ((previous.getD (n - (index.val + 1)) []).map (fun old =>
      ((input.getD (index.val + 1) []).map (fun added => -(old.snd * (Binomial (n - 1) (index.val + 1) : Int) * added.snd))).sum)).sum =
      -(((previous.getD (n - (index.val + 1)) []).map Prod.snd).sum * (Binomial (n - 1) (index.val + 1) : Int) *
        ((input.getD (index.val + 1) []).map Prod.snd).sum)
    have rows : ∀ old : List Nat × Int,
        ((input.getD (index.val + 1) []).map (fun added => -(old.snd * (Binomial (n - 1) (index.val + 1) : Int) * added.snd))).sum =
        -(old.snd * (Binomial (n - 1) (index.val + 1) : Int) * ((input.getD (index.val + 1) []).map Prod.snd).sum) := by
      intro old
      rw [sum_map_neg_integer, sum_map_mul_left_integer]
    refine (congrArg List.sum (List.map_congr_left (fun old _ => rows old))).trans ?_
    rw [sum_map_neg_integer, sum_map_mul_right_integer, sum_map_mul_right_integer]
  rw [steps]
  exact Int.sub_eq_add_neg.symm

end ReducibleFlow.Formal

