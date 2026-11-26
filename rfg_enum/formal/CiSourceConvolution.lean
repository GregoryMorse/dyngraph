module
public import GgfCycleProfileColumns
public import GgfSourceDictionary
public import WeightedIntegerPiSums
public import GgfProfileConvolutionExports
public import FiniteWeightedObservationExt

@[expose] public section

/-! Actual _mul_ci iteration: every split, rhs row and lhs row,
additive writes to sorted(pi+pj), retaining every zero. Full signed
coefficient, dictionary uniqueness, min-length and native selectors. -/
namespace ReducibleFlow.Formal

def ciSourceProductEntry (n i : Nat) (right left : List Nat × Int) : List Nat × Int :=
  (sortedMassList (left.fst ++ right.fst), right.snd * (Binomial n i : Int) * left.snd)

def ciSourceMultiplySteps (left right : List GgfWordTable) (n : Nat) : GgfWordTable :=
  (List.finRange (n + 1)).flatMap (fun i =>
    (right.getD (n - i.val) []).flatMap (fun rightEntry =>
      (left.getD i.val []).map (ciSourceProductEntry n i.val rightEntry)))

def ciSourceMultiplyLevel (left right : List GgfWordTable) (n : Nat) : GgfWordTable :=
  ggfDictionaryAccumulate (ciSourceMultiplySteps left right n) []

def ciSignedConvolution (left right : List GgfWordTable) (n : Nat) (key : List Nat) : Int :=
  IntPrefixSum (n + 1) (fun i =>
    ((right.getD (n - i) []).map (fun rightEntry =>
      ((left.getD i []).map (fun leftEntry =>
        if sortedMassList (leftEntry.fst ++ rightEntry.fst) = key then
          rightEntry.snd * (Binomial n i : Int) * leftEntry.snd
        else 0)).sum)).sum)

theorem ci_source_multiply_complete_coefficient (left right : List GgfWordTable) (n : Nat) (key : List Nat) :
    ggfDictionaryLookup (ciSourceMultiplyLevel left right n) key = ciSignedConvolution left right n key := by
  rw [ciSourceMultiplyLevel, ggf_dictionary_complete_lookup]
  unfold weightedTableLookup weightedTableObservation ciSourceMultiplySteps ciSignedConvolution IntPrefixSum
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightEntry _
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftEntry _
  by_cases same : sortedMassList (leftEntry.fst ++ rightEntry.fst) = key
  · simp only [Function.comp_def, ciSourceProductEntry, same, ite_eq_left, Int.mul_one]
  · simp only [Function.comp_def, ciSourceProductEntry, same, ite_false, Int.mul_zero]

theorem ci_source_multiply_level_unique (left right : List GgfWordTable) (n : Nat) :
    ((ciSourceMultiplyLevel left right n).map Prod.fst).Nodup :=
  ggf_dictionary_accumulate_unique _ [] List.nodup_nil

def ciSourceMultiply (left right : List GgfWordTable) : List GgfWordTable :=
  List.ofFn (fun n : Fin (min left.length right.length) => ciSourceMultiplyLevel left right n.val)

theorem ci_source_multiply_length (left right : List GgfWordTable) :
    (ciSourceMultiply left right).length = min left.length right.length := List.length_ofFn

theorem ci_source_multiply_level_getter (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) :
    (ciSourceMultiply left right).getD n [] = ciSourceMultiplyLevel left right n := by
  rw [← List.getElem_eq_getD (h := by rw [ci_source_multiply_length]; exact bounded)]
  exact List.getElem_ofFn _

theorem ci_source_multiply_native_getter (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) (key : List Nat) :
    ggfDictionaryLookup ((ciSourceMultiply left right).getD n []) key = ciSignedConvolution left right n key := by
  rw [ci_source_multiply_level_getter left right n bounded, ci_source_multiply_complete_coefficient]

theorem ci_source_multiply_output_unique (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) :
    (((ciSourceMultiply left right).getD n []).map Prod.fst).Nodup := by
  rw [ci_source_multiply_level_getter left right n bounded]
  exact ci_source_multiply_level_unique left right n

def ciProfileConvolution (left right : GgfProfileSeries) (n : Nat) (key : List Nat) : Int :=
  IntPrefixSum (n + 1) (fun i =>
    ((oeisArithmeticCyclePartitionListing (n - i)).elements.map (fun rightPartition =>
      ((oeisArithmeticCyclePartitionListing i).elements.map (fun leftPartition =>
        if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile i leftPartition) ++
            unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - i) rightPartition)) = key then
          right (n - i) rightPartition * (Binomial n i : Int) * left i leftPartition else 0)).sum)).sum)

theorem ci_complete_profile_source_export (left right : GgfProfileSeries) (leftBound rightBound n : Nat)
    (bounded : n < min leftBound rightBound) (key : List Nat) :
    ggfDictionaryLookup ((ciSourceMultiply (ggfProfileLevels left leftBound) (ggfProfileLevels right rightBound)).getD n []) key =
      ciProfileConvolution left right n key := by
  rw [ci_source_multiply_native_getter _ _ n (by simpa only [ggf_profile_levels_length] using bounded)]
  unfold ciSignedConvolution ciProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have first : i.val < leftBound := by have h := i.isLt; have bounds := Nat.min_le_left leftBound rightBound; omega
  have last : n - i.val < rightBound := by have bounds := Nat.min_le_right leftBound rightBound; omega
  dsimp only
  rw [ggf_profile_levels_getter left leftBound i.val first,
    ggf_profile_levels_getter right rightBound (n - i.val) last]
  unfold ggfProfileTable
  simp only [List.map_map, Function.comp_def]

def ciSourceConvolutionObserve (left : List GgfWordTable) (n i : Nat) (key word : List Nat) : Int :=
  weightedTableObservation (left.getD i []) (fun added =>
    if sortedMassList (added ++ word) = key then (Binomial n i : Int) else 0)

theorem ci_source_convolution_complete_observation (left right : List GgfWordTable) (n : Nat) (key : List Nat) :
    ciSignedConvolution left right n key =
      IntPrefixSum (n + 1) (fun i => weightedTableObservation (right.getD (n - i) [])
        (ciSourceConvolutionObserve left n i key)) := by
  apply int_prefix_sum_congr
  intro i _
  unfold weightedTableObservation ciSourceConvolutionObserve
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightEntry _
  unfold weightedTableObservation
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftEntry _
  dsimp only
  by_cases same : sortedMassList (leftEntry.fst ++ rightEntry.fst) = key
  · rw [ite_eq_left same, ite_eq_left same]
    simp only [Int.mul_comm, Int.mul_left_comm]
  · rw [ite_eq_right same, ite_eq_right same, Int.mul_zero, Int.mul_zero]

theorem ci_source_convolution_complete_lookup_ext
    (firstLeft secondLeft firstRight secondRight : List GgfWordTable) (n : Nat)
    (leftSame : ∀ row, row ≤ n → ∀ key, weightedTableLookup (firstLeft.getD row []) key =
      weightedTableLookup (secondLeft.getD row []) key)
    (rightSame : ∀ row, row ≤ n → ∀ key, weightedTableLookup (firstRight.getD row []) key =
      weightedTableLookup (secondRight.getD row []) key) (key : List Nat) :
    ciSignedConvolution firstLeft firstRight n key = ciSignedConvolution secondLeft secondRight n key := by
  rw [ci_source_convolution_complete_observation, ci_source_convolution_complete_observation]
  apply int_prefix_sum_congr
  intro i within
  have leftBound : i ≤ n := by omega
  have rightBound : n - i ≤ n := Nat.sub_le _ _
  have first := weighted_table_lookup_observation_ext _ _ (rightSame _ rightBound)
    (ciSourceConvolutionObserve firstLeft n i key)
  refine first.trans ?_
  apply congrArg (weightedTableObservation (secondRight.getD (n - i) []))
  funext word
  exact weighted_table_lookup_observation_ext _ _ (leftSame _ leftBound)
    (fun added => if sortedMassList (added ++ word) = key then (Binomial n i : Int) else 0)

end ReducibleFlow.Formal

