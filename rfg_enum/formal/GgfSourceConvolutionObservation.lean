module
public import CiSourceConvolution

@[expose] public section

/-! Complete GGF coefficients depend only on all input table getters,
including every signed and unsupported key. The actual cross factor is retained. -/
namespace ReducibleFlow.Formal

def ggfSourceConvolutionObserve (left : List GgfWordTable) (n i : Nat) (key word : List Nat) : Int :=
  weightedTableObservation (left.getD i []) (fun added =>
    if sortedMassList (added ++ word) = key then (Binomial n i : Int) * (2 ^ unrestrictedCycleCross added word : Nat) else 0)

theorem ggf_source_convolution_complete_observation (left right : List GgfWordTable) (n : Nat) (key : List Nat) :
    ggfSignedConvolution left right n key =
      IntPrefixSum (n + 1) (fun i => weightedTableObservation (right.getD (n - i) [])
        (ggfSourceConvolutionObserve left n i key)) := by
  apply int_prefix_sum_congr
  intro i _
  unfold weightedTableObservation ggfSourceConvolutionObserve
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
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · rw [ite_eq_right same, ite_eq_right same, Int.mul_zero, Int.mul_zero]

theorem ggf_source_convolution_complete_lookup_ext
    (firstLeft secondLeft firstRight secondRight : List GgfWordTable) (n : Nat)
    (leftSame : ∀ row, row ≤ n → ∀ key, weightedTableLookup (firstLeft.getD row []) key =
      weightedTableLookup (secondLeft.getD row []) key)
    (rightSame : ∀ row, row ≤ n → ∀ key, weightedTableLookup (firstRight.getD row []) key =
      weightedTableLookup (secondRight.getD row []) key) (key : List Nat) :
    ggfSignedConvolution firstLeft firstRight n key = ggfSignedConvolution secondLeft secondRight n key := by
  rw [ggf_source_convolution_complete_observation, ggf_source_convolution_complete_observation]
  apply int_prefix_sum_congr
  intro i within
  have leftBound : i ≤ n := by omega
  have rightBound : n - i ≤ n := Nat.sub_le _ _
  have first := weighted_table_lookup_observation_ext _ _ (rightSame _ rightBound)
    (ggfSourceConvolutionObserve firstLeft n i key)
  refine first.trans ?_
  apply congrArg (weightedTableObservation (secondRight.getD (n - i) []))
  funext word
  exact weighted_table_lookup_observation_ext _ _ (leftSame _ leftBound)
    (fun added => if sortedMassList (added ++ word) = key then (Binomial n i : Int) * (2 ^ unrestrictedCycleCross added word : Nat) else 0)

end ReducibleFlow.Formal

