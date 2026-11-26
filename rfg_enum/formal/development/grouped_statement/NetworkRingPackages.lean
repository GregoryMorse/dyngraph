module
public import NetworkRingModels
public import NetworkRecursionPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem network_slot_parity_native {I : Type} (slots : LabelIso I I)
    (exchange : I → Bool) (power : Nat) (slot : I) :
    networkSlotParity slots exchange power slot = electionRMTGammaPowerPoleParity slots exchange power slot := by
  induction power with
  | zero => rfl
  | succ power ih => exact congrArg (fun value => Bool.xor value (exchange ((slots.power power).forward slot))) ih

theorem network_returned_expansion_native {I : Type} (indices : FiniteListing I)
    (slots : LabelIso I I) (exchange : I → Bool)
    (codes : PermutationOrbit slots → ElectionSPFiniteNetworkState) :
    networkReturnedExpansion generatedNetworkAlgebra indices slots exchange codes =
      electionRMTGammaReturnedNativeExpansion indices slots exchange codes := by
  funext slot
  unfold networkReturnedExpansion electionRMTGammaReturnedNativeExpansion
  dsimp only
  rw [network_slot_parity_native]
  rfl

theorem network_closed_word_native {n : Nat} (codes : Fin (n+2) → ElectionSPFiniteNetworkState) :
    (networkClosedWord generatedNetworkAlgebra codes).map Subtype.val =
      electionRMTCompleteWordGammaNativeWordResult codes := by
  let word := (List.finRange (n+1)).map
    (fun slot => codes ⟨slot.val+1, by have bound := slot.isLt; omega⟩)
  have native := generated_series_word_bridge word
  unfold networkClosedWord electionRMTCompleteWordGammaNativeWordResult
  simp only [word, List.map_map, Function.comp_def] at native
  rw [←native]
  cases networkSeriesWord generatedNetworkAlgebra word <;> rfl

theorem network_closed_gate_native {n : Nat} (codes : Fin (n+2) → ElectionSPFiniteNetworkState) :
    NetworkClosedAccepted generatedNetworkAlgebra codes ↔ ElectionRMTCompleteWordGammaNativeAccepted codes := by
  have native := network_closed_word_native codes
  unfold NetworkClosedAccepted ElectionRMTCompleteWordGammaNativeAccepted
  rw [←native]
  cases output : networkClosedWord generatedNetworkAlgebra codes with
  | none => simp
  | some state => simp

theorem network_ring_matrix_native {U : Type} (vertices : FiniteListing U)
    (source : LabelIso U U) (n : Nat) (phase : Fin (n+2) × Bool)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source
      (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
        (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    networkRingMatrixWeight generatedNetworkAlgebra electionSPNumericGammaEvaluator vertices source n phase matrix =
      electionRMTFiniteHistogramGammaNativeWeight vertices source n phase matrix := by
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  letI := network_state_finite generatedNetworkAlgebra
  letI := network_orbits_finite (finListing (n+2)) slots
  unfold networkRingMatrixWeight
  have moved := population_subtype_sum_iff
    (fun codes : PermutationOrbit slots → ElectionSPFiniteNetworkState =>
      NetworkClosedAccepted generatedNetworkAlgebra (networkReturnedExpansion generatedNetworkAlgebra
        (finListing (n+2)) slots (electionRMTFiniteOwnerPoleMode n phase) codes))
    (ElectionRMTFiniteReturnedNativeAccepted n phase)
    (fun codes => by rw [network_returned_expansion_native]; exact network_closed_gate_native _)
    (fun codes => populationProduct (fun orbit => electionSPNumericGammaEvaluator
      (electionRMTFiniteOwnerHistogramColumnProfile vertices source n phase matrix orbit)
      (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (finListing (n+2)) slots orbit)) (codes orbit)))
  refine moved.trans ?_
  rw [listing_sum (electionRMTFiniteReturnedNativeListing n phase)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  exact listing_product (permutationOrbitListing (finListing (n+2)) slots) _

theorem network_ring_coefficient_native (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2) × Bool) :
    networkRingCoefficient generatedNetworkAlgebra electionSPNumericGammaEvaluator profile n phase =
      electionRMTNumericHistogramGammaOperator profile n phase := by
  unfold networkRingCoefficient electionRMTNumericHistogramGammaOperator electionRMTFiniteHistogramGammaOperator
  apply congrArg List.sum
  apply List.map_congr_left
  intro matrix _
  rw [network_ring_matrix_native]

theorem network_ring_numerator_native (profile : NumericCycleProfile) (n : Nat) :
    networkRingNumerator generatedNetworkAlgebra profile n = electionRMTNumericRPhaseNumerator profile n := by
  unfold networkRingNumerator
  rw [listing_sum (productListing (finListing (n+2)) boolListing)]
  unfold electionRMTNumericRPhaseNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro phase _
  rw [network_gamma_table_native, network_ring_coefficient_native]

theorem network_ring_degree_native (profile : NumericCycleProfile) (degree : Nat) :
    networkRingDegree generatedNetworkAlgebra profile degree = electionRMTNumericOriginalRCount profile degree := by
  unfold networkRingDegree electionRMTNumericOriginalRCount
  rw [network_ring_numerator_native]

theorem network_ring_count_native (profile : NumericCycleProfile) :
    networkRingCount generatedNetworkAlgebra profile = electionRMTNumericGlobalOriginalRCount profile := by
  unfold networkRingCount
  rw [listing_sum (finListing (numericCycleProfileWeight profile+1))]
  unfold electionRMTNumericGlobalOriginalRCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro degree _
  exact network_ring_degree_native profile degree.val

/-- The new finite-algebra R program counts the complete original physical
R stock, for every carrier and permutation, with the exact old graph domain. -/
theorem network_ring_count_physical {V : Type} (vertices : FiniteListing V) (action : LabelIso V V) :
    networkRingCount generatedNetworkAlgebra (actualPermutationNumericProfile vertices action) =
      finiteCardinality ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices action⟩ :=
  (network_ring_count_native _).trans
    (election_rmt_original_R_ENTIRE_original_GLOBAL_GRAPH_R_count_IS_explicit_numeric_R_evaluator vertices action).symm

#print axioms network_ring_count_physical
end ReducibleFlow.Statement
