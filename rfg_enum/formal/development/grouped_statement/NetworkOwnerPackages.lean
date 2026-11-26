module
public import NetworkOwnerModels
public import NetworkRingPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The native Gamma evaluator depends on the entire cycle inventory,
not on a chosen bound used to present that inventory. -/
theorem network_native_gamma_inventory (first last : NumericCycleProfile)
    (same : first.multiplicity = last.multiplicity) (exchange : Bool) (state : ElectionSPFiniteNetworkState) :
    electionSPNumericGammaEvaluator first exchange state = electionSPNumericGammaEvaluator last exchange state := by
  have result := election_rmt_native_profile_ENTIRE_complete_Gamma_getter_inventory_invariant
    first last same exchange state.val
  simpa only [electionRMTCompleteNumericGammaNativeGetter, dite_eq_left state.property] using result

theorem network_owner_ring_inventory {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) (phase : Fin (n+2) × Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) :
    (networkOwnerProfile vertices (finListing (n+2)) source
      (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
        (electionRMTPhysicalDihedralPhaseInverse phase).snd) owner orbit).multiplicity =
      (electionRMTFiniteOwnerReturnMatrixProfile vertices source n phase owner orbit).multiplicity := by
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let points := electionSPActualFunctionFiberListing vertices source slots owner (permutationOrbitRepresentative slots orbit)
  have moved := permutation_orbit_inventory_relabel points points (LabelIso.identity _)
    (electionRMTGammaOrbitReturnPrivateLabels (finListing (n+2)) slots
      (ElectionSPActualFunctionFiber source slots owner) (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit)
    (electionSPActualFunctionFiberReturn source slots owner (permutationOrbitRepresentative slots orbit)
      (finiteOrbitPeriod (finListing (n+2)) slots orbit) (finite_orbit_period_exact (finListing (n+2)) slots orbit).2.1)
    (fun point => election_rmt_direct_return_ENTIRE_Gamma_private_return_IS_function_fiber_return source
      (finListing (n+2)) slots owner orbit point)
  exact moved.symm.trans
    (election_rmt_direct_return_ENTIRE_actual_private_inventory_IS_numeric_MATRIX_column vertices source n phase owner orbit)

theorem network_owner_ring_phase (n : Nat) (phase : Fin (n+2) × Bool)
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) :
    networkSlotParity
      (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
        (electionRMTPhysicalDihedralPhaseInverse phase).snd)
      (electionRMTFiniteOwnerPoleMode n phase)
      (finiteOrbitPeriod (finListing (n+2)) _ orbit) (permutationOrbitRepresentative _ orbit) =
      electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (finListing (n+2)) _ orbit) := by
  rw [network_slot_parity_native]
  exact election_rmt_direct_return_ENTIRE_literal_pole_return_IS_phase_period n phase orbit

theorem network_owner_ring_weight_native {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) (phase : Fin (n+2) × Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    networkOwnerWeight generatedNetworkAlgebra electionSPNumericGammaEvaluator vertices (finListing (n+2)) source
      (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
        (electionRMTPhysicalDihedralPhaseInverse phase).snd)
      (electionRMTFiniteOwnerPoleMode n phase) (NetworkClosedAccepted generatedNetworkAlgebra) owner =
      finiteCardinality ⟨electionRMTFiniteOwnerAcceptedGammaListing vertices source n phase owner⟩ := by
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  letI := network_state_finite generatedNetworkAlgebra
  letI := network_orbits_finite (finListing (n+2)) slots
  unfold networkOwnerWeight
  have moved := population_subtype_sum_iff
    (fun codes : PermutationOrbit slots → ElectionSPFiniteNetworkState =>
      NetworkClosedAccepted generatedNetworkAlgebra (networkReturnedExpansion generatedNetworkAlgebra
        (finListing (n+2)) slots (electionRMTFiniteOwnerPoleMode n phase) codes))
    (ElectionRMTFiniteReturnedNativeAccepted n phase)
    (fun codes => by rw [network_returned_expansion_native]; exact network_closed_gate_native _)
    (fun codes => populationProduct (fun orbit => electionSPNumericGammaEvaluator
      (networkOwnerProfile vertices (finListing (n+2)) source slots owner orbit)
      (networkSlotParity slots (electionRMTFiniteOwnerPoleMode n phase)
        (finiteOrbitPeriod (finListing (n+2)) slots orbit) (permutationOrbitRepresentative slots orbit)) (codes orbit)))
  refine moved.trans ?_
  rw [listing_sum (electionRMTFiniteReturnedNativeListing n phase)]
  refine Eq.trans ?_
    (election_rmt_direct_native_ENTIRE_independent_OWNER_count_IS_complete_WORD_MATRIX_Gamma_PRODUCT
      vertices source n phase owner).symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  rw [listing_product (permutationOrbitListing (finListing (n+2)) slots)]
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  rw [network_owner_ring_phase]
  exact network_native_gamma_inventory _ _ (network_owner_ring_inventory vertices source n phase owner orbit) _ _

theorem network_direct_ring_coefficient_native (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2) × Bool) :
    networkDirectRingCoefficient generatedNetworkAlgebra electionSPNumericGammaEvaluator profile n phase =
      electionRMTNumericHistogramGammaOperator profile n phase := by
  unfold networkDirectRingCoefficient networkOwnerSum
  rw [listing_sum (electionRMTAllPhaseEquivariantOwnerListing (numericCycleProfileVertexListing profile)
    (finListing (n+2)) (numericCycleProfilePermutation profile) _)]
  refine Eq.trans ?_
    (election_rmt_guarded_operator_ENTIRE_independent_GRAPH_coefficient_IS_explicit_histogram_Gamma_operator
      (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n phase)
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  exact network_owner_ring_weight_native _ _ n phase owner

theorem network_direct_ring_numerator_bridge (profile : NumericCycleProfile) (n : Nat) :
    networkDirectRingNumerator generatedNetworkAlgebra profile n = networkRingNumerator generatedNetworkAlgebra profile n := by
  unfold networkDirectRingNumerator networkRingNumerator
  apply congrArg populationSum
  funext phase
  rw [network_gamma_table_native, network_direct_ring_coefficient_native, network_ring_coefficient_native]

theorem network_direct_ring_degree_bridge (profile : NumericCycleProfile) (degree : Nat) :
    networkDirectRingDegree generatedNetworkAlgebra profile degree = networkRingDegree generatedNetworkAlgebra profile degree := by
  unfold networkDirectRingDegree networkRingDegree
  rw [network_direct_ring_numerator_bridge]

theorem network_direct_ring_count_bridge (profile : NumericCycleProfile) :
    networkDirectRingCount generatedNetworkAlgebra profile = networkRingCount generatedNetworkAlgebra profile := by
  unfold networkDirectRingCount networkRingCount
  apply congrArg populationSum
  funext degree
  exact network_direct_ring_degree_bridge profile degree.val

#print axioms network_direct_ring_count_bridge
end ReducibleFlow.Statement
