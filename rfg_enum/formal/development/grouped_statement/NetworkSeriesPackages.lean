module
public import NetworkSeriesModels
public import NetworkCellPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem generated_reflected_word_bridge (slots : Nat)
    (codes : PermutationOrbit (electionSPFlatPositionAction true slots) → ElectionSPFiniteNetworkState) :
    (networkReflectedWord generatedNetworkAlgebra slots codes).map Subtype.val =
      electionSPReflectedOwnerReturnCodeWord slots codes := by
  classical
  unfold networkReflectedWord electionSPReflectedOwnerReturnCodeWord electionSPReflectedOwnerReturnCodeAt
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro slot _
  split_ifs <;> first | contradiction | rfl

theorem generated_reflected_gate (slots : Nat)
    (codes : PermutationOrbit (electionSPFlatPositionAction true slots) → ElectionSPFiniteNetworkState)
    (target : ElectionSPFiniteNetworkState) :
    networkSeriesWord generatedNetworkAlgebra (networkReflectedWord generatedNetworkAlgebra slots codes) = some target ↔
      electionSPNativeSeriesWord (electionSPReflectedOwnerReturnCodeWord slots codes) = some target.val := by
  have bridge := generated_series_word_bridge (networkReflectedWord generatedNetworkAlgebra slots codes)
  rw [generated_reflected_word_bridge] at bridge
  have map_eq (value : Option ElectionSPFiniteNetworkState) :
      value = some target ↔ Option.map Subtype.val value = some target.val := by
    cases value with
    | none => simp
    | some state =>
      simp only [Option.map_some, Option.some.injEq]
      exact Subtype.ext_iff
  exact (map_eq _).trans (Iff.of_eq (congrArg (fun value => value = some target.val) bridge))

theorem generated_ordinary_coefficient_bridge (gamma : ElectionSPNumericGammaGetter)
    (profile : NumericCycleProfile) (joints : Nat) (target : ElectionSPFiniteNetworkState) :
    networkOrdinaryCoefficient generatedNetworkAlgebra gamma profile joints target =
      electionSPNumericOrdinaryHistogramCoefficient gamma profile joints target.val := by
  classical
  unfold networkOrdinaryCoefficient electionSPNumericOrdinaryHistogramCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro matrix _
  apply congrArg (fun count => electionSPOrdinaryOwnerHistogramMultinomial
    (electionSPNumericJointPopulationListing profile joints) (electionSPNumericJointPermutation profile joints)
    (electionSPNumericSelectedJoints profile joints) matrix * count)
  split
  · exact generated_series_coefficient_bridge gamma _ target
  · rfl

theorem generated_reflected_coefficient_bridge (gamma : ElectionSPNumericGammaGetter)
    (profile : NumericCycleProfile) (slots : Nat) (target : ElectionSPFiniteNetworkState) :
    networkReflectedCoefficient generatedNetworkAlgebra gamma profile slots target =
      electionSPNumericReflectedHistogramCoefficient gamma profile slots target.val := by
  letI : Finite ElectionSPFiniteNetworkState := network_state_finite generatedNetworkAlgebra
  letI := network_reflection_finite slots
  unfold networkReflectedCoefficient electionSPNumericReflectedHistogramCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro matrix _
  apply congrArg (fun count => electionSPReflectedHistogramMultinomialPhaseFactor
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) slots matrix * count)
  have moved := population_subtype_sum_iff
    (fun codes : PermutationOrbit (electionSPFlatPositionAction true slots) → ElectionSPFiniteNetworkState =>
      networkSeriesWord generatedNetworkAlgebra (networkReflectedWord generatedNetworkAlgebra slots codes) = some target)
    (fun codes => electionSPNativeSeriesWord (electionSPReflectedOwnerReturnCodeWord slots codes) = some target.val)
    (fun codes => generated_reflected_gate slots codes target)
    (fun codes => populationProduct (fun orbit => gamma
      (electionSPReflectedHistogramColumnProfile (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile) slots matrix orbit)
      (electionSPReflectedOwnerOrbitReturnExchange slots orbit) (codes orbit)))
  refine moved.trans ?_
  rw [listing_sum (electionSPReflectedOwnerReturnNativeCodesListing slots target.val)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  exact listing_product (permutationOrbitListing (finListing slots) (electionSPFlatPositionAction true slots)) _

theorem generated_series_operator_bridge (gamma : ElectionSPNumericGammaGetter)
    (profile : NumericCycleProfile) (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    networkSeriesOperator generatedNetworkAlgebra gamma profile exchange target =
      electionSPNumericSeriesOperator gamma profile exchange target.val := by
  cases exchange <;> unfold networkSeriesOperator electionSPNumericSeriesOperator
  · simp only [Bool.false_eq_true, ite_false]
    apply congrArg List.sum
    apply List.map_congr_left
    intro order _
    exact congrArg (fun count => electionSPFallingPhysicalChoices
      (permutationFixedPointListing (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile)).elements.length order.val.val * count)
      (generated_ordinary_coefficient_bridge gamma _ _ target)
  · simp only [ite_true]
    apply congrArg List.sum
    apply List.map_congr_left
    intro order _
    exact congrArg (fun count =>
      (2^(order.val.val/2) * electionSPFallingPhysicalChoices
        (PermutationOrbitInventory (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) 2)
        (order.val.val/2) * (if order.val.val%2=1 then
          (permutationFixedPointListing (numericCycleProfileVertexListing profile)
            (numericCycleProfilePermutation profile)).elements.length else 1)) * count)
      (generated_reflected_coefficient_bridge gamma _ _ target)

theorem generated_guarded_series_bridge (profile : NumericCycleProfile)
    (gamma : ElectionSPStrictGammaLookup (numericCycleProfileWeight profile))
    (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    networkGuardedSeries generatedNetworkAlgebra profile gamma exchange target =
      electionSPNumericGuardedSeriesOperator profile gamma exchange target.val := by
  unfold networkGuardedSeries electionSPNumericGuardedSeriesOperator
  exact (generated_series_operator_bridge _ profile exchange target).trans
    (election_sp_strict_S_ENTIRE_BOTH_pole_zero_short_circuit_operator _ profile exchange target.val).symm

#print axioms generated_guarded_series_bridge
end ReducibleFlow.Statement
