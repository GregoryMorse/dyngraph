module
public import NetworkIncidenceSupport

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators

theorem population_sum_fintype {A : Type} [Finite A] [Fintype A] (weight : A → Nat) :
    populationSum weight = ∑ a, weight a := by
  unfold populationSum
  have same : Fintype.ofFinite A = (inferInstance : Fintype A) := Subsingleton.elim _ _
  rw [same]

theorem population_sum_restrict {A : Type} [Finite A] (keep : A → Prop) (weight : A → Nat)
    (zero : ∀ a, ¬keep a → weight a = 0) :
    populationSum (fun a : {a : A // keep a} => weight a.val) = populationSum weight := by
  classical
  letI := Fintype.ofFinite A
  rw [population_sum_fintype, population_sum_fintype]
  have absent : (∑ a : {a : A // ¬keep a}, weight a.val) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact zero a.val a.property
  have split := Fintype.sum_subtype_add_sum_subtype keep weight
  rw [absent, Nat.add_zero] at split
  exact split

/-- A reachable pair passing the final gate is precisely a raw accepted
pair with both states reachable. No acceptance condition is added to a child. -/
def networkAcceptedPairEquiv :
    {pair : ElectionSPFiniteNetworkState × ElectionSPFiniteNetworkState //
      generatedNetworkAlgebra.accept (generatedNetworkAlgebra.parallel pair.1 pair.2) = true} ≃
    {pair : ElectionRMTClosingNativeAcceptedPair //
      ElectionSPGeneratedState pair.val.1 ∧ ElectionSPGeneratedState pair.val.2} where
  toFun pair := ⟨⟨(pair.val.1.val, pair.val.2.val), pair.property⟩, pair.val.1.property, pair.val.2.property⟩
  invFun pair := ⟨(⟨pair.val.val.1, pair.property.1⟩, ⟨pair.val.val.2, pair.property.2⟩), pair.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem network_incidence_pair_native (selected remainder : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) :
    networkIncidencePair generatedNetworkAlgebra selected remainder exchange degree =
      electionRMTNativePairProfileWeight selected remainder exchange degree := by
  classical
  letI := network_state_finite generatedNetworkAlgebra
  letI : Fintype ElectionSPFiniteNetworkState := Fintype.ofFinite _
  let raw := electionRMTClosingNativeAcceptedPairListing
  letI : Fintype ElectionRMTClosingNativeAcceptedPair := Fintype.ofList raw.elements raw.complete
  let weight := fun pair : ElectionRMTClosingNativeAcceptedPair =>
    electionRMTOpenDegreeNumericProfileCount selected exchange degree pair.val.1 *
      electionRMTCompleteNumericGammaNativeGetter remainder exchange pair.val.2
  unfold networkIncidencePair electionRMTNativePairProfileWeight
  split
  · have moved : populationSum (fun pair : {pair : ElectionSPFiniteNetworkState × ElectionSPFiniteNetworkState //
          generatedNetworkAlgebra.accept (generatedNetworkAlgebra.parallel pair.1 pair.2) = true} =>
        networkOpenDegree generatedNetworkAlgebra selected exchange degree pair.val.1 *
          networkGammaEvaluator generatedNetworkAlgebra remainder exchange pair.val.2) =
      populationSum (fun pair : {pair : ElectionRMTClosingNativeAcceptedPair //
          ElectionSPGeneratedState pair.val.1 ∧ ElectionSPGeneratedState pair.val.2} => weight pair.val) := by
      rw [population_sum_fintype, population_sum_fintype]
      apply Fintype.sum_equiv networkAcceptedPairEquiv
      intro pair
      rw [network_open_degree_native, network_gamma_evaluator_native]
      change electionRMTOpenDegreeNumericProfileCount selected exchange degree pair.val.1.val *
          electionSPNumericGammaEvaluator remainder exchange pair.val.2 =
        electionRMTOpenDegreeNumericProfileCount selected exchange degree pair.val.1.val *
          electionRMTCompleteNumericGammaNativeGetter remainder exchange pair.val.2.val
      rw [electionRMTCompleteNumericGammaNativeGetter, dite_eq_left pair.val.2.property]
    refine moved.trans ?_
    have restricted := population_sum_restrict
      (fun pair : ElectionRMTClosingNativeAcceptedPair =>
        ElectionSPGeneratedState pair.val.1 ∧ ElectionSPGeneratedState pair.val.2) weight (by
        intro pair outside
        by_cases first : ElectionSPGeneratedState pair.val.1
        · have second : ¬ElectionSPGeneratedState pair.val.2 := fun present => outside ⟨first, present⟩
          dsimp only [weight]
          rw [electionRMTCompleteNumericGammaNativeGetter, dite_eq_right second, Nat.mul_zero]
        · dsimp only [weight]
          rw [network_raw_open_zero selected exchange degree pair.val.1 first, Nat.zero_mul])
    exact restricted.trans (listing_sum raw weight)
  · rfl

theorem network_incidence_convolution_native (profile : NumericCycleProfile) (exchange : Bool) (degree : Nat) :
    networkIncidenceConvolution generatedNetworkAlgebra profile exchange degree =
      electionRMTNativeCycleProfileConvolutionCount profile exchange degree := by
  unfold networkIncidenceConvolution electionRMTNativeCycleProfileConvolutionCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [network_incidence_pair_native]

theorem network_incidence_degree_native (profile : NumericCycleProfile) (degree : Nat) :
    networkIncidenceDegree generatedNetworkAlgebra profile degree =
      electionRMTGlobalRMExplicitPoleCycleProfileCount profile degree := by
  unfold networkIncidenceDegree electionRMTGlobalRMExplicitPoleCycleProfileCount
  rw [network_incidence_convolution_native, network_incidence_convolution_native]

theorem network_incidence_count_native (profile : NumericCycleProfile) :
    networkIncidenceCount generatedNetworkAlgebra profile = electionRMTNumericGlobalOriginalRMCount profile := by
  unfold networkIncidenceCount
  rw [listing_sum (finListing (numericCycleProfileWeight profile+1))]
  unfold electionRMTNumericGlobalOriginalRMCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro degree _
  exact network_incidence_degree_native profile degree.val

#print axioms network_incidence_count_native
end ReducibleFlow.Statement
