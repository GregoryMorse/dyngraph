module
public import CycleFunctionalSemantics

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem cycle_functional_equations (bound : Nat) :
    CycleFunctionalEquations bound (cOperands bound) := by
  unfold CycleFunctionalEquations
  rw [c_operands_bridge]
  simp only [nativeCOperands, c_one_bridge, c_x_bridge, c_set_bridge, c_mul_bridge,
    c_scale_bridge, c_add_pair, c_add_triple, c_compose_bridge]
  have original := election_original_vall_cycle_index_ENTIRE_simultaneous_EIGHT_original_source_equations_ALL_cutoffs bound
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · funext observe
    exact (original observe).2.2.2.1
  · funext observe
    exact (original observe).2.2.2.2.1
  · funext observe
    exact (original observe).2.2.2.2.2.2.1

theorem c_rooted_population_bridge {V : Type} (vertices : FiniteListing V) (action : LabelIso V V) :
    cRootedPopulation action = electionRootedAllValidFixedNumber vertices action := by
  unfold cRootedPopulation electionRootedAllValidFixedNumber actualAllValidStrongFixedNumber
  exact (native_card_eq_nat_card _).symm

theorem cycle_functional_normalization {V : Type} (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices action = profile.multiplicity)
    (bound : Nat) : cRootedCoefficient bound profile =
      if numericCycleProfileWeight profile ≤ bound
      then mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0 := by
  rw [cRootedCoefficient, c_operands_bridge]
  change electionRationalCycleObservation (electionRationalCycleAllValidRootedResult bound)
    (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0) = _
  have unique : electionRationalCycleUnique (electionRationalCycleAllValidRootedResult bound) :=
    election_rational_cycle_ENTIRE_compose_unique _ _ _
  rw [election_rational_cycle_ENTIRE_observation_actual_get
    (electionRationalCycleAllValidRootedResult bound) unique, c_rooted_population_bridge vertices]
  exact election_original_vall_cycle_index_ENTIRE_normalized_D_ALL_original_physical_rooted_GRAPH_counts
    vertices action profile same bound

theorem cycle_functional_compatible (first last : Nat) (profile : NumericCycleProfile)
    (left : numericCycleProfileWeight profile ≤ first) (right : numericCycleProfileWeight profile ≤ last) :
    cRootedCoefficient first profile = cRootedCoefficient last profile := by
  have leftCount := cycle_functional_normalization (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) profile (numeric_cycle_profile_permutation_inventory profile) first
  have rightCount := cycle_functional_normalization (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) profile (numeric_cycle_profile_permutation_inventory profile) last
  rw [leftCount, rightCount, ite_eq_left left, ite_eq_left right]

theorem cycle_functional_package : CycleFunctionalSpecification :=
  ⟨cycle_functional_equations, fun _ vertices action profile same bound =>
    cycle_functional_normalization vertices action profile same bound, cycle_functional_compatible⟩

#print axioms cycle_functional_package
end ReducibleFlow.Statement
