module
public import UnpointedFunctionalBridges

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem c_unpointed_converges (bound : Nat) : cUnpointedRoot bound = cArticulation bound := by
  rw [cUnpointedRoot, c_unpointed_root_iteration_bridge, c_articulation_bridge]
  funext observe
  exact election_vall_full_state_ENTIRE_actual_uncompressed_N_PLUS_ONE_ITERATIONS_produce_ALL_original_C_BULLET_coefficients
    bound observe

theorem c_unpointed_coefficient (bound : Nat) (profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) (within : numericCycleProfileWeight profile ≤ bound) :
    cUnpointedCoefficient bound profile =
      mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile) := by
  rw [cUnpointedCoefficient, c_unpointed_index_bridge, c_unpointed_fixed_bridge]
  have unique : electionRationalCycleUnique (electionVallFullStateCycleIndexProducer bound) :=
    election_rational_cycle_ENTIRE_add_unique bound _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique]
  exact election_vall_full_state_ENTIRE_constructed_CYCLE_INDEX_producer_get_COUNTS_ALL_original_PHYSICAL_graphs
    bound profile positive within

theorem c_unpointed_specialization (bound : Nat) :
    cDerangementIndex bound = cKillFirst (cUnpointedIndex bound) := by
  rw [c_derangement_bridge, c_unpointed_index_bridge, c_kill_first_bridge]
  funext observe
  exact election_derangement_full_ENTIRE_one_PASS_B_ZERO_X_TWO_EQUALS_original_constructed_CYCLE_INDEX_at_pONE_ZERO
    bound observe

theorem c_derangement_coefficient (bound : Nat) (profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) (within : numericCycleProfileWeight profile ≤ bound)
    (absent : profile.multiplicity 1 = 0) :
    cDerangementIndex bound (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0) =
      mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile) := by
  rw [c_derangement_bridge, c_unpointed_fixed_bridge]
  have unique : electionRationalCycleUnique (electionRMTNativeDerangementIndex bound) :=
    election_rational_cycle_ENTIRE_compose_unique bound _ _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique]
  exact election_derangement_full_ENTIRE_one_PASS_ALL_original_profiles_FULL_centralizer_at_EVERY_containing_order
    bound profile positive within absent

theorem unpointed_functional_package : UnpointedFunctionalSpecification := by
  refine ⟨c_unpointed_converges, c_unpointed_coefficient, ?_,
    c_unpointed_specialization, c_derangement_coefficient⟩
  intro first last profile positive left right
  rw [c_unpointed_coefficient first profile positive left, c_unpointed_coefficient last profile positive right]

#print axioms unpointed_functional_package
end ReducibleFlow.Statement
