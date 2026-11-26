module
public import UnpointedFunctionalModels
public import RMTPartitionPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem c_rmt_block_bridge (bound : Nat) : cRMTBlock bound =
    electionRationalCycleObservation (electionRMTNativeBlockIndexProducer bound) :=
  c_partition_rmt_block_bridge bound

theorem c_point_bridge (bound : Nat) (table : ElectionRationalCycleTable) :
    cPoint bound (electionRationalCycleObservation table) =
      electionRationalCycleObservation (electionRMTRingFixedPrivateHoleSource bound table) := by
  funext observe
  exact (election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation
    bound table observe).symm

theorem c_block_body_bridge (pointed : Bool) (bound : Nat) :
    cBlockBody pointed bound = electionRationalCycleObservation (electionVallFullStateBlockBodySource pointed bound) := by
  cases pointed with
  | false => exact c_rmt_block_bridge bound
  | true =>
    change cPoint bound (cRMTBlock (bound+1)) = _
    rw [c_rmt_block_bridge, c_point_bridge]
    rfl

theorem c_unpointed_root_step_bridge (bound : Nat) (rooted : ElectionRationalCycleTable) :
    cUnpointedRootStep bound (electionRationalCycleObservation rooted) =
      electionRationalCycleObservation (electionVallFullStateRootedStep bound rooted) := by
  simp only [cUnpointedRootStep, c_block_body_bridge, c_compose_bridge,
    c_set_bridge, c_x_bridge, c_mul_bridge]
  rfl

theorem c_unpointed_root_iteration_bridge (bound steps : Nat) :
    cIterate (cUnpointedRootStep bound) steps =
      electionRationalCycleObservation (electionVallFullStateRootedIteration bound steps) := by
  induction steps with
  | zero => exact c_zero_bridge
  | succ steps ih => rw [c_iterate_succ, ih, c_unpointed_root_step_bridge]; rfl

theorem c_articulation_bridge (bound : Nat) : cArticulation bound =
    electionRationalCycleObservation (electionBlockTreeActualRootedArticulationSource bound) := by
  have rooted : (cOperands (bound-1)).rooted =
      electionRationalCycleObservation (electionRationalCycleAllValidRootedResult (bound-1)) := by
    rw [c_operands_bridge]
    rfl
  rw [cArticulation, rooted, c_x_bridge, c_mul_bridge]
  rfl

theorem c_unpointed_index_bridge (bound : Nat) : cUnpointedIndex bound =
    electionRationalCycleObservation (electionVallFullStateCycleIndexProducer bound) := by
  unfold cUnpointedIndex cUnpointedRoot
  rw [c_unpointed_root_iteration_bridge]
  simp only [c_block_body_bridge, c_compose_bridge, c_mul_bridge, c_scale_bridge, c_add_triple]
  rfl

theorem c_kill_first_bridge (table : ElectionRationalCycleTable) :
    cKillFirst (electionRationalCycleObservation table) =
      electionRationalCycleObservation (electionRMTLiteralFirstInputZero table) := by
  funext observe
  exact (election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation table observe).symm

theorem c_derangement_bridge (bound : Nat) : cDerangementIndex bound =
    electionRationalCycleObservation (electionRMTNativeDerangementIndex bound) := by
  rw [cDerangementIndex, c_rmt_block_bridge, c_kill_first_bridge,
    c_articulation_bridge, c_compose_bridge]
  rfl

theorem c_unpointed_fixed_bridge (profile : NumericCycleProfile) :
    cUnpointedFixed profile = electionNumericAllValidStrongCount profile := by
  unfold cUnpointedFixed electionNumericAllValidStrongCount actualAllValidStrongFixedNumber
  exact (native_card_eq_nat_card _).symm

end ReducibleFlow.Statement
