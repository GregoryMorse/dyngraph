module
public meta import SpecifiedValueStatementAudit
import all RefereeRootedSolution
set_option maxHeartbeats 2000000
public meta section
open Lean Meta Elab Command

elab "#audit_referee_ports" : command => do
  let roots : Array Name := #[
    ``ReducibleFlow.Statement.rooted_identities,
    ``ReducibleFlow.Statement.rooted_labeled_counts,
    ``ReducibleFlow.Statement.rooted_exit_counts,
    ``ReducibleFlow.Statement.rooted_unlabeled_counts,
    ``ReducibleFlow.Statement.rooted_normal_form]
  let bindings : Array SpecifiedValueBinding := #[
    ⟨``ReducibleFlow.Formal.unitPoolNumericProfile, ``ReducibleFlow.Statement.UnitProfileOutput,
      ``ReducibleFlow.Statement.unit_profile_native, ``ReducibleFlow.Statement.unit_profile_unique⟩,
    ⟨``ReducibleFlow.Formal.numericCycleAnchorSelection, ``ReducibleFlow.Statement.AnchorSelectionOutput,
      ``ReducibleFlow.Statement.anchor_selection_native, ``ReducibleFlow.Statement.anchor_selection_unique⟩,
    ⟨``ReducibleFlow.Formal.numericCycleProfileSum, ``ReducibleFlow.Statement.profile_output_numericCycleProfileSum,
      ``ReducibleFlow.Statement.profile_numericCycleProfileSum_native, ``ReducibleFlow.Statement.profile_numericCycleProfileSum_unique⟩,
    ⟨``ReducibleFlow.Formal.numericCycleSelectedProfile, ``ReducibleFlow.Statement.profile_output_numericCycleSelectedProfile,
      ``ReducibleFlow.Statement.profile_numericCycleSelectedProfile_native, ``ReducibleFlow.Statement.profile_numericCycleSelectedProfile_unique⟩,
    ⟨``ReducibleFlow.Formal.numericCycleRemainderProfile, ``ReducibleFlow.Statement.profile_output_numericCycleRemainderProfile,
      ``ReducibleFlow.Statement.profile_numericCycleRemainderProfile_native, ``ReducibleFlow.Statement.profile_numericCycleRemainderProfile_unique⟩,
    ⟨``ReducibleFlow.Formal.numericCycleProfileRemoveUnit, ``ReducibleFlow.Statement.profile_output_numericCycleProfileRemoveUnit,
      ``ReducibleFlow.Statement.profile_numericCycleProfileRemoveUnit_native, ``ReducibleFlow.Statement.profile_numericCycleProfileRemoveUnit_unique⟩,
    ⟨``ReducibleFlow.Formal.numericCycleProfileQuotient, ``ReducibleFlow.Statement.profile_output_numericCycleProfileQuotient,
      ``ReducibleFlow.Statement.profile_numericCycleProfileQuotient_native, ``ReducibleFlow.Statement.profile_numericCycleProfileQuotient_unique⟩,
    ⟨``ReducibleFlow.Formal.numericInventoryRemoveCycle, ``ReducibleFlow.Statement.profile_output_numericInventoryRemoveCycle,
      ``ReducibleFlow.Statement.profile_numericInventoryRemoveCycle_native, ``ReducibleFlow.Statement.profile_numericInventoryRemoveCycle_unique⟩,
    ⟨``ReducibleFlow.Formal.cyclePartitionNumericProfile, ``ReducibleFlow.Statement.profile_output_cyclePartitionNumericProfile,
      ``ReducibleFlow.Statement.profile_cyclePartitionNumericProfile_native, ``ReducibleFlow.Statement.profile_cyclePartitionNumericProfile_unique⟩,
    ⟨``ReducibleFlow.Statement.cycleSuccessor, ``ReducibleFlow.Statement.CycleSuccessorOutput,
      ``ReducibleFlow.Statement.cycle_successor_output_native, ``ReducibleFlow.Statement.cycle_successor_output_unique⟩]
  let report ← liftTermElabM (auditSpecifiedStatementRoots roots bindings)
  IO.FS.writeFile "referee_rooted_ports.json" report.pretty

#audit_referee_ports
