module
public meta import SpecifiedValueStatementAudit
import all RecurrenceProducerPorts
set_option maxHeartbeats 0

public meta section
open Lean Meta Elab Command

elab "#audit_core_recurrence_ports" : command => do
  let roots : Array Name := #[
    ``ReducibleFlow.Statement.recurrence_core_package,
    ``ReducibleFlow.Statement.standard_gamma_block_determinant,
    ``ReducibleFlow.Statement.gamma_partition_word_length,
    ``ReducibleFlow.Statement.gamma_compiler_equation,
    ``ReducibleFlow.Statement.gamma_partition_word_strictly_shorter,
    ``ReducibleFlow.Statement.gamma_unit_census,
    ``ReducibleFlow.Statement.gamma_empty_census,
    ``ReducibleFlow.Statement.gamma_singleton_census,
    ``ReducibleFlow.Formal.GraphIso.refl,
    ``ReducibleFlow.Formal.GraphIso.symm,
    ``ReducibleFlow.Formal.GraphIso.trans]
  let bindings : Array SpecifiedValueBinding := #[
    ⟨``ReducibleFlow.Statement.cOrdinaryPrimitive,
      ``ReducibleFlow.Statement.OrdinaryComponentPort,
      ``ReducibleFlow.Statement.ordinary_component_port_native,
      ``ReducibleFlow.Statement.ordinary_component_port_unique⟩,
    ⟨``ReducibleFlow.Statement.bareEveryWordFraction,
      ``ReducibleFlow.Statement.EveryRootFractionPort,
      ``ReducibleFlow.Statement.every_root_fraction_port_native,
      ``ReducibleFlow.Statement.every_root_fraction_port_unique⟩,
    ⟨``ReducibleFlow.Statement.groupedHeaderMass,
      ``ReducibleFlow.Statement.HeaderMassOutput,
      ``ReducibleFlow.Statement.header_mass_output_native,
      ``ReducibleFlow.Statement.header_mass_output_unique⟩,
    ⟨``ReducibleFlow.Statement.closedTwoHeaderMass,
      ``ReducibleFlow.Statement.TwoRootMassOutput,
      ``ReducibleFlow.Statement.two_root_mass_output_native,
      ``ReducibleFlow.Statement.two_root_mass_output_unique⟩,
    ⟨``ReducibleFlow.Statement.closedFanTotal,
      ``ReducibleFlow.Statement.FanTotalOutput,
      ``ReducibleFlow.Statement.fan_total_output_native,
      ``ReducibleFlow.Statement.fan_total_output_unique⟩]
  let report ← liftTermElabM (auditSpecifiedStatementRoots roots bindings)
  IO.FS.writeFile "core_recurrence_ports.json" report.pretty
  logInfo "Core recurrence, five unique producer ports and full native axioms checked."

#audit_core_recurrence_ports
