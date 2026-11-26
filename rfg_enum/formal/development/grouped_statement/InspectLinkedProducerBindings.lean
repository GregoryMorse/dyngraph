module
public meta import SpecifiedValueStatementAudit
import all LinkedProducerBindings

public meta section
open Lean Meta Elab Command

elab "#audit_linked_producer_ports" : command => do
  let bindings : Array SpecifiedValueBinding := #[
    ⟨``ReducibleFlow.Statement.cOrdinaryPrimitive,
      ``ReducibleFlow.Statement.OrdinaryComponentPort,
      ``ReducibleFlow.Statement.ordinary_component_port_native,
      ``ReducibleFlow.Statement.ordinary_component_port_unique⟩,
    ⟨``ReducibleFlow.Statement.bareEveryWordFraction,
      ``ReducibleFlow.Statement.EveryRootFractionPort,
      ``ReducibleFlow.Statement.every_root_fraction_port_native,
      ``ReducibleFlow.Statement.every_root_fraction_port_unique⟩]
  let report ← liftTermElabM (auditSpecifiedStatementRoots #[] bindings)
  IO.FS.writeFile "linked_producer_bindings.json" report.pretty
  logInfo "Both complete linked-producer meanings and native proof axioms checked."

#audit_linked_producer_ports
