module
public meta import ProofErasedStatementAudit
import all RecurrencePortLinks
set_option maxHeartbeats 0

#audit_proof_erased [
  ReducibleFlow.Statement.recurrence_core_determines_ports,
  ReducibleFlow.Statement.recurrence_core_port_constraints_iff
] to "recurrence_port_constraints.json"
