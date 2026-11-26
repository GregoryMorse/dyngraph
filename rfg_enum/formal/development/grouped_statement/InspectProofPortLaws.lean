module
public meta import StatementDependencyAudit
import all ProofPortRepairLaws
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.proof_port_setoid_irrelevance,
  ReducibleFlow.Statement.proof_port_fin_irrelevance,
  ReducibleFlow.Statement.proof_port_subtype_irrelevance,
  ReducibleFlow.Statement.proof_port_unique_entry_formula
] to "proof_port_laws_dependencies.json"
