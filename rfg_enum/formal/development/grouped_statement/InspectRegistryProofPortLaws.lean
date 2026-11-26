module
public meta import StatementDependencyAudit
import all RegistryProofPortLaws
#audit_statement [
  ReducibleFlow.Statement.proof_port_listing_irrelevance,
  ReducibleFlow.Statement.proof_port_cycle_successor
] to "registry_proof_port_laws_dependencies.json"
