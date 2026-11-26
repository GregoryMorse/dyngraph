module
public meta import StatementDependencyAudit
import all RegistrySigmaPortLaws
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.proof_port_listing_irrelevance,
  ReducibleFlow.Statement.proof_port_sigma_pair_eta
] to "registry_sigma_port_dependencies.json"
