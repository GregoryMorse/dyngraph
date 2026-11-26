module
public meta import ProofErasedStatementAudit
import all FinalPublicationScope

set_option maxHeartbeats 2000000
#audit_proof_erased [
  ReducibleFlow.Statement.final_publication_scope_from_interfaces,
  ReducibleFlow.Statement.final_publication_scope
] to "final_publication_scope.json"
