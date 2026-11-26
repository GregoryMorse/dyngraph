module
public meta import ProofErasedStatementAudit
import all RefereePublicationScope
set_option maxHeartbeats 2000000
#audit_proof_erased [
  ReducibleFlow.Statement.referee_arithmetic_record,
  ReducibleFlow.Statement.referee_full_publication_scope
] to "referee_full_scope.json"
