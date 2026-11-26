module
public meta import StatementDependencyAudit
import all SigmaCounting
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Formal.mem_listSigma,
  ReducibleFlow.Formal.listSigma_nodup
] to "sigma_source_proof_dependencies.json"
