module
public meta import StatementDependencyAudit
import all RefinedLiftSolutionRoot

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.refined_lift_package,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.predicateCandidates_complete
] to "refined_lift_statement_dependencies.json"
