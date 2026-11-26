module
public meta import StatementDependencyAudit
import all ScalarDegreeLiftPackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.scalar_refined_lift_package
] to "scalar_degree_statement_dependencies.json"
