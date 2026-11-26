module
public meta import StatementDependencyAudit
import all RefinedDagPackages

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.all_refined_dag_package
] to "refined_dag_statement_dependencies.json"
