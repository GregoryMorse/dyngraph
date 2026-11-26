module
public meta import StatementDependencyAudit
import all UnpointedFunctionalPackages

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.unpointed_functional_package,
  ReducibleFlow.Statement.cycle_partition_finite
] to "unpointed_functional_statement_dependencies.json"
