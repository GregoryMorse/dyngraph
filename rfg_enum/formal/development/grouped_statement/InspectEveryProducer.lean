module
public meta import StatementDependencyAudit
import all UnpointedWordPackages

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.unpointed_functional_package,
  ReducibleFlow.Statement.compiled_every_election_package,
  ReducibleFlow.Statement.cycle_partition_finite
] to "every_producer_statement_dependencies.json"
