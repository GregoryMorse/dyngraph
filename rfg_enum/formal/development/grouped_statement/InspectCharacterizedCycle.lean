module
public meta import StatementDependencyAudit
import all CharacterizedCyclePackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.characterized_cycle_package
] to "characterized_cycle_statement_dependencies.json"
