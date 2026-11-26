module
public meta import StatementDependencyAudit
import all FlatMasterSolutionRoot

set_option maxHeartbeats 0
#audit_statement [ReducibleFlow.Statement.flat_master_package] to "flat_master_statement_dependencies.json"
