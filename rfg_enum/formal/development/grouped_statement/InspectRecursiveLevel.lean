module
public meta import StatementDependencyAudit
import all RecursiveLevelSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.recursive_level_package,
  ReducibleFlow.Statement.focus_forests_finite,
  ReducibleFlow.Statement.recursive_signatures_finite,
  ReducibleFlow.Statement.scalar_records_finite,
  ReducibleFlow.Statement.refined_fresh_rows_finite,
  ReducibleFlow.Formal.listProduct_nodup,
  ReducibleFlow.Formal.mem_listProduct
] to "recursive_level_statement_dependencies.json"
