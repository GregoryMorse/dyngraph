module
public meta import StatementDependencyAudit
import all ClosedTowerSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.closed_tower_package,
  ReducibleFlow.Statement.recursive_signatures_finite,
  ReducibleFlow.Statement.scalar_records_finite,
  ReducibleFlow.Statement.refined_fresh_rows_finite,
  ReducibleFlow.Statement.focus_forests_finite,
  ReducibleFlow.Formal.listProduct_nodup,
  ReducibleFlow.Formal.mem_listProduct
] to "closed_tower_statement_dependencies.json"
