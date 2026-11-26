module
public meta import StatementDependencyAudit
import all ClosedTowerSolutionRoot
set_option maxHeartbeats 0
/-! Exact dependency closure of the scalar tower statement. The separate
InspectClosedTower audit is preserved unchanged, including every historical
helper root, and must also pass. No supporting proof coverage is removed. -/
#audit_statement [
  ReducibleFlow.Statement.closed_tower_package,
  ReducibleFlow.Statement.closed_tower_scc_equivalence,
  ReducibleFlow.Statement.recursive_signatures_finite,
  ReducibleFlow.Statement.scalar_records_finite,
  ReducibleFlow.Statement.scalar_four_rows_finite,
  ReducibleFlow.Statement.focus_forests_finite
] to "scalar_tower_statement_dependencies.json"
