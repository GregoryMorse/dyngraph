module
public meta import StatementDependencyAudit
import all TowerNumericSolutionRoot

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.tower_numeric_package,
  ReducibleFlow.Statement.tower_return_vertex_bound,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.nodup_map_on,
  ReducibleFlow.Formal.sameSCC_refl,
  ReducibleFlow.Formal.sameSCC_symm,
  ReducibleFlow.Formal.sameSCC_trans
] to "tower_numeric_statement_dependencies.json"
