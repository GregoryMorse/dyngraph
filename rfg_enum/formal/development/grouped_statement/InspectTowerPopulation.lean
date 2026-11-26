module
public meta import StatementDependencyAudit
import all TowerPopulationSolutionRoot

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.tower_population_package,
  ReducibleFlow.Statement.tower_graphs_finite,
  ReducibleFlow.Statement.tower_trees_finite,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.nodup_map_on
] to "tower_population_statement_dependencies.json"
