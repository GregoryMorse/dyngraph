module
public meta import StatementDependencyAudit
import all CoordinatePrincipalRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.coordinate_tower_chart_graph,
  ReducibleFlow.Statement.coordinate_tower_chart_bijective,
  ReducibleFlow.Statement.coordinate_tower_mass_chart,
  ReducibleFlow.Statement.coordinate_tower_card_chart,
  ReducibleFlow.Statement.coordinate_tower_population_specification_iff,
  ReducibleFlow.Statement.coordinate_statistics_specification_iff
] to "coordinate_tower_support_dependencies.json"
