module
public meta import StatementDependencyAudit
import all FactoredStatisticsPackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.layer_boolean_factor_indicator,
  ReducibleFlow.Statement.factored_layer_mass,
  ReducibleFlow.Statement.factored_layer_kernel_bridge,
  ReducibleFlow.Statement.factored_layer_rows_bridge,
  ReducibleFlow.Statement.factored_layer_prefix_bridge,
  ReducibleFlow.Statement.factored_layer_row_prefix_bridge,
  ReducibleFlow.Statement.factored_layer_whole_bridge,
  ReducibleFlow.Statement.factored_layer_evaluator_bridge,
  ReducibleFlow.Statement.factored_layer_column_bridge,
  ReducibleFlow.Statement.factored_layer_specification_iff,
  ReducibleFlow.Statement.factored_statistics_specification_iff
] to "factored_layer_equivalence_dependencies.json"
