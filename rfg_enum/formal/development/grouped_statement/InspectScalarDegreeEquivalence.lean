module
public meta import StatementDependencyAudit
import all ScalarStatisticsPackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.scalar_column_choices,
  ReducibleFlow.Statement.scalar_target_product_coefficient,
  ReducibleFlow.Statement.scalar_exit_coefficient,
  ReducibleFlow.Statement.scalar_optional_hit_allowed,
  ReducibleFlow.Statement.scalar_optional_allowed_sum,
  ReducibleFlow.Statement.scalar_row_mass_indicator,
  ReducibleFlow.Statement.scalar_row_lift_count,
  ReducibleFlow.Statement.scalar_row_coefficient,
  ReducibleFlow.Statement.scalar_exit_lift_count,
  ReducibleFlow.Statement.scalar_shifted_exit_lift_count,
  ReducibleFlow.Statement.scalar_shifted_exit_coefficient,
  ReducibleFlow.Statement.scalar_column_coefficient,
  ReducibleFlow.Statement.scalar_refined_lift_specification_iff,
  ReducibleFlow.Statement.scalar_statistics_specification_iff
] to "scalar_degree_equivalence_dependencies.json"
