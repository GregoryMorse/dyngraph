module
public meta import StatementDependencyAudit
import all GroupedMassSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.grouped_mass_evaluation_package,
  ReducibleFlow.Statement.grouped_mass_classes_finite,
  ReducibleFlow.Statement.grouped_mass_choices_finite,
  ReducibleFlow.Formal.mem_sorted_mass_values,
  ReducibleFlow.Formal.sorted_mass_values_nodup,
  ReducibleFlow.Formal.nodup_map_on
] to "grouped_mass_statement_dependencies.json"
