module
public meta import StatementDependencyAudit
import all ClosedTwoHeaderSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.closed_two_header_package,
  ReducibleFlow.Statement.grouped_mass_classes_finite,
  ReducibleFlow.Statement.grouped_mass_choices_finite,
  ReducibleFlow.Formal.mem_sorted_mass_values,
  ReducibleFlow.Formal.sorted_mass_values_nodup,
  ReducibleFlow.Formal.nodup_map_on,
  ReducibleFlow.Formal.uniqueList_nodup,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.subtypeVertices_complete
] to "closed_two_header_statement_dependencies.json"
