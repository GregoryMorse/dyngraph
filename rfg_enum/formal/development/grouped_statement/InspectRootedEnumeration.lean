module
public meta import StatementDependencyAudit
import all RootedEnumerationSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.rooted_enumeration_package,
  ReducibleFlow.Formal.rooted_iso_refl,
  ReducibleFlow.Formal.rooted_iso_symm,
  ReducibleFlow.Formal.rooted_iso_trans,
  ReducibleFlow.Formal.root_exit_iso_refl,
  ReducibleFlow.Formal.root_exit_iso_symm,
  ReducibleFlow.Formal.root_exit_iso_trans,
  ReducibleFlow.Statement.cycle_vertex_positive,
  ReducibleFlow.Formal.RationalSeries
] to "rooted_enumeration_statement_dependencies.json"
