module
public meta import StatementDependencyAudit
import all NetworkRecognitionPackages
import all NetworkConstructorEquations

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.support_recognition_package,
  ReducibleFlow.Formal.election_mso_series_ENTIRE_three_boundary_cases,
  ReducibleFlow.Formal.election_mso_series_ENTIRE_two_pole_cases,
  ReducibleFlow.Formal.network_interior_unit,
  ReducibleFlow.Formal.network_interior_edge,
  ReducibleFlow.Formal.network_interior_series,
  ReducibleFlow.Formal.network_interior_parallel,
  ReducibleFlow.Formal.network_interior_add,
  ReducibleFlow.Formal.network_interior_exchange,
  ReducibleFlow.Formal.network_graph_unit,
  ReducibleFlow.Formal.network_graph_edge,
  ReducibleFlow.Formal.network_graph_series,
  ReducibleFlow.Formal.network_graph_parallel,
  ReducibleFlow.Formal.network_graph_add,
  ReducibleFlow.Formal.network_graph_exchange,
  ReducibleFlow.Formal.network_series_left_pole,
  ReducibleFlow.Formal.network_series_left_value,
  ReducibleFlow.Formal.network_series_right_pole,
  ReducibleFlow.Formal.network_series_right_value,
  ReducibleFlow.Formal.network_swap_pole,
  ReducibleFlow.Formal.network_swap_value,
  ReducibleFlow.Formal.network_normalize_zero,
  ReducibleFlow.Formal.network_normalize_one,
  ReducibleFlow.Formal.network_normalize_two,
  ReducibleFlow.Formal.network_normalize_left,
  ReducibleFlow.Formal.network_normalize_right
] to "network_recognition_statement_dependencies.json"
