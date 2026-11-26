module
public meta import StatementDependencyAudit
import all LayerSieveSolutionRoot

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.layer_sieve_package,
  ReducibleFlow.Statement.layer_regimes_finite,
  ReducibleFlow.Statement.layer_assignments_finite,
  ReducibleFlow.Statement.layer_configurations_finite,
  ReducibleFlow.Statement.layer_good_finite,
  ReducibleFlow.Statement.layer_prefix_finite,
  ReducibleFlow.Statement.layer_positions_finite,
  ReducibleFlow.Statement.layer_assemblies_finite,
  ReducibleFlow.Statement.layer_rows_finite,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.nodup_map_on
] to "layer_sieve_statement_dependencies.json"
