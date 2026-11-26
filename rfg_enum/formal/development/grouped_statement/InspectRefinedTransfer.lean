module
public meta import StatementDependencyAudit
import all RefinedTransferSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.refined_transfer_package,
  ReducibleFlow.Statement.layer_assemblies_finite,
  ReducibleFlow.Statement.refined_escapes_finite,
  ReducibleFlow.Statement.refined_degree_rows_finite,
  ReducibleFlow.Statement.refined_fresh_rows_finite,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.uniqueList_nodup,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.nodup_map_on,
  ReducibleFlow.Formal.listProduct_nodup,
  ReducibleFlow.Formal.mem_listProduct,
  ReducibleFlow.Formal.piCandidates_nodup,
  ReducibleFlow.Formal.piCandidates_cover,
  ReducibleFlow.Formal.sum_map_single_weight
] to "refined_transfer_statement_dependencies.json"
