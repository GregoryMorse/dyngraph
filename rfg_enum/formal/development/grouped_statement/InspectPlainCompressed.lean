module
public meta import StatementDependencyAudit
import all PlainCompressedSolutionRoot

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.plain_compressed_package,
  ReducibleFlow.Statement.layer_assemblies_finite,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.nodup_map_on
] to "plain_compressed_statement_dependencies.json"
