module
public meta import StatementDependencyAudit
import all ElevenBareGraphSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.bare_graph_package,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.same_permutation_orbit_refl,
  ReducibleFlow.Formal.same_permutation_orbit_symm,
  ReducibleFlow.Formal.same_permutation_orbit_trans,
  ReducibleFlow.Formal.orbitVertexFiberListing,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.listSigma_nodup,
  ReducibleFlow.Formal.mem_listSigma
] to "eleven_bare_graph_statement_dependencies.json"
