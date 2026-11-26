module
public meta import StatementDependencyAudit
import all ElevenBareBlockSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.bare_block_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.same_permutation_orbit_refl,
  ReducibleFlow.Formal.same_permutation_orbit_symm,
  ReducibleFlow.Formal.same_permutation_orbit_trans,
  ReducibleFlow.Formal.orbitVertexFiberListing,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.listSigma_nodup,
  ReducibleFlow.Formal.mem_listSigma
] to "eleven_bare_block_statement_dependencies.json"
#audit_statement [
  ReducibleFlow.Statement.bare_block_terms_original,
  ReducibleFlow.Statement.bare_ring_prefix_native,
  ReducibleFlow.Statement.bare_ring_original_body
] to "eleven_bare_block_supporting_dependencies.json"
