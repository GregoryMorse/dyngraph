module
public meta import StatementDependencyAudit
import all ElevenBareUnpointedSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.bare_unpointed_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Statement.bareCompleteBlock,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.same_permutation_orbit_refl,
  ReducibleFlow.Formal.same_permutation_orbit_symm,
  ReducibleFlow.Formal.same_permutation_orbit_trans,
  ReducibleFlow.Formal.orbitVertexFiberListing,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.listSigma_nodup,
  ReducibleFlow.Formal.mem_listSigma
] to "eleven_bare_unpointed_statement_dependencies.json"
#audit_statement [
  ReducibleFlow.Statement.bare_block_index_native,
  ReducibleFlow.Statement.bare_native_block_zero,
  ReducibleFlow.Statement.bare_complete_block_native
] to "eleven_bare_unpointed_supporting_dependencies.json"
