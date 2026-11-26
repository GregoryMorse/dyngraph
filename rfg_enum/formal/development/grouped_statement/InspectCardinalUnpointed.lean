module
public meta import StatementDependencyAudit
import all CardinalUnpointedSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.cardinal_bare_unpointed_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Statement.bareCompleteBlock,
  ReducibleFlow.Formal.same_permutation_orbit_refl,
  ReducibleFlow.Formal.same_permutation_orbit_symm,
  ReducibleFlow.Formal.same_permutation_orbit_trans,
  ReducibleFlow.Formal.listSigma_nodup,
  ReducibleFlow.Formal.mem_listSigma
] to "cardinal_unpointed_statement_dependencies.json"
#audit_statement [
  ReducibleFlow.Statement.cardinal_inventory_eq_native,
  ReducibleFlow.Statement.cardinal_inventory_law_iff,
  ReducibleFlow.Statement.cardinal_bare_graph_specification_iff,
  ReducibleFlow.Statement.cardinal_bare_block_specification_iff,
  ReducibleFlow.Statement.cardinal_unpointed_fixed_native,
  ReducibleFlow.Statement.cardinal_block_tree_specification_iff,
  ReducibleFlow.Statement.cardinal_bare_unpointed_specification_iff
] to "cardinal_unpointed_equivalence_dependencies.json"
