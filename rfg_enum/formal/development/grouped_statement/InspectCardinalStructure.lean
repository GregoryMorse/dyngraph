module
public meta import StatementDependencyAudit
import all CardinalStructureSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.cardinal_structure_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Statement.bareCompleteBlock,
  ReducibleFlow.Formal.same_permutation_orbit_refl,
  ReducibleFlow.Formal.same_permutation_orbit_symm,
  ReducibleFlow.Formal.same_permutation_orbit_trans,
  ReducibleFlow.Formal.listSigma_nodup,
  ReducibleFlow.Formal.mem_listSigma,
  ReducibleFlow.Formal.election_mso_series_ENTIRE_three_boundary_cases,
  ReducibleFlow.Formal.election_mso_series_ENTIRE_two_pole_cases,
  ReducibleFlow.Formal.election_sp_states_ENTIRE_swap_coordinate_twice
] to "cardinal_structure_statement_dependencies.json"
#audit_statement [
  ReducibleFlow.Statement.listing_indicator_nat_card,
  ReducibleFlow.Statement.cardinal_inventory_eq_native,
  ReducibleFlow.Statement.cardinal_inventory_law_iff,
  ReducibleFlow.Statement.cardinal_cycle_specification_iff,
  ReducibleFlow.Statement.cardinal_bare_graph_specification_iff,
  ReducibleFlow.Statement.cardinal_bare_block_specification_iff,
  ReducibleFlow.Statement.cardinal_unpointed_fixed_native,
  ReducibleFlow.Statement.cardinal_block_tree_specification_iff,
  ReducibleFlow.Statement.cardinal_bare_unpointed_specification_iff,
  ReducibleFlow.Statement.cardinal_structure_specification_iff
] to "cardinal_structure_equivalence_dependencies.json"
