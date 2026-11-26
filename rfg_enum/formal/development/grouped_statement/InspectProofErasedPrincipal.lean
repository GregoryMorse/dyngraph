module
public meta import ProofErasedStatementAudit
import all CoordinatePrincipalRoot
set_option maxHeartbeats 0

#audit_proof_erased [
  ReducibleFlow.Statement.cardinal_structure_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Statement.bareCompleteBlock
] to "proof_erased_structure_dependencies.json"

#audit_proof_erased [
  ReducibleFlow.Statement.rooted_enumeration_package,
  ReducibleFlow.Formal.RationalSeries,
  ReducibleFlow.Statement.cardinal_structure_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Statement.bareCompleteBlock,
  ReducibleFlow.Statement.coordinate_statistics_package,
  ReducibleFlow.Statement.standard_gamma_block_determinant,
  ReducibleFlow.Statement.gamma_partition_word_length,
  ReducibleFlow.Statement.gamma_compiler_equation,
  ReducibleFlow.Statement.gamma_partition_word_strictly_shorter,
  ReducibleFlow.Statement.gamma_unit_census,
  ReducibleFlow.Statement.gamma_empty_census,
  ReducibleFlow.Statement.gamma_singleton_census,
  ReducibleFlow.Statement.focus_parents_exist,
  ReducibleFlow.Statement.focus_longest_path_layers,
  ReducibleFlow.Formal.GraphIso.refl,
  ReducibleFlow.Formal.GraphIso.symm,
  ReducibleFlow.Formal.GraphIso.trans,
  ReducibleFlow.Formal.marked_maximal_clean_regions_eq_or_disjoint,
  ReducibleFlow.Formal.marked_level_entry_spec,
  ReducibleFlow.Formal.marked_level_child_entry_different,
  ReducibleFlow.Formal.marked_level_partition,
  ReducibleFlow.Formal.top_block_escape,
  ReducibleFlow.Formal.return_base_reducible,
  ReducibleFlow.Formal.dominator_cones_laminar,
  ReducibleFlow.Formal.flat_cone_no_shot_root,
  ReducibleFlow.Formal.nested_cone_focus_target,
  ReducibleFlow.Formal.return_vertex_not_focus,
  ReducibleFlow.Formal.return_shot_in_valid_cone,
  ReducibleFlow.Formal.return_shooting_child_unique,
  ReducibleFlow.Formal.return_shooting_cones_comparable,
  ReducibleFlow.Formal.flat_escape_target_scc,
  ReducibleFlow.Formal.cone_focus_unique,
  ReducibleFlow.Formal.flat_focus_header_iff,
  ReducibleFlow.Formal.flat_focus_orbit_iff,
  ReducibleFlow.Formal.dag_cone_coverage_iff,
  ReducibleFlow.Formal.transported_focus_some_iff,
  ReducibleFlow.Formal.reach_map,
  ReducibleFlow.Formal.transport_forest_identity,
  ReducibleFlow.Formal.focus_transport_reverse,
  ReducibleFlow.Formal.transport_forest_composition
] to "proof_erased_principal_dependencies.json"
