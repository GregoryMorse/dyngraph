module
public meta import StatementDependencyAudit
import all FocusLayerPackages

/-! These are already proved graph-only mathematical statements. This audit
selects their literal statement closure, not their proof implementations. -/
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Formal.dominator_cones_laminar,
  ReducibleFlow.Formal.flat_cone_no_shot_root,
  ReducibleFlow.Formal.nested_cone_focus_target,
  ReducibleFlow.Formal.return_vertex_not_focus,
  ReducibleFlow.Formal.return_shot_in_valid_cone,
  ReducibleFlow.Formal.return_shooting_child_unique,
  ReducibleFlow.Formal.return_shooting_cones_comparable,
  ReducibleFlow.Formal.flat_escape_target_scc,
  ReducibleFlow.Statement.focus_parents_exist,
  ReducibleFlow.Formal.cone_focus_unique,
  ReducibleFlow.Formal.flat_focus_header_iff,
  ReducibleFlow.Formal.flat_focus_orbit_iff,
  ReducibleFlow.Formal.dag_cone_coverage_iff,
  ReducibleFlow.Statement.focus_longest_path_layers
] to "focus_layers_statement_dependencies.json"
