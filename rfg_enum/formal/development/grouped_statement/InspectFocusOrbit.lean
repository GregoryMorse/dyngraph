module
public meta import StatementDependencyAudit
import all FocusOrbitSolutionRoot

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.focus_orbit_package,
  ReducibleFlow.Statement.focus_forests_finite,
  ReducibleFlow.Statement.focus_images_finite,
  ReducibleFlow.Statement.focus_assemblies_finite,
  ReducibleFlow.Statement.focus_shape_finite,
  ReducibleFlow.Statement.focus_portals_finite,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.nodup_map_on,
  ReducibleFlow.Formal.transported_focus_some_iff,
  ReducibleFlow.Formal.reach_map,
  ReducibleFlow.Formal.transport_forest_identity,
  ReducibleFlow.Formal.focus_transport_reverse,
  ReducibleFlow.Formal.transport_forest_composition
] to "focus_orbit_statement_dependencies.json"
