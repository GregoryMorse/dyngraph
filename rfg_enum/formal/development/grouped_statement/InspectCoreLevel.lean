module
public meta import StatementDependencyAudit
import all CoreLevelSolutionRoot

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.core_counting_package,
  ReducibleFlow.Statement.level_conjunction_package,
  ReducibleFlow.Statement.core_listing_finite,
  ReducibleFlow.Statement.core_positions_finite,
  ReducibleFlow.Formal.nodup_map_on,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.marked_maximal_clean_regions_eq_or_disjoint,
  ReducibleFlow.Formal.sameSCC_refl,
  ReducibleFlow.Formal.sameSCC_symm,
  ReducibleFlow.Formal.sameSCC_trans,
  ReducibleFlow.Formal.marked_level_entry_spec,
  ReducibleFlow.Formal.marked_level_child_entry_different,
  ReducibleFlow.Formal.marked_level_partition,
  ReducibleFlow.Formal.top_block_escape,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.return_base_reducible
] to "core_level_statement_dependencies.json"
