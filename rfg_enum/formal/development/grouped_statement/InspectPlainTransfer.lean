module
public meta import StatementDependencyAudit
import all PlainTransferSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.plain_transfer_package,
  ReducibleFlow.Statement.layer_assemblies_finite
  , ReducibleFlow.Formal.layer_plain_production_cells_nodup
  , ReducibleFlow.Formal.listProduct_nodup
  , ReducibleFlow.Formal.mem_listProduct
  , ReducibleFlow.Formal.piCandidates_nodup
  , ReducibleFlow.Formal.piCandidates_cover
  , ReducibleFlow.Formal.numeric_weak_compositions_nodup
  , ReducibleFlow.Formal.numeric_weak_compositions_mem
  , ReducibleFlow.Formal.nat_member_le_list_sum
  , ReducibleFlow.Formal.numeric_composition_vector_parts
  , ReducibleFlow.Formal.numeric_composition_population_inverse
  , ReducibleFlow.Formal.numeric_population_parts_inverse
  , ReducibleFlow.Formal.sum_map_single_weight
  , ReducibleFlow.Formal.layer_plain_cache_next_valid
  , ReducibleFlow.Formal.layer_plain_raw_root_cache_valid
] to "plain_transfer_statement_dependencies.json"
