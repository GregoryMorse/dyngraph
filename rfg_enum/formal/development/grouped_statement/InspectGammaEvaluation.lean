module
public meta import StatementDependencyAudit
import all GammaDeterminantCaller

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.gamma_physical_package,
  ReducibleFlow.Statement.gamma_partition_word_length,
  ReducibleFlow.Statement.gamma_determinant_package,
  ReducibleFlow.Statement.gamma_block_determinant,
  ReducibleFlow.Statement.gamma_unit_census,
  ReducibleFlow.Statement.gamma_empty_census,
  ReducibleFlow.Statement.gamma_singleton_census,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.same_permutation_orbit_refl,
  ReducibleFlow.Formal.same_permutation_orbit_symm,
  ReducibleFlow.Formal.same_permutation_orbit_trans,
  ReducibleFlow.Statement.gamma_choice_finite,
  ReducibleFlow.Statement.gamma_label_iso_finite,
  ReducibleFlow.Statement.finiteSomewhereGraphs,
  ReducibleFlow.Statement.finitePartitions
] to "gamma_evaluation_statement_dependencies.json"
