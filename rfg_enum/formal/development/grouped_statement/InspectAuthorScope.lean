module
public meta import StatementDependencyAudit
import all AuthorScopePackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.recurrence_election_package,
  ReducibleFlow.Statement.standard_gamma_block_determinant,
  ReducibleFlow.Statement.gamma_partition_word_length,
  ReducibleFlow.Statement.gamma_compiler_equation,
  ReducibleFlow.Statement.gamma_partition_word_strictly_shorter,
  ReducibleFlow.Statement.gamma_unit_census,
  ReducibleFlow.Statement.gamma_empty_census,
  ReducibleFlow.Statement.gamma_singleton_census,
  ReducibleFlow.Formal.GraphIso.refl,
  ReducibleFlow.Formal.GraphIso.symm,
  ReducibleFlow.Formal.GraphIso.trans
] to "author_recurrence_dependencies.json"
#audit_statement [
  ReducibleFlow.Statement.author_statistics_scope_iff,
  ReducibleFlow.Statement.legacy_dp_statistics_package
] to "author_scope_reconstruction.json"
