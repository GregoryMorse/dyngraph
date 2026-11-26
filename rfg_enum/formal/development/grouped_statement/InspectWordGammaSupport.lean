module
public meta import StatementDependencyAudit
import all WordStatisticsPackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.gamma_word_recurrence,
  ReducibleFlow.Statement.gamma_atlas_inverse_sum_word,
  ReducibleFlow.Statement.gamma_atlas_cycle_word,
  ReducibleFlow.Statement.gamma_word_det_block_exact,
  ReducibleFlow.Statement.gamma_word_det_assembly_exact,
  ReducibleFlow.Statement.gamma_word_compiler_exact,
  ReducibleFlow.Statement.gamma_word_compiler_agrees,
  ReducibleFlow.Statement.gamma_word_empty_census,
  ReducibleFlow.Statement.gamma_word_unit_census,
  ReducibleFlow.Statement.word_some_primitive_agrees,
  ReducibleFlow.Statement.word_some_fixed_agrees,
  ReducibleFlow.Statement.word_some_numerator_agrees,
  ReducibleFlow.Statement.word_some_election_specification_iff,
  ReducibleFlow.Statement.word_statistics_specification_iff,
  ReducibleFlow.Statement.gamma_compiler_equation
] to "word_gamma_support_dependencies.json"
