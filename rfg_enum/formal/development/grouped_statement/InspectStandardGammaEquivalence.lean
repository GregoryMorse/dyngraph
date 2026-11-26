module
public meta import StatementDependencyAudit
import all StandardStatisticsPackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.gamma_permutation_labels_swap,
  ReducibleFlow.Statement.gamma_native_sign_standard,
  ReducibleFlow.Statement.standard_gamma_determinant_eq,
  ReducibleFlow.Statement.standard_gamma_determinant_specification_iff,
  ReducibleFlow.Statement.standard_statistics_specification_iff
] to "standard_gamma_equivalence_dependencies.json"
