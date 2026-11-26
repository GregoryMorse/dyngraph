module
public meta import StatementDependencyAudit
import all StandardGammaDeterminantPackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.standard_gamma_determinant_package,
  ReducibleFlow.Statement.standard_gamma_block_determinant
] to "standard_gamma_statement_dependencies.json"
