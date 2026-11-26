module
public meta import StatementDependencyAudit
import all ElevenBareSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.bare_algebra_package,
  ReducibleFlow.Statement.bare_iteration_original
] to "eleven_bare_statement_dependencies.json"
#audit_statement [
  ReducibleFlow.Statement.bare_algebra_package
] to "eleven_algebra_statement_dependencies.json"
#audit_statement [
  ReducibleFlow.Statement.bare_iteration_original
] to "eleven_original_statement_dependencies.json"
