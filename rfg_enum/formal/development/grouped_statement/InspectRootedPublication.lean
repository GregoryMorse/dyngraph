module
public meta import StatementDependencyAudit
import all RootedPublicationSolutionRoot
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.rooted_publication_package
] to "rooted_publication_statement_dependencies.json"
