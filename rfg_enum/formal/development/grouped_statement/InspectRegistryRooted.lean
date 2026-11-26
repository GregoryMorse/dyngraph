module
public meta import StatementDependencyAudit
import all RegistryScopeSolutionRoot
import all FocusLayerPackages
import all GammaDeterminantCaller
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.rooted_enumeration_package,
  ReducibleFlow.Formal.RationalSeries
] to "registry_rooted_dependencies.json"
