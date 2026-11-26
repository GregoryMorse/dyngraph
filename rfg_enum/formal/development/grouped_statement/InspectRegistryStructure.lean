module
public meta import StatementDependencyAudit
import all RegistryScopeSolutionRoot
import all FocusLayerPackages
import all GammaDeterminantCaller
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.cardinal_structure_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Statement.bareCompleteBlock
] to "registry_structure_dependencies.json"
