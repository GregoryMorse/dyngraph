module
public meta import StatementDependencyAudit
import all FactoredLayerPackages
set_option maxHeartbeats 0
#audit_statement [ReducibleFlow.Statement.factored_layer_package]
  to "factored_layer_statement_dependencies.json"
