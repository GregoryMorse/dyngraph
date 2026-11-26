module
public meta import StatementDependencyAudit
import all CharacterizedStructurePackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.characterized_structure_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Statement.bareCompleteBlock
] to "characterized_structure_statement_dependencies.json"
