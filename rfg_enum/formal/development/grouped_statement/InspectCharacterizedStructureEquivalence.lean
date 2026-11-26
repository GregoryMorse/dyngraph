module
public meta import StatementDependencyAudit
import all CharacterizedStructurePackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.characterized_structure_specification_iff
] to "characterized_structure_equivalence_dependencies.json"
