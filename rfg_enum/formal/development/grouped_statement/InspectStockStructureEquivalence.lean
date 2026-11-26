module
public meta import StatementDependencyAudit
import all StockStructurePackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.stock_structure_specification_iff
] to "stock_structure_equivalence_dependencies.json"
