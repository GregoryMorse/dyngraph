module
public meta import StatementDependencyAudit
import all CycleStockPackages
#audit_statement [
  ReducibleFlow.Statement.stock_cardinal_cycle_package
] to "cycle_stock_statement_dependencies.json"
