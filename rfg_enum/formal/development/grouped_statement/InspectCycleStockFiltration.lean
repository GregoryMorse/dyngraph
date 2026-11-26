module
public meta import StatementDependencyAudit
import all CycleStockFiltration
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.stock_window_observe,
  ReducibleFlow.Statement.stock_window_apply,
  ReducibleFlow.Statement.stock_window_idempotent,
  ReducibleFlow.Statement.stock_window_bound,
  ReducibleFlow.Statement.stock_window_complete,
  ReducibleFlow.Statement.stock_window_separated,
  ReducibleFlow.Statement.stock_window_x_mul,
  ReducibleFlow.Statement.stock_x_mul_contraction
] to "cycle_stock_filtration_dependencies.json"
