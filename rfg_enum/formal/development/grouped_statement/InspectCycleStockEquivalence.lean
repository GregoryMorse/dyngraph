module
public meta import StatementDependencyAudit
import all CycleStockPackages
import all FiniteContraction
#audit_statement [
  ReducibleFlow.Statement.stock_observe_injective,
  ReducibleFlow.Statement.stock_observe_cut,
  ReducibleFlow.Statement.stock_observe_scale,
  ReducibleFlow.Statement.stock_observe_mul,
  ReducibleFlow.Statement.stock_observe_power,
  ReducibleFlow.Statement.stock_observe_exp,
  ReducibleFlow.Statement.stock_observe_adams,
  ReducibleFlow.Statement.stock_observe_set,
  ReducibleFlow.Statement.stock_observe_prefix,
  ReducibleFlow.Statement.stock_observe_compose,
  ReducibleFlow.Statement.stock_operands_bridge,
  ReducibleFlow.Statement.stock_equations_iff,
  ReducibleFlow.Statement.stock_rooted_coefficient_native,
  ReducibleFlow.Statement.stock_cardinal_cycle_iff,
  ReducibleFlow.Statement.stock_equations_product_irrelevance,
  ReducibleFlow.Statement.stock_product_evaluation,
  ReducibleFlow.Statement.stock_eight_equations_not_unique,
  ReducibleFlow.Statement.finite_picard_fixed,
  ReducibleFlow.Statement.finite_picard_unique,
  ReducibleFlow.Statement.finite_picard_stable
] to "cycle_stock_equivalence_dependencies.json"
