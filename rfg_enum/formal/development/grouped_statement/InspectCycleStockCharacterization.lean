module
public meta import StatementDependencyAudit
import all CharacterizedCyclePackages
set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.stock_set_causal,
  ReducibleFlow.Statement.stock_tree_step_contraction,
  ReducibleFlow.Statement.stock_tree_fixed,
  ReducibleFlow.Statement.stock_tree_unique_fixed,
  ReducibleFlow.Statement.stock_marked_step_contraction,
  ReducibleFlow.Statement.stock_marked_fixed,
  ReducibleFlow.Statement.stock_marked_unique,
  ReducibleFlow.Statement.stock_producer_phi_regular,
  ReducibleFlow.Statement.stock_compose_causal,
  ReducibleFlow.Statement.stock_block_step_contraction,
  ReducibleFlow.Statement.stock_block_fixed,
  ReducibleFlow.Statement.stock_block_unique,
  ReducibleFlow.Statement.stock_complete_equations_unique,
  ReducibleFlow.Statement.stock_complete_equations_iff,
  ReducibleFlow.Statement.stock_complete_equations_exists_unique,
  ReducibleFlow.Statement.stock_producer_characterization,
  ReducibleFlow.Statement.characterized_cycle_specification_iff
] to "cycle_stock_characterization_dependencies.json"
