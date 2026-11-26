module
public meta import StatementDependencyAudit
import all RecurrenceCorePackages
set_option maxHeartbeats 0

#audit_statement [
  ReducibleFlow.Statement.recurrence_core_scope_iff,
  ReducibleFlow.Statement.recurrence_fuel_laws
] to "core_recurrence_scope.json"
