module
public meta import SpecifiedValueStatementAudit
import all SelfcoreFamilyPackages
set_option maxHeartbeats 500000

#audit_specified [ReducibleFlow.Statement.selfcore_family_package] using
  ReducibleFlow.Statement.selfcoreCount : ReducibleFlow.Statement.SelfcoreOutput by
  ReducibleFlow.Statement.selfcore_output_native unique
  ReducibleFlow.Statement.selfcore_output_unique to "selfcore_family_port.json"
