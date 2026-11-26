module
public meta import SpecifiedValueStatementAudit
import all FlatStrongFamilyPackages

set_option maxHeartbeats 2000000
#audit_specified [ReducibleFlow.Statement.flat_strong_family_package] using
  ReducibleFlow.Statement.flatStrongNumber : ReducibleFlow.Statement.FlatStrongNumberOutput by
  ReducibleFlow.Statement.flat_strong_family_package unique
  ReducibleFlow.Statement.flat_strong_number_output_unique to "flat_strong_family_port.json"
