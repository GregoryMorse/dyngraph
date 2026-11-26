module
public meta import SpecifiedValueStatementAudit
import all GroupedKernelPort
set_option maxHeartbeats 0

#audit_specified [] using
  ReducibleFlow.Statement.groupedMassKernel :
  ReducibleFlow.Statement.RetainedKernelOutput by
  ReducibleFlow.Statement.retained_kernel_output_native unique
  ReducibleFlow.Statement.retained_kernel_output_unique
  to "grouped_kernel_port.json"
