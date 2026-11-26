module
public meta import DeclarationBinderAudit
import all GroupedKernelPort

#audit_declaration_binders [
  ReducibleFlow.Statement.RetainedKernelOutput,
  ReducibleFlow.Statement.retained_kernel_output_native,
  ReducibleFlow.Statement.retained_kernel_output_unique
] to "kernel_port_binders.json"
