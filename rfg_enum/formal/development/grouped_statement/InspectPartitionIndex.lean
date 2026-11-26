module
public meta import StatementDependencyAudit
import all RationalPartitionIndexBridges

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.c_count_index_bridge,
  ReducibleFlow.Statement.cycle_partition_finite,
  ReducibleFlow.Formal.nat_member_le_list_sum,
  ReducibleFlow.Formal.listSigma_nodup,
  ReducibleFlow.Formal.mem_listSigma
] to "partition_index_statement_dependencies.json"
