module
/- New representation evidence only; existing subject audit roots are unchanged. -/
public meta import StatementDependencyAudit
import all DenseRefinedStatePackages
set_option maxHeartbeats 0

#audit_statement [
  ReducibleFlow.Statement.dense_refined_classes_positive,
  ReducibleFlow.Statement.dense_refined_classes_unique,
  ReducibleFlow.Statement.dense_refined_classes_entry,
  ReducibleFlow.Statement.dense_refined_classes_histogram_any,
  ReducibleFlow.Statement.dense_degree_clip_supported,
  ReducibleFlow.Statement.dense_degree_clip_identity,
  ReducibleFlow.Statement.dense_degree_clip_composition,
  ReducibleFlow.Statement.dense_degree_support_unbounded_population,
  ReducibleFlow.Statement.dense_refined_classes_histogram,
  ReducibleFlow.Statement.dense_refined_canonical_histogram,
  ReducibleFlow.Statement.dense_refined_double_canonical_histogram,
  ReducibleFlow.Statement.dense_refined_plain_counts,
  ReducibleFlow.Statement.dense_refined_plain_encode,
  ReducibleFlow.Statement.dense_refined_encode_valid,
  ReducibleFlow.Statement.dense_refined_encode_decode,
  ReducibleFlow.Statement.dense_refined_decode_encode_classes,
  ReducibleFlow.Statement.dense_refined_plain_decode,
  ReducibleFlow.Statement.dense_refined_decode_valid,
  ReducibleFlow.Statement.dense_refined_valid_realization,
  ReducibleFlow.Statement.dense_refined_next_encode,
  ReducibleFlow.Statement.dense_refined_root_encode
] to "dense_refined_state_dependencies.json"
