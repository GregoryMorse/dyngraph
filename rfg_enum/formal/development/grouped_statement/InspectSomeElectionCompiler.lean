module
public meta import StatementDependencyAudit
import all SomeElectionCompilerSolutionRoot

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.compiled_some_election_package,
  ReducibleFlow.Statement.gamma_compiler_equation,
  ReducibleFlow.Statement.gamma_partition_word_strictly_shorter,
  ReducibleFlow.Statement.gamma_choice_finite,
  ReducibleFlow.Statement.gamma_listing_finite,
  ReducibleFlow.Statement.gamma_label_iso_finite,
  ReducibleFlow.Statement.cycle_partition_finite,
  ReducibleFlow.Statement.finiteSomewhereGraphs,
  ReducibleFlow.Statement.finitePartitions,
  ReducibleFlow.Formal.mem_uniqueList,
  ReducibleFlow.Formal.subtypeVertices_complete,
  ReducibleFlow.Formal.same_permutation_orbit_refl,
  ReducibleFlow.Formal.same_permutation_orbit_symm,
  ReducibleFlow.Formal.same_permutation_orbit_trans,
  ReducibleFlow.Formal.GraphIso.refl,
  ReducibleFlow.Formal.GraphIso.symm,
  ReducibleFlow.Formal.GraphIso.trans
] to "some_election_compiler_statement_dependencies.json"
