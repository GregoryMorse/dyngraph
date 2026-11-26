module
public meta import StatementDependencyAudit
import all CompactElectionPackages
import all UniformSolution
import all InventoryEndpointPackages
import all TransferPackages

set_option maxHeartbeats 0
#audit_statement [
  ReducibleFlow.Statement.identity_package,
  ReducibleFlow.Statement.structural_package,
  ReducibleFlow.Statement.edge_package,
  ReducibleFlow.Statement.terminal_package,
  ReducibleFlow.Statement.executable_labeled_package,
  ReducibleFlow.Statement.election_package,
  ReducibleFlow.Statement.moment_package,
  ReducibleFlow.Statement.series_package,
  ReducibleFlow.Statement.mass_package,
  ReducibleFlow.Statement.protected_package,
  ReducibleFlow.Statement.geometry_package,
  ReducibleFlow.Statement.uee_package,
  ReducibleFlow.Statement.fan_package,
  ReducibleFlow.Statement.compact_election_package,
  ReducibleFlow.Statement.compact_cycle_package,
  ReducibleFlow.Statement.gamma_physical_package,
  ReducibleFlow.Statement.gamma_determinant_package,
  ReducibleFlow.Statement.gamma_block_determinant,
  ReducibleFlow.Statement.gamma_partition_word_length,
  ReducibleFlow.Statement.gamma_unit_census,
  ReducibleFlow.Statement.gamma_empty_census,
  ReducibleFlow.Statement.gamma_singleton_census,
  ReducibleFlow.Statement.election_some_primitive_gamma,
  ReducibleFlow.Statement.inventory_table_fixed,
  ReducibleFlow.Statement.inventory_table_unique,
  ReducibleFlow.Statement.inventory_table_header,
  ReducibleFlow.Statement.inventory_orbit_count,
  ReducibleFlow.Statement.inventory_numerator_divisible,
  ReducibleFlow.Statement.inventory_endpoint_numerator_exact,
  ReducibleFlow.Statement.inventory_endpoint_orbit_count,
  ReducibleFlow.Statement.rotation_partition_injective,
  ReducibleFlow.Statement.rotation_configuration_count,
  ReducibleFlow.Statement.rotation_configuration_no_header,
  ReducibleFlow.Statement.rotation_configuration_fixed_header,
  ReducibleFlow.Statement.rotation_return_period,
  ReducibleFlow.Statement.gamma_choice_finite,
  ReducibleFlow.Statement.gamma_label_iso_finite,
  ReducibleFlow.Statement.gammaOrbitFinite,
  ReducibleFlow.Statement.finiteSomewhereGraphs,
  ReducibleFlow.Statement.finitePartitions,
  ReducibleFlow.Statement.cycle_partition_finite,
  ReducibleFlow.Formal.GraphIso.refl,
  ReducibleFlow.Formal.GraphIso.symm,
  ReducibleFlow.Formal.GraphIso.trans
] to "principal_union_statement_dependencies.json"
