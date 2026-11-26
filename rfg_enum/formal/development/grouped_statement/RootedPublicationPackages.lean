module
public import RootedPublicationModels
public import CountingPackages

@[expose] public section
namespace ReducibleFlow.Statement

theorem rooted_structure_package : RootedStructureSpecification := by
  exact ⟨structural_package.hu, geometry_package.hierarchy, geometry_package.regions,
    geometry_package.assembly, geometry_package.canonical, geometry_package.deletion,
    geometry_package.insertion, geometry_package.peel, geometry_package.quotient,
    geometry_package.unquotient⟩

theorem rooted_orbit_transfer_package : RootedOrbitTransferSpecification := by
  exact ⟨rotation_partition_injective, rotation_configuration_count, rotation_configuration_no_header,
    rotation_configuration_fixed_header, rotation_return_period⟩

theorem rooted_equivariant_package : RootedEquivariantSpecification := by
  exact ⟨compiled_cycle_table_fixed, compiled_cycle_table_unique, compiled_cycle_table_header,
    compiled_cycle_orbit_count, compiled_cycle_numerator_divisible,
    compiled_endpoint_numerator_exact, compiled_endpoint_orbit_count⟩

theorem rooted_publication_package : RootedPublicationSpecification := by
  exact ⟨identity_package, rooted_structure_package, executable_labeled_package,
    rooted_orbit_transfer_package, rooted_equivariant_package⟩

end ReducibleFlow.Statement
