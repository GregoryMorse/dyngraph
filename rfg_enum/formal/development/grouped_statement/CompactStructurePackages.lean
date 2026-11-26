module
public import CompactStructureModels
public import StructureEverywherePackages
public import EverywhereGeometryPackages

@[expose] public section
namespace ReducibleFlow.Statement

/-- A projection of the existing complete proofs, not a new counting oracle. -/
theorem compact_structure_package : CompactStructureSpecification :=
  ⟨rooted_structure_package, everywhere_geometry_package,
    structural_package, edge_package, rooted_orbit_transfer_package,
    series_package, uee_package, support_package, network_recognition_package,
    cycle_functional_package, bare_unpointed_package⟩

end ReducibleFlow.Statement
