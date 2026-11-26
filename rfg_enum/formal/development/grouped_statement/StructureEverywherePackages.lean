module
public import StructureEverywhereModels
public import RootedPublicationPackages
public import NetworkRecognitionPackages
public import UEEPackages
public import CycleFunctionalPackages
public import ElevenBareUnpointedPackages

@[expose] public section
namespace ReducibleFlow.Statement

/-- The complete mathematical subject, retaining the already verified
structural, species, finite-recognition and closed cycle-index proofs. -/
theorem structure_everywhere_package : StructureEverywhereSpecification :=
  ⟨geometry_package, structural_package, edge_package,
    rooted_orbit_transfer_package, series_package, uee_package,
    support_package, network_recognition_package, cycle_functional_package,
    bare_unpointed_package⟩

end ReducibleFlow.Statement
