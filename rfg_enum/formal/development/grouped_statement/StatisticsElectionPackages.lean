module
public import StatisticsElectionModels
public import GeometryPackages
public import GammaPhysicalPackages
public import GammaDeterminantPackages
public import SomeElectionCompilerPackages
public import BareEveryElectionPackages
public import CoreCountingPackages
public import LevelConjunctionPackages
public import RefinedDagPackages
public import FlatMasterPackages
public import RefinedLiftPackages
public import FocusOrbitPackages
public import LayerSievePackages
public import PlainTransferPackages
public import RefinedTransferPackages
public import TowerPopulationPackages
public import ClosedTowerPackages

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

/-- A complete conjunction of the existing proved mathematics, using the
new closed eleven-class backend for the every-election arithmetic. -/
theorem statistics_election_package : StatisticsElectionSpecification.{u,v,w} :=
  ⟨geometry_package.normalForm, geometry_package.someElection,
    geometry_package.everyElection, moment_package, election_package,
    mass_package, grouped_mass_evaluation_package, closed_two_header_package,
    gamma_physical_package, gamma_determinant_package,
    compiled_some_election_package, bare_every_election_package,
    core_counting_package, level_conjunction_package, all_refined_dag_package,
    flat_master_package, refined_lift_package, focus_orbit_package,
    layer_sieve_package, plain_transfer_package, refined_transfer_package,
    recursive_level_package, tower_population_package, closed_tower_package⟩

end ReducibleFlow.Statement
