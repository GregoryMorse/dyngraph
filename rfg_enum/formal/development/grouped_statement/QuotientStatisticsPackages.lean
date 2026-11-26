module
public import QuotientStatisticsModels
public import StatisticsElectionPackages
public import QuotientCorePackages
public import PopulationClosedTowerEquivalence
public import PopulationRecursivePackages
public import PopulationPlainPackages
public import PopulationRefinedPackages

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

/-- All 24 subject fields and all original core conclusions survive;
the core formulation additionally covers every exact quotient realization. -/
theorem quotient_statistics_specification_iff :
    QuotientStatisticsSpecification.{u,v,w} ↔ StatisticsElectionSpecification.{u,v,w} := by
  constructor
  · intro h
    exact ⟨h.normalForm,h.someComponents,h.everyComponents,h.moments,
      h.labeledElections,h.massRecurrence,h.massEvaluation,h.twoProtectedRoots,
      h.gamma,h.determinant,h.someProducer,h.everyProducer,
      quotient_core_counting_specification_iff.mp h.core,h.levels,
      h.dagTables,h.flatMaster,h.refinedLifts,h.focusOrbits,h.layerSieve,
      population_tower_plain_specification_iff.mp h.plainTransfer,
      population_shared_refined_specification_iff.mp h.refinedTransfer,
      population_tower_recursive_specification_iff.mp h.recursiveLevels,h.physicalTowers,
      population_closed_tower_specification_iff.mp h.closedTowers⟩
  · intro h
    exact ⟨h.normalForm,h.someComponents,h.everyComponents,h.moments,
      h.labeledElections,h.massRecurrence,h.massEvaluation,h.twoProtectedRoots,
      h.gamma,h.determinant,h.someProducer,h.everyProducer,
      quotient_core_counting_specification_iff.mpr h.core,h.levels,
      h.dagTables,h.flatMaster,h.refinedLifts,h.focusOrbits,h.layerSieve,
      population_tower_plain_specification_iff.mpr h.plainTransfer,
      population_shared_refined_specification_iff.mpr h.refinedTransfer,
      population_tower_recursive_specification_iff.mpr h.recursiveLevels,h.physicalTowers,
      population_closed_tower_specification_iff.mpr h.closedTowers⟩

theorem quotient_statistics_package : QuotientStatisticsSpecification.{u,v,w} :=
  quotient_statistics_specification_iff.mpr statistics_election_package

end ReducibleFlow.Statement
