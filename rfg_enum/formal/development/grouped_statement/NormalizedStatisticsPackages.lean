module
public import NormalizedStatisticsModels
public import StatisticsElectionPackages
public import TowerRecursivePackages
public import TowerPlainPackages
public import SharedRefinedPackages

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

/-- All 24 clauses are retained, including all nine recursive-level and
all four plain and four refined transfer assertions, not only final counts. -/
theorem normalized_statistics_specification_iff :
    NormalizedStatisticsSpecification.{u,v,w} ↔ StatisticsElectionSpecification.{u,v,w} := by
  constructor
  · intro h
    exact ⟨h.normalForm, h.someComponents, h.everyComponents, h.moments,
      h.labeledElections, h.massRecurrence, h.massEvaluation, h.twoProtectedRoots,
      h.gamma, h.determinant, h.someProducer, h.everyProducer, h.core, h.levels,
      h.dagTables, h.flatMaster, h.refinedLifts, h.focusOrbits, h.layerSieve,
      tower_plain_specification_iff.mp h.plainTransfer,
      shared_refined_specification_iff.mp h.refinedTransfer,
      tower_recursive_specification_iff.mp h.recursiveLevels, h.physicalTowers, h.closedTowers⟩
  · intro h
    exact ⟨h.normalForm, h.someComponents, h.everyComponents, h.moments,
      h.labeledElections, h.massRecurrence, h.massEvaluation, h.twoProtectedRoots,
      h.gamma, h.determinant, h.someProducer, h.everyProducer, h.core, h.levels,
      h.dagTables, h.flatMaster, h.refinedLifts, h.focusOrbits, h.layerSieve,
      tower_plain_specification_iff.mpr h.plainTransfer,
      shared_refined_specification_iff.mpr h.refinedTransfer,
      tower_recursive_specification_iff.mpr h.recursiveLevels, h.physicalTowers, h.closedTowers⟩

theorem normalized_statistics_package : NormalizedStatisticsSpecification.{u,v,w} :=
  normalized_statistics_specification_iff.mpr statistics_election_package

end ReducibleFlow.Statement
