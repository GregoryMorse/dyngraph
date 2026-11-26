module
public import StandardStatisticsModels
public import StandardGammaDeterminantPackages
public import FactoredStatisticsPackages

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

theorem standard_statistics_specification_iff : StandardStatisticsSpecification.{u,v,w} ↔
    FactoredStatisticsSpecification.{u,v,w} := by
  constructor <;> intro h
  all_goals
    constructor
    all_goals
      first
      | exact h.normalForm
      | exact h.someComponents
      | exact h.everyComponents
      | exact h.moments
      | exact h.labeledElections
      | exact h.massRecurrence
      | exact h.massEvaluation
      | exact h.twoProtectedRoots
      | exact h.gamma
      | exact standard_gamma_determinant_specification_iff.mp h.determinant
      | exact standard_gamma_determinant_specification_iff.mpr h.determinant
      | exact h.someProducer
      | exact h.everyProducer
      | exact h.core
      | exact h.levels
      | exact h.dagTables
      | exact h.flatMaster
      | exact h.refinedLifts
      | exact h.focusOrbits
      | exact h.layerSieve
      | exact h.plainTransfer
      | exact h.refinedTransfer
      | exact h.recursiveLevels
      | exact h.physicalTowers
      | exact h.closedTowers

theorem standard_statistics_package : StandardStatisticsSpecification.{u,v,w} :=
  standard_statistics_specification_iff.mpr factored_statistics_package

end ReducibleFlow.Statement
