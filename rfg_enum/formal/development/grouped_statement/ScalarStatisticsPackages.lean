module
public import ScalarStatisticsModels
public import ScalarDegreeLiftPackages
public import DenseStatisticsPackages

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

theorem scalar_statistics_specification_iff : ScalarStatisticsSpecification.{u,v,w} ↔
    DenseStatisticsSpecification.{u,v,w} := by
  constructor
  · intro h
    exact {
      normalForm := h.normalForm
      someComponents := h.someComponents
      everyComponents := h.everyComponents
      moments := h.moments
      labeledElections := h.labeledElections
      massRecurrence := h.massRecurrence
      massEvaluation := h.massEvaluation
      twoProtectedRoots := h.twoProtectedRoots
      gamma := h.gamma
      determinant := h.determinant
      someProducer := h.someProducer
      everyProducer := h.everyProducer
      core := h.core
      levels := h.levels
      dagTables := h.dagTables
      flatMaster := h.flatMaster
      refinedLifts := scalar_refined_lift_specification_iff.mp h.refinedLifts
      focusOrbits := h.focusOrbits
      layerSieve := h.layerSieve
      plainTransfer := h.plainTransfer
      refinedTransfer := h.refinedTransfer
      recursiveLevels := h.recursiveLevels
      physicalTowers := h.physicalTowers
      closedTowers := h.closedTowers }
  · intro h
    exact {
      normalForm := h.normalForm
      someComponents := h.someComponents
      everyComponents := h.everyComponents
      moments := h.moments
      labeledElections := h.labeledElections
      massRecurrence := h.massRecurrence
      massEvaluation := h.massEvaluation
      twoProtectedRoots := h.twoProtectedRoots
      gamma := h.gamma
      determinant := h.determinant
      someProducer := h.someProducer
      everyProducer := h.everyProducer
      core := h.core
      levels := h.levels
      dagTables := h.dagTables
      flatMaster := h.flatMaster
      refinedLifts := scalar_refined_lift_specification_iff.mpr h.refinedLifts
      focusOrbits := h.focusOrbits
      layerSieve := h.layerSieve
      plainTransfer := h.plainTransfer
      refinedTransfer := h.refinedTransfer
      recursiveLevels := h.recursiveLevels
      physicalTowers := h.physicalTowers
      closedTowers := h.closedTowers }

theorem scalar_statistics_package : ScalarStatisticsSpecification.{u,v,w} :=
  scalar_statistics_specification_iff.mpr dense_statistics_package

end ReducibleFlow.Statement
