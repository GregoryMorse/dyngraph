module
/- Preserve every clause in the complete statistics/elections subject. -/
public import DenseStatisticsModels
public import DenseHistogramSpecificationPackages
public import QuotientStatisticsPackages

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

theorem dense_statistics_specification_iff : DenseStatisticsSpecification.{u,v,w} ↔
    QuotientStatisticsSpecification.{u,v,w} := by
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
      refinedLifts := h.refinedLifts
      focusOrbits := h.focusOrbits
      layerSieve := h.layerSieve
      plainTransfer := h.plainTransfer
      refinedTransfer := dense_histogram_specification_iff.mp h.refinedTransfer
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
      refinedLifts := h.refinedLifts
      focusOrbits := h.focusOrbits
      layerSieve := h.layerSieve
      plainTransfer := h.plainTransfer
      refinedTransfer := dense_histogram_specification_iff.mpr h.refinedTransfer
      recursiveLevels := h.recursiveLevels
      physicalTowers := h.physicalTowers
      closedTowers := h.closedTowers }

theorem dense_statistics_package : DenseStatisticsSpecification.{u,v,w} :=
  dense_statistics_specification_iff.mpr quotient_statistics_package

end ReducibleFlow.Statement
