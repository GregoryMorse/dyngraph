module
public import FactoredStatisticsModels
public import FactoredLayerPackages
public import ScalarStatisticsPackages

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

theorem factored_statistics_specification_iff : FactoredStatisticsSpecification.{u,v,w} ↔
    ScalarStatisticsSpecification.{u,v,w} := by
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
      layerSieve := factored_layer_specification_iff.mp h.layerSieve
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
      refinedLifts := h.refinedLifts
      focusOrbits := h.focusOrbits
      layerSieve := factored_layer_specification_iff.mpr h.layerSieve
      plainTransfer := h.plainTransfer
      refinedTransfer := h.refinedTransfer
      recursiveLevels := h.recursiveLevels
      physicalTowers := h.physicalTowers
      closedTowers := h.closedTowers }

theorem factored_statistics_package : FactoredStatisticsSpecification.{u,v,w} :=
  factored_statistics_specification_iff.mpr scalar_statistics_package

end ReducibleFlow.Statement
