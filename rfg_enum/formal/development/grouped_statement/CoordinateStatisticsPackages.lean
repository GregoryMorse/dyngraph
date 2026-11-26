module
public import CoordinateStatisticsModels
public import CoordinateTowerPopulationPackages
public import ImplementationBoundaryPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u v w

theorem coordinate_statistics_specification_iff : CoordinateStatisticsSpecification.{u,v,w} ↔
    MathematicalStatisticsSpecification.{u,v,w} := by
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
      refinedTransfer := h.refinedTransfer
      recursiveLevels := h.recursiveLevels
      physicalTowers := coordinate_tower_population_specification_iff.mp h.physicalTowers
      closedTowers := h.closedTowers
    }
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
      refinedTransfer := h.refinedTransfer
      recursiveLevels := h.recursiveLevels
      physicalTowers := coordinate_tower_population_specification_iff.mpr h.physicalTowers
      closedTowers := h.closedTowers
    }

theorem coordinate_statistics_package : CoordinateStatisticsSpecification.{u,v,w} :=
  coordinate_statistics_specification_iff.mpr mathematical_statistics_package

end ReducibleFlow.Statement
