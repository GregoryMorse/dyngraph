module
public import WordStatisticsModels
public import WordSomeElectionPackages
public import ImplementationBoundaryPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u v w

theorem word_statistics_specification_iff : WordStatisticsSpecification.{u,v,w} ↔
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
      someProducer := word_some_election_specification_iff.mp h.someProducer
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
      physicalTowers := h.physicalTowers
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
      someProducer := word_some_election_specification_iff.mpr h.someProducer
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
      physicalTowers := h.physicalTowers
      closedTowers := h.closedTowers
    }

theorem word_statistics_package : WordStatisticsSpecification.{u,v,w} :=
  word_statistics_specification_iff.mpr mathematical_statistics_package

end ReducibleFlow.Statement
