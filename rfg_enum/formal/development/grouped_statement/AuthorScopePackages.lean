module
public import AuthorScopeModels
public import CoordinateStatisticsPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u v w

theorem author_statistics_scope_iff :
    CoordinateStatisticsSpecification.{u,v,w} ↔
      RecurrenceElectionSpecification ∧ LegacyDPStatisticsSpecification.{u,v,w} := by
  constructor
  · intro h
    constructor
    · exact {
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
      }
    · exact {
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
  · rintro ⟨principal, support⟩
    exact {
      normalForm := principal.normalForm
      someComponents := principal.someComponents
      everyComponents := principal.everyComponents
      moments := principal.moments
      labeledElections := principal.labeledElections
      massRecurrence := principal.massRecurrence
      massEvaluation := principal.massEvaluation
      twoProtectedRoots := principal.twoProtectedRoots
      gamma := principal.gamma
      determinant := principal.determinant
      someProducer := principal.someProducer
      everyProducer := principal.everyProducer
      core := support.core
      levels := support.levels
      dagTables := support.dagTables
      flatMaster := support.flatMaster
      refinedLifts := support.refinedLifts
      focusOrbits := support.focusOrbits
      layerSieve := support.layerSieve
      plainTransfer := support.plainTransfer
      refinedTransfer := support.refinedTransfer
      recursiveLevels := support.recursiveLevels
      physicalTowers := support.physicalTowers
      closedTowers := support.closedTowers
    }

theorem recurrence_election_package : RecurrenceElectionSpecification :=
  (author_statistics_scope_iff.{0,0,0}.mp coordinate_statistics_package.{0,0,0}).1

theorem legacy_dp_statistics_package : LegacyDPStatisticsSpecification.{u,v,w} :=
  (author_statistics_scope_iff.mp coordinate_statistics_package).2

end ReducibleFlow.Statement
