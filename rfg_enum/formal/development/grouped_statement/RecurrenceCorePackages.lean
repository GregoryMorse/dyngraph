module
public import RecurrenceCoreModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem recurrence_core_scope_iff : RecurrenceElectionSpecification ↔
    RecurrenceCoreSpecification ∧ RecurrenceFuelLaws := by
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
        gamma := h.gamma
        determinant := h.determinant
        someProducer := h.someProducer
        everyProducer := h.everyProducer
        massKernel := h.massEvaluation.kernel
        massCount := h.massEvaluation.count
        massUnit := h.massEvaluation.unit
        terminalStructure := h.twoProtectedRoots.terminal.structureAndCount
        terminalFans := h.twoProtectedRoots.terminal.fan
        terminalCount := h.twoProtectedRoots.terminal.total
        twoCount := h.twoProtectedRoots.count
        twoAllLabels := h.twoProtectedRoots.allLabels
        twoSecondMoment := h.twoProtectedRoots.secondMoment
        twoRootRecurrence := protected_package
      }
    · exact {
        massFuel := h.massEvaluation.fuel
        massNonnegative := h.massEvaluation.nonnegative
        terminalFuel := h.twoProtectedRoots.terminal.fuel
        protectedRootOnly := h.twoProtectedRoots.protectedRootOnly
        twoFuel := h.twoProtectedRoots.fuel
        twoNonnegative := h.twoProtectedRoots.nonnegative
      }
  · rintro ⟨p, s⟩
    exact {
      normalForm := p.normalForm
      someComponents := p.someComponents
      everyComponents := p.everyComponents
      moments := p.moments
      labeledElections := p.labeledElections
      massRecurrence := p.massRecurrence
      gamma := p.gamma
      determinant := p.determinant
      someProducer := p.someProducer
      everyProducer := p.everyProducer
      massEvaluation := ⟨p.massKernel, s.massFuel, p.massCount, s.massNonnegative, p.massUnit⟩
      twoProtectedRoots := {
        terminal := ⟨p.terminalStructure, p.terminalFans, s.terminalFuel, p.terminalCount⟩
        protectedRootOnly := s.protectedRootOnly
        fuel := s.twoFuel
        count := p.twoCount
        allLabels := p.twoAllLabels
        nonnegative := s.twoNonnegative
        secondMoment := p.twoSecondMoment
      }
    }

theorem recurrence_core_package : RecurrenceCoreSpecification :=
  (recurrence_core_scope_iff.mp recurrence_election_package).1

theorem recurrence_fuel_laws : RecurrenceFuelLaws :=
  (recurrence_core_scope_iff.mp recurrence_election_package).2

end ReducibleFlow.Statement
