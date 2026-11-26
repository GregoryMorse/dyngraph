module
public import UnifiedElectionModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Exact reconstruction, not just agreement on enumerated terms. -/
theorem unified_election_producer_specification_iff :
    UnifiedElectionProducerSpecification ↔
      CompiledSomeElectionSpecification ∧ BareEveryElectionSpecification := by
  constructor
  · intro h
    constructor
    · exact ⟨h.gamma, h.primitive .some, h.ordinary, h.fixed .some, h.classes .some⟩
    · exact ⟨h.integral, h.primitive .every, h.ordinary, h.fixed .every, h.classes .every⟩
  · rintro ⟨some, every⟩
    refine ⟨some.gamma, every.integral, ?_, some.ordinary, ?_, ?_⟩
    · intro mode
      cases mode with
      | some => exact some.primitive
      | every => exact every.primitive
    · intro mode
      cases mode with
      | some => exact some.fixed
      | every => exact every.fixed
    · intro mode
      cases mode with
      | some => exact some.classes
      | every => exact every.classes

theorem unified_election_producer_package : UnifiedElectionProducerSpecification :=
  unified_election_producer_specification_iff.mpr
    ⟨recurrence_core_package.someProducer, recurrence_core_package.everyProducer⟩

#print axioms unified_election_producer_specification_iff
#print axioms unified_election_producer_package

end ReducibleFlow.Statement
