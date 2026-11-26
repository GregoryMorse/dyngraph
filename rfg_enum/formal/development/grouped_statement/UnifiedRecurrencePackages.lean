module
public import UnifiedRecurrenceModels

@[expose] public section
namespace ReducibleFlow.Statement

/-- Both directions reconstruct every field; the reverse implication does
not appeal to the already proved original package. -/
theorem unified_recurrence_specification_iff :
    UnifiedRecurrenceSpecification ↔ RecurrenceCoreSpecification := by
  constructor
  · intro h
    obtain ⟨some, every⟩ := unified_election_producer_specification_iff.mp h.producers
    exact ⟨h.normalForm, h.someComponents, h.everyComponents, h.moments,
      h.labeledElections, h.massRecurrence, h.gamma,
      unified_gamma_determinant_specification_iff.mp h.determinant,
      some, every, h.massKernel, h.massCount, h.massUnit,
      h.terminalStructure, h.terminalFans, h.terminalCount,
      h.twoCount, h.twoAllLabels, h.twoSecondMoment, h.twoRootRecurrence⟩
  · intro h
    exact ⟨h.normalForm, h.someComponents, h.everyComponents, h.moments,
      h.labeledElections, h.massRecurrence, h.gamma,
      unified_gamma_determinant_specification_iff.mpr h.determinant,
      unified_election_producer_specification_iff.mpr ⟨h.someProducer, h.everyProducer⟩,
      h.massKernel, h.massCount, h.massUnit, h.terminalStructure, h.terminalFans,
      h.terminalCount, h.twoCount, h.twoAllLabels, h.twoSecondMoment, h.twoRootRecurrence⟩

theorem unified_recurrence_package : UnifiedRecurrenceSpecification :=
  unified_recurrence_specification_iff.mpr recurrence_core_package

theorem unified_recurrence_determines_ports (claims : UnifiedRecurrenceSpecification) :
    OrdinaryComponentPort cOrdinaryPrimitive ∧ EveryRootFractionPort bareEveryWordFraction ∧
    HeaderMassOutput groupedHeaderMass ∧ TwoRootMassOutput closedTwoHeaderMass ∧
    FanTotalOutput (@closedFanTotal) ∧ RetainedKernelOutput groupedMassKernel :=
  recurrence_core_determines_ports (unified_recurrence_specification_iff.mp claims)

#print axioms unified_recurrence_specification_iff
#print axioms unified_recurrence_package
#print axioms unified_recurrence_determines_ports

end ReducibleFlow.Statement
