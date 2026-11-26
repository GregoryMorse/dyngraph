module
public import GroupedKernelPort

/-! The principal recurrence package already fixes every numerical port.
These exact implication/equivalence proofs avoid repeating six predicate
wrappers and twelve satisfaction/uniqueness statements in the Challenge.
Every wrapper and uniqueness proof remains in the fully audited support. -/
@[expose] public section
namespace ReducibleFlow.Statement

theorem recurrence_core_determines_ports (claims : RecurrenceCoreSpecification) :
    OrdinaryComponentPort cOrdinaryPrimitive ∧ EveryRootFractionPort bareEveryWordFraction ∧
    HeaderMassOutput groupedHeaderMass ∧ TwoRootMassOutput closedTwoHeaderMass ∧
    FanTotalOutput (@closedFanTotal) ∧ RetainedKernelOutput groupedMassKernel := by
  refine ⟨claims.someProducer.ordinary, ?_, claims.massCount, claims.twoCount,
    claims.terminalCount, claims.massKernel.exact⟩
  intro word
  exact ⟨claims.everyProducer.primitive word, claims.everyProducer.integral word⟩

theorem recurrence_core_port_constraints_iff : RecurrenceCoreSpecification ↔
    RecurrenceCoreSpecification ∧ OrdinaryComponentPort cOrdinaryPrimitive ∧
    EveryRootFractionPort bareEveryWordFraction ∧ HeaderMassOutput groupedHeaderMass ∧
    TwoRootMassOutput closedTwoHeaderMass ∧ FanTotalOutput (@closedFanTotal) ∧
    RetainedKernelOutput groupedMassKernel := by
  exact ⟨fun claims => ⟨claims, recurrence_core_determines_ports claims⟩, And.left⟩

end ReducibleFlow.Statement
