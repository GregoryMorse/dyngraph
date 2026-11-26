module
public import RecurrenceCorePackages

/-! Composition of the two explicit support boundaries. Every field of
the complete original statistics contract is reconstructed, at all of its
original universe levels. This is not a whole-paper registry acceptance. -/
@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

theorem complete_core_scope_iff : CoordinateStatisticsSpecification.{u,v,w} ↔
    (RecurrenceCoreSpecification ∧ RecurrenceFuelLaws) ∧
      LegacyDPStatisticsSpecification.{u,v,w} := by
  rw [author_statistics_scope_iff, recurrence_core_scope_iff]

#print axioms complete_core_scope_iff
end ReducibleFlow.Statement
