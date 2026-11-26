module
public import VerifierProjection
public import VerifierOrder

@[expose] public section

/-! The recomputation checker and the paper's three recoveries, linked by
the same acceptance predicate. This is the event-tree part of the pivot
certificate; supplied cached leaf/rest pointer maps are not input here.
The order is in F's valid-order domain, and charges use the stated
selected/structural operation model rather than physical hash latency. -/
namespace DynamicLexBFS.VerifierSuite
open History Completion
variable {α : Type} [DecidableEq α]

theorem results (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (candidate : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup) :
    ((NamedVerifier.check succ r V order candidate).1=true ↔
      Equiv candidate (run E 1 order (Size.initial r V))) ∧
    (NamedVerifier.check succ r V order candidate).2 ≤
      80*Size.arcs E V+115*V.length+8*TreeCompare.weight candidate+77 ∧
    ((NamedVerifier.check succ r V order candidate).1=true →
      ((VerifierOrder.recover candidate).1=order ∧
        (VerifierOrder.recover candidate).2 ≤ 5*Size.nodes candidate+2) ∧
      (∀ T, IndexedSplit.Cellwise (FringeOutput.query T candidate).1
        (fringe (run E 1 (order.take T) (Size.initial r V))) ∧
        (FringeOutput.query T candidate).2 ≤ 12*TreeCompare.weight candidate) ∧
      (ProjectionCost.Represents E r order (ProjectionProgram.project r candidate) ∧
        ProjectionProgram.charge (ProjectionProgram.run r candidate) ≤
          12*(V.length+Size.arcs E V)+20)) := by
  have hcheck := NamedVerifier.check_correct_cost E succ r V order candidate hr hn hc ho ha hs
  refine ⟨hcheck.1,hcheck.2,?_⟩
  intro hyes
  exact ⟨VerifierOrder.checked_recovery E succ r V order candidate hr hn hc ho ha hs hyes,
    fun T => VerifierProjection.checked_time E succ r V order candidate T hr hn hc ho ha hs hyes,
    VerifierProjection.checked_slices E succ r V order candidate hr hn hc ho ha hs hyes⟩

end DynamicLexBFS.VerifierSuite
