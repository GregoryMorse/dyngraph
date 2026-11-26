module
public import CertificateMachinePop
public import IndexedMachine

@[expose] public section


/-! One advancing pivot really records its pop and every hit event.
The same computed state refines the earlier indexed partition advance;
its persistent certificate is proved equivalent to the history step. -/
namespace DynamicLexBFS.CertificateAdvance
open History CertificateHeap CertificateMachine
variable {α : Type} [DecidableEq α]

def advance (state : State α) (source : Nat) (v : α) (time : Nat) (neighbors : List α) : State α × Nat :=
  let popped := CertificateMachinePop.pop state source v time
  let refined := CertificateSweep.refine popped.1 neighbors v time
  (refined.1,popped.2+refined.2)

theorem partition_projection (state : State α) (source : Nat) (v : α) (time : Nat) (neighbors : List α) :
    (advance state source v time neighbors).1.partition =
      (NeighborSweep.refine (IndexedFront.pop state.partition).2.1 neighbors state.nextSlot).1 := by
  exact CertificateSweep.refine_partition (CertificateMachinePop.pop state source v time).1 neighbors v time

theorem next_projection (state : State α) (source : Nat) (v : α) (time : Nat) (neighbors : List α) :
    (advance state source v time neighbors).1.nextSlot =
      (NeighborSweep.refine (IndexedFront.pop state.partition).2.1 neighbors state.nextSlot).2.1 := by
  change (CertificateSweep.loop (NeighborGroups.groups (IndexedFront.pop state.partition).2.1.members.owner neighbors)
    v time (CertificateMachinePop.pop state source v time).1).1.nextSlot =
    (NeighborSweep.loop (NeighborGroups.groups (IndexedFront.pop state.partition).2.1.members.owner neighbors)
      state.nextSlot (IndexedFront.pop state.partition).2.1).2.1
  rw [CertificateSweep.loop_next,NeighborSweep.loop_next]
  rfl

theorem advance_correct_cost (E : α → α → Bool) (state : State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (source : Nat) (v : α) (time : Nat) (neighbors : List α)
    (hm : Model state cells order shape)
    (hp : (IndexedFront.peek state.partition).1 = some (source,v))
    (ha : ∀ w, w ∈ neighbors ↔ E v w = true) (hn : neighbors.Nodup) :
    ∃ newCells newOrder newShape,
      Model (advance state source v time neighbors).1 newCells newOrder newShape ∧
      Equiv (interpret newCells newShape) (History.step E v time (interpret cells shape)) ∧
      (advance state source v time neighbors).2 ≤ 50 * neighbors.length + 30 := by
  obtain ⟨cs,vs,horder,hcell⟩ := IndexedFront.peek_some state.partition cells order source v hm.partition hp
  obtain ⟨_,ctx,_,hshape,hpop,hpopHistory,hpopCost⟩ :=
    CertificateMachinePop.pop_correct_cost state cells source cs shape v vs time (horder ▸ hm) hcell
  obtain ⟨newOrder,newShape,hnew,hnewHistory,hnewCost⟩ := CertificateSweep.refine_correct_cost
    (CertificateMachinePop.pop state source v time).1 (IndexedOwners.eraseMembers cells source v)
    (IndexedFront.afterOrder source cs vs) _ neighbors v time (E v) hpop ha hn
  rw [hpopHistory] at hnewHistory
  refine ⟨_,newOrder,newShape,hnew,hnewHistory,?_⟩
  change (CertificateMachinePop.pop state source v time).2 +
    (CertificateSweep.refine (CertificateMachinePop.pop state source v time).1 neighbors v time).2 ≤ _
  omega

end DynamicLexBFS.CertificateAdvance
