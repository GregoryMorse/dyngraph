module
public import IndexedFocus
public import StoredMachine

@[expose] public section

namespace DynamicLexBFS.CertificateFocus
open History CertificateHeap CertificateMachine
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem interpret_equiv (old new : Nat → List α) (shape : Shape α)
    (hp : ∀ c, (new c).Perm (old c)) :
    Equiv (interpret new shape) (interpret old shape) := by
  induction shape with
  | cell _ c => exact Equiv.cell (hp c)
  | done _ v t => exact Equiv.done v t
  | branch _ _ _ _ _ ihl ihr => exact Equiv.branch ihl ihr

def focus (state : State α) (v : α) : Option Nat × State α × Nat :=
  let prepared := IndexedFocus.focus state.partition v
  (prepared.1,{ state with partition := prepared.2.1 },prepared.2.2+1)

theorem focus_correct_cost (state : State α) (cells : Nat → List α) (c : Nat)
    (cs : List Nat) (shape : Shape α) (v : α)
    (hm : Model state cells (c :: cs) shape) (hv : v ∈ cells c) :
    (focus state v).1 = some c ∧
      Model (focus state v).2.1 (IndexedFocus.afterCells cells c v) (c :: cs) shape ∧
      Equiv (interpret (IndexedFocus.afterCells cells c v) shape) (interpret cells shape) ∧
      IndexedFront.peek (focus state v).2.1.partition = (some (c,v),4) ∧
      (focus state v).2.2 = 19 := by
  have hp := IndexedFocus.focus_correct_cost state.partition cells c cs v hm.partition hv
  have he := interpret_equiv cells (IndexedFocus.afterCells cells c v) shape
    (IndexedFocus.after_cells_perm cells c v hv)
  have hnew : Model (focus state v).2.1 (IndexedFocus.afterCells cells c v) (c :: cs) shape := by
    refine ⟨hp.2.1,hm.certificate,hm.footprint,hm.cellMap,hm.slotsUnique,
      he.vertices.symm.nodup hm.verticesUnique,hm.positive,hm.slotBound,hm.active⟩
  refine ⟨hp.1,hnew,he,hp.2.2.1,?_⟩
  change (IndexedFocus.focus state.partition v).2.2+1 = 19
  rw [hp.2.2.2]

end DynamicLexBFS.CertificateFocus
