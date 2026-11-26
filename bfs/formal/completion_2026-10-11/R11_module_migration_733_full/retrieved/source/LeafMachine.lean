module
public import LeafMaintenance
public import StoredMachine

@[expose] public section


/-! The continuation state now retains completed-vertex leaf handles as
well as the partition/cell map. Recording and lookup use actual indices;
the computed advance projects exactly to StoredMachine.advance. -/
namespace DynamicLexBFS.LeafMachine
open History CertificateHeap
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : CertificateMachine.State α
  visited : α → Bool
  done : CertificateLeafMap.Map α

def project (state : State α) : StoredMachine.State α := ⟨state.base,state.visited⟩

def Model (state : State α) (seen : List α) (h : Tree α) : Prop :=
  IndexedMachine.Model (StoredMachine.project (project state)) seen h ∧
    ∃ cells order shape, CertificateMachine.Model state.base cells order shape ∧
      Equiv (interpret cells shape) h ∧ CertificateLeafMap.Rep state.done shape

omit [DecidableEq α] in
theorem model_project (state : State α) (seen : List α) (h : Tree α) (hm : Model state seen h) :
    StoredMachine.Model (project state) seen h := by
  obtain ⟨cells,order,shape,hbase,he,_⟩ := hm.2
  exact ⟨hm.1,⟨cells,order,shape,hbase,he⟩⟩

def advance (succ : α → List α) (state : State α) (source : Nat) (v : α) (time : Nat) : State α × Nat :=
  let popped := CertificateMachinePop.pop state.base source v time
  let indexed := LeafMaintenance.recordDone state.base popped.1 state.done source v
  let refined := CertificateSweep.refine popped.1 (succ v) v time
  (⟨refined.1,IndexedReach.mark state.visited v,indexed.1⟩,popped.2+refined.2+2+indexed.2)

theorem advance_projection (succ : α → List α) (state : State α) (source : Nat) (v : α) (time : Nat) :
    project (advance succ state source v time).1 = (StoredMachine.advance succ (project state) source v time).1 ∧
      (advance succ state source v time).2 = (StoredMachine.advance succ (project state) source v time).2+5 := by
  exact ⟨rfl,rfl⟩

theorem advance_correct_cost (E : α → α → Bool) (succ : α → List α) (state : State α)
    (seen : List α) (h : Tree α) (source : Nat) (v : α) (time : Nat)
    (hm : Model state seen h) (hp : (IndexedFront.peek state.base.partition).1 = some (source,v))
    (ha : ∀ w, w ∈ succ v ↔ E v w = true) (hn : (succ v).Nodup) :
    Model (advance succ state source v time).1 (seen ++ [v]) (History.step E v time h) ∧
    Partition.Front v (fringe h) ∧ (advance succ state source v time).2 ≤ 50 * (succ v).length + 37 := by
  have hcore := StoredMachine.advance_correct_cost E succ (project state) seen h source v time
    (model_project state seen h hm) hp ha hn
  obtain ⟨cells,order,shape,hbase,he,hd⟩ := hm.2
  obtain ⟨cs,vs,horder,hcell⟩ := IndexedFront.peek_some state.base.partition cells order source v hbase.partition hp
  obtain ⟨_,ctx,_,_,hpop,hpopHistory,_⟩ := CertificateMachinePop.pop_correct_cost
    state.base cells source cs shape v vs time (horder ▸ hbase) hcell
  have hdone := LeafMaintenance.record_done_correct_cost state.base cells source cs shape state.done v vs time
    (horder ▸ hbase) hd hcell _ _ _ hpop
  obtain ⟨newOrder,newShape,hnew,hnewHistory,_⟩ := CertificateSweep.refine_correct_cost
    (CertificateMachinePop.pop state.base source v time).1 (IndexedOwners.eraseMembers cells source v)
    (IndexedFront.afterOrder source cs vs) _ (succ v) v time (E v) hpop ha hn
  have hdoneNew := LeafMaintenance.refine_preserves (CertificateMachinePop.pop state.base source v time).1
    _ _ _ _ (succ v) v time (E v) hpop hdone.1 ha hn _ newOrder newShape hnew
  rw [hpopHistory] at hnewHistory
  have hstep := History.refine_equiv v time (E v) (History.pop_equiv v time he)
  refine ⟨⟨?_,⟨_,newOrder,newShape,hnew,hnewHistory.trans hstep,hdoneNew⟩⟩,hcore.2.1,?_⟩
  · change IndexedMachine.Model (StoredMachine.project (project (advance succ state source v time).1)) _ _
    rw [(advance_projection succ state source v time).1]
    exact hcore.1.1
  · rw [(advance_projection succ state source v time).2]
    omega

end DynamicLexBFS.LeafMachine
