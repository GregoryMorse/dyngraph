module
public import CertificateAdvance
public import IndexedCost

@[expose] public section


/-! Executable continuation state carries its persistent certificate and
cell map. Projection to the earlier indexed machine is proved by the
computed programs; correctness is not assumed as a structure field. -/
namespace DynamicLexBFS.StoredMachine
open History CertificateHeap
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : CertificateMachine.State α
  visited : α → Bool

def project (state : State α) : IndexedMachine.Machine α :=
  ⟨state.base.partition,state.visited,state.base.nextSlot⟩

def Model (state : State α) (seen : List α) (h : Tree α) : Prop :=
  IndexedMachine.Model (project state) seen h ∧
    ∃ cells order shape, CertificateMachine.Model state.base cells order shape ∧ Equiv (interpret cells shape) h

omit [DecidableEq α] in
theorem members_nodup (state : State α) (seen : List α) (h : Tree α) (hm : Model state seen h) :
    (vertices h).Nodup := by
  obtain ⟨_,_,_,hbase,he⟩ := hm.2
  exact he.vertices.nodup hbase.verticesUnique

def advance (succ : α → List α) (state : State α) (source : Nat) (v : α) (time : Nat) : State α × Nat :=
  let recorded := CertificateAdvance.advance state.base source v time (succ v)
  (⟨recorded.1,IndexedReach.mark state.visited v⟩,recorded.2+2)

theorem advance_projection (succ : α → List α) (state : State α) (source : Nat) (v : α) (time : Nat) :
    project (advance succ state source v time).1 = (IndexedMachine.advance succ (project state) v).1 := by
  change IndexedMachine.Machine.mk
    (CertificateAdvance.advance state.base source v time (succ v)).1.partition
    (IndexedReach.mark state.visited v)
    (CertificateAdvance.advance state.base source v time (succ v)).1.nextSlot = _
  rw [CertificateAdvance.partition_projection,CertificateAdvance.next_projection]
  rfl

theorem advance_correct_cost (E : α → α → Bool) (succ : α → List α) (state : State α)
    (seen : List α) (h : Tree α) (source : Nat) (v : α) (time : Nat)
    (hm : Model state seen h) (hp : (IndexedFront.peek state.base.partition).1 = some (source,v))
    (ha : ∀ w, w ∈ succ v ↔ E v w = true) (hn : (succ v).Nodup) :
    Model (advance succ state source v time).1 (seen ++ [v]) (History.step E v time h) ∧
    Partition.Front v (fringe h) ∧ (advance succ state source v time).2 ≤ 50 * (succ v).length + 32 := by
  obtain ⟨cells,order,shape,hbase,he⟩ := hm.2
  obtain ⟨newCells,newOrder,newShape,hnew,hrecord,hcost⟩ := CertificateAdvance.advance_correct_cost E
    state.base cells order shape source v time (succ v) hbase hp ha hn
  have hindexed := IndexedMachine.advance_correct_cost E succ (project state) seen h source v time hm.1
    (members_nodup state seen h hm) hp ha hn
  have hstep := History.refine_equiv v time (E v) (History.pop_equiv v time he)
  refine ⟨⟨?_,⟨newCells,newOrder,newShape,hnew,hrecord.trans hstep⟩⟩,hindexed.2.1,?_⟩
  · rw [advance_projection]
    exact hindexed.1
  · change (CertificateAdvance.advance state.base source v time (succ v)).2+2 ≤ _
    omega

end DynamicLexBFS.StoredMachine
