module
public import InitialSearch

@[expose] public section

/-! An executable interface takes a proof that the stored certificate is
valid, without a runtime ghost shape. The actual fields and every selected
charge are definitionally the same as the proved stored update. -/
namespace DynamicLexBFS.StoredExecutable
open History CertificateHeap
variable {α : Type} [DecidableEq α]

def Supported (state : CertificateMachine.State α) : Prop :=
  ∃ shape, CertificateRecord.Valid state.certificate shape ∧ CertificateFootprint.Exact state.certificate shape

def forest (state : CertificateMachine.State α) (T : Nat) (hs : Supported state) : MemoWalk.Forest where
  parent := fun i => ((state.certificate.heap i).map Node.parent).getD 0
  height := id
  later := fun i => (state.certificate.heap i).any (fun node => decide (T < node.born))
  decreases := by
    obtain ⟨shape,hv,he⟩ := hs
    intro i hi
    cases hn : state.certificate.heap i with
    | none => simp [hn] at hi
    | some node =>
      simpa [hn] using CertificateFootprint.stored_parent_before state.certificate shape hv he i node hn

omit [DecidableEq α] in
theorem forest_eq (state : CertificateMachine.State α) (shape : Shape α) (T : Nat)
    (hv : CertificateRecord.Valid state.certificate shape) (he : CertificateFootprint.Exact state.certificate shape)
    (hs : Supported state) : forest state T hs = StoredCertificateWalk.forest state.certificate shape T hv he := by
  rfl

def reconstruct (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : Supported state) (input : List α) : FringeProgram.Result α :=
  let prepared := LeafInput.prepare state done input
  let out := FringeProgram.reconstruct (forest state T hs) prepared.1
  ⟨out.cells,prepared.2+out.charge⟩

def prepare (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : Supported state) (input : List α) : CutPending.Output α :=
  let found := reconstruct state done T hs input
  let drained := IndexedDrain.drain input state.partition
  let collected := CutCollect.execute found.cells (CollapseView.ofMachine state done)
  ⟨collected.state,drained.1,collected.rows,found.charge+drained.2+collected.charge+4⟩

def correct (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : Supported state) (input : List α) (ins : Bool) (pivot y : α) : CutPartition.Output α :=
  let prepared := prepare state done T hs input
  let rebuilt := BoundarySeed.rebuild prepared.view prepared.partition prepared.rows ins pivot y T
  ⟨rebuilt.state,rebuilt.done,prepared.charge+rebuilt.charge+3⟩

def update (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (T : Nat) (hs : Supported state) (input : List α)
    (ins : Bool) (pivot y r : α) (position : α → Option Nat) (succ pred : α → List α)
    (fuel : Nat) : LeafCompletion.Result α :=
  let repaired := correct state done T hs input ins pivot y
  let continued := LeafCompletion.finish succ pred r fuel (T+1) (StoredUpdate.start repaired position T)
  ⟨continued.suffix,continued.state,repaired.charge+continued.charge+3⟩

theorem update_eq (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (hs : Supported state) (input : List α)
    (ins : Bool) (pivot y r : α) (position : α → Option Nat) (succ pred : α → List α) (fuel : Nat) :
    update state done T hs input ins pivot y r position succ pred fuel =
      StoredUpdate.update state done shape T hv he input ins pivot y r position succ pred fuel := by
  rfl

theorem search_supported (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Completion.Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) : Supported (InitialSearch.search succ pred r V).state.base := by
  obtain ⟨cells,order,shape,hm,_,_,_⟩ :=
    (InitialSearch.search_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn).2.2.2.1
  exact ⟨shape,hm.certificate,hm.footprint⟩

end DynamicLexBFS.StoredExecutable
