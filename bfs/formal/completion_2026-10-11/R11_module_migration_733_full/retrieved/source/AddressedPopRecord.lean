module
public import AddressedForkProgram
public import AddressedLeafRecord
public import CertificatePop

@[expose] public section


set_option autoImplicit false

/-! Both branches of the actual pop recording operation use physical
addresses. The singleton branch completes its leaf; the other allocates
two children through the verified pool. The annotation follows the same
branch and simulates the stored certificate operation, with its data. -/
namespace DynamicLexBFS.AddressedPopRecord
open CertificateHeap SparseNameBindings AddressedCertificateHeap
variable {α : Type}

def afterNames (names : State) (empty : Bool) : State :=
  if empty then names else (reserve (reserve names).1).1

def record (pool : SparseIntervalPool.State) (heap : Heap α) (target source : Nat)
    (vertex : α) (time : Nat) (empty : Bool) : (SparseIntervalPool.State × Heap α) × Nat :=
  if empty then
    let out := AddressedLeafRecord.finishLeaf heap target vertex time
    ((pool,out.1),out.2+1)
  else
    let out := AddressedForkProgram.fork pool heap target (.pop vertex) time
      (.done vertex time) (.cell source)
    (out.1,out.2+1)

theorem projection (names slots : State) (live starts : List Nat)
    (hm : Model names live starts) (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (hc : names.next=state.next) (logical physical source : Nat) (old : Node α)
    (hf : names.forward logical=some physical) (hr : state.heap logical=some old)
    (vertex : α) (time : Nat) (empty : Bool) :
    (record names.pool (image names slots state.heap) physical
      (SparseNameResolve.resolve slots source) vertex time empty).1=
      ((afterNames names empty).pool,image (afterNames names empty) slots
        (CertificatePop.record state logical source vertex time empty).1.heap) := by
  cases empty with
  | false =>
    exact AddressedForkProgram.projection names slots live starts hm state shape hv he hc
      logical physical old hf hr (.pop vertex) time (.done vertex time) (.cell source)
  | true =>
    change (names.pool,(AddressedLeafRecord.finishLeaf (image names slots state.heap)
      physical vertex time).1)=
      (names.pool,image names slots (CertificateRecord.finishLeaf state logical vertex time).1.heap)
    apply Prod.ext
    · rfl
    · exact congrArg Prod.fst (AddressedLeafRecord.finish_projection names slots live starts hm
        state logical physical vertex time hf)

theorem selected_charge (pool : SparseIntervalPool.State) (heap : Heap α) (target source : Nat)
    (vertex : α) (time : Nat) (empty : Bool) :
    (record pool heap target source vertex time empty).2≤44 := by
  cases empty with
  | false =>
    have hc := AddressedForkProgram.selected_charge pool heap target (.pop vertex) time
      (.done vertex time) (.cell source)
    change (AddressedForkProgram.fork pool heap target (.pop vertex) time
      (.done vertex time) (.cell source)).2+1≤44
    omega
  | true =>
    have hc := AddressedLeafRecord.finish_selected_charge heap target vertex time
    change (AddressedLeafRecord.finishLeaf heap target vertex time).2+1≤44
    omega

theorem annotation_model (names : State) (live starts : List Nat)
    (hm : Model names live starts) (empty : Bool) :
    ∃ nextLive nextStarts,Model (afterNames names empty) nextLive nextStarts := by
  cases empty with
  | true => exact ⟨live,starts,hm⟩
  | false =>
    obtain ⟨firstStarts,hmfirst⟩ := reserve_model names live starts hm
    obtain ⟨secondStarts,hmsecond⟩ := reserve_model (reserve names).1
      ((reserve names).2::live) firstStarts hmfirst
    exact ⟨(reserve (reserve names).1).2::(reserve names).2::live,secondStarts,hmsecond⟩

end DynamicLexBFS.AddressedPopRecord
