module
public import AddressedCertificateHeap
public import CertificateRecord

@[expose] public section


set_option autoImplicit false

/-! An operational certificate-leaf edit uses its physical handle and
the parent/birth fields of the physically read node. It reads no logical
counter or name association. State and charge project to the actual
certificate recording primitive. Scalar word bounds remain separate. -/
namespace DynamicLexBFS.AddressedLeafRecord
open CertificateHeap SparseNameBindings AddressedCertificateHeap
variable {α : Type}

def replaceData (heap : Heap α) (physical : Nat) (value : Data α) : Heap α × Nat :=
  match heap physical with
  | none => (heap,1)
  | some old => (CertificateHeap.write heap physical (some ⟨old.parent,old.born,value⟩),2)

def finishLeaf (heap : Heap α) (physical : Nat) (v : α) (time : Nat) : Heap α × Nat :=
  replaceData heap physical (.done v time)

theorem replace_projection (names slots : State) (live starts : List Nat)
    (hm : Model names live starts) (state : CertificateRecord.State α)
    (logical physical : Nat) (value : Data α) (hf : names.forward logical=some physical) :
    replaceData (image names slots state.heap) physical (encodeData names slots value)=
      (image names slots (CertificateRecord.replaceData state logical value).1.heap,
        (CertificateRecord.replaceData state logical value).2) := by
  have hp := lookup names slots live starts hm state.heap logical physical hf
  cases hr : state.heap logical with
  | none =>
    rw [hr,Option.map_none] at hp
    simp only [replaceData,hp,CertificateRecord.replaceData,hr]
  | some old =>
    rw [hr,Option.map_some] at hp
    simp only [replaceData,hp,CertificateRecord.replaceData,hr]
    apply Prod.ext
    · exact (write_simulation names slots live starts hm state.heap logical physical
        (some ⟨old.parent,old.born,value⟩) hf).symm
    · rfl

theorem finish_projection (names slots : State) (live starts : List Nat)
    (hm : Model names live starts) (state : CertificateRecord.State α)
    (logical physical : Nat) (v : α) (time : Nat) (hf : names.forward logical=some physical) :
    finishLeaf (image names slots state.heap) physical v time=
      (image names slots (CertificateRecord.finishLeaf state logical v time).1.heap,
        (CertificateRecord.finishLeaf state logical v time).2) := by
  exact replace_projection names slots live starts hm state logical physical (.done v time) hf

theorem finish_selected_charge (heap : Heap α) (physical : Nat) (v : α) (time : Nat) :
    (finishLeaf heap physical v time).2≤2 := by
  cases hr : heap physical <;> simp only [finishLeaf,replaceData,hr] <;> omega

end DynamicLexBFS.AddressedLeafRecord
