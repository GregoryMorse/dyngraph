module
public import PaperRecordingWordSearch
public import PaperRecordingRecord

@[expose] public section

namespace DynamicLexBFS.PaperExtractionWordDomain
open History CertificateHeap

def Cells (bits : Nat) (heap : Heap Nat) : Prop :=
  ∀ i parent born cell,heap i=some ⟨parent,born,.cell cell⟩ → PaperMemberWordModel.Cell bits cell

theorem stored_cell_slot (heap : Heap Nat) (shape : Shape Nat) (parent born i p b cell : Nat)
    (hr : Rep heap parent born shape) (hi : i∈handles shape) (he : heap i=some ⟨p,b,.cell cell⟩) : cell∈slots shape := by
  induction shape generalizing parent born with
  | cell node slot =>
    have hid : i=node := List.mem_singleton.mp hi
    subst i
    have hn : (⟨parent,born,.cell slot⟩ : Node Nat)=⟨p,b,.cell cell⟩ := Option.some.inj (hr.symm.trans he)
    have hs : slot=cell := by cases hn;rfl
    simp only [slots,List.mem_singleton]
    exact hs.symm
  | done node v time =>
    have hid : i=node := List.mem_singleton.mp hi
    subst i
    have hn : (⟨parent,born,.done v time⟩ : Node Nat)=⟨p,b,.cell cell⟩ := Option.some.inj (hr.symm.trans he)
    cases hn
  | branch node kind time left right ihl ihr =>
    have hm : i=node ∨ i∈handles left ∨ i∈handles right := by
      simpa only [handles,List.mem_cons,List.mem_append] using hi
    rcases hm with h | h | h
    · subst i
      have hn : (⟨parent,born,.branch kind time (root left) (root right)⟩ : Node Nat)=⟨p,b,.cell cell⟩ :=
        Option.some.inj (hr.1.symm.trans he)
      cases hn
    · exact List.mem_append_left _ (ihl node time hr.2.1 h)
    · exact List.mem_append_right _ (ihr node time hr.2.2 h)

theorem model_cells (bits : Nat) (state : CertificateMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (hm : CertificateMachine.Model state cells order shape)
    (hc : PaperMachineWord.Closed bits state) : Cells bits state.certificate.heap := by
  intro i parent born cell he
  have hi : i∈handles shape := (hm.footprint i).mp (by rw [he];rfl)
  have hs := stored_cell_slot state.certificate.heap shape 0 0 i parent born cell hm.certificate.stored hi he
  exact PaperMachineWordLoop.cell_mono bits cell state.nextSlot (Nat.le_of_lt (hm.slotBound cell hs)) hc.slot

theorem stored_model_cells (bits : Nat) (state : StoredMachine.State Nat) (seen : List Nat) (h : Tree Nat)
    (hm : StoredMachine.Model state seen h) (hc : PaperMachineWord.Closed bits state.base) : Cells bits state.base.certificate.heap := by
  obtain ⟨cells,order,shape,hbase,_⟩ := hm.2
  exact model_cells bits state.base cells order shape hbase hc

end DynamicLexBFS.PaperExtractionWordDomain
