module
public import PaperWholeSpaceRegisterRoot
public import PaperRegistrationEntry

@[expose] public section

set_option maxRecDepth 2048

/-! D4 / LEX:extra:registration. The certificate reply selects the checked
cell or done branch. The read leaves the bank records untouched. -/
namespace DynamicLexBFS.PaperWholeSpaceRegister
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperBankProgram
open PaperWholeSpaceDoneInventory

theorem branch_footprint {width : Nat} (bits tip v : Nat) (state : LeafMachine.State Nat)
    (records : Records) (cursors : Cursors) (vertices order : List Nat) (cells : Nat → List Nat)
    (valid : IndexedRefinement.Valid state.base.partition cells order)
    (old : Footprint bits vertices order (records .certificate) state.base.partition)
    (done : OnlyDone bits (records .done))
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hd : PaperPositionWordModel.Rep bits (records .done) state.done)
    (hdc : PaperFringeMean.Closed bits state.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (htip : tip<2^bits)
    (registered : v ∈ vertices) (hv : PaperMemberWordModel.Vertex bits v)
    (hnext : state.base.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (positive : 0<state.base.nextSlot)
    (cellDomain : ∀ parent born slot,
      state.base.certificate.heap tip=some ⟨parent,born,.cell slot⟩ → 0<slot ∧ PaperMemberWordModel.Cell bits slot) :
    let found := state.base.certificate.heap tip
    let p := PaperRegistrationEntry.branch width bits state.base.certificate.next state.base.nextSlot tip v found
    let view := meaning p records cursors
    let machine := (PaperStoredRegistration.register state tip v).state
    (∃ live, Footprint bits vertices live (view.records .certificate) machine.base.partition) ∧
      OnlyDone bits (view.records .done) := by
  cases read : state.base.certificate.heap tip with
  | none =>
    simpa only [PaperRegistrationEntry.branch,PaperStoredRegistration.register,meaning,read] using
      (show (∃ live, Footprint bits vertices live (records .certificate) state.base.partition) ∧
        OnlyDone bits (records .done) from ⟨⟨order,old⟩,done⟩)
  | some node =>
    obtain ⟨parent,born,data⟩ := node
    cases data with
    | branch ev time left right =>
      simpa only [PaperRegistrationEntry.branch,PaperStoredRegistration.register,meaning,read] using
        (show (∃ live, Footprint bits vertices live (records .certificate) state.base.partition) ∧
          OnlyDone bits (records .done) from ⟨⟨order,old⟩,done⟩)
    | done w time =>
      have bound := hc.certificate tip _ htip read
      have out := root_footprint (width:=width) bits tip w time v state records cursors vertices order cells
        valid old done hm hc hd hdc hw size htip registered hv bound.2.2.2.1 bound.2.2.2.2.1 hnext hslot positive
      have source := congrArg Prod.fst (PaperRegistrationProgram.root_refines state tip w time v).1
      dsimp only at out
      rw [source] at out
      simp only [PaperRegistrationEntry.branch,PaperStoredRegistration.register,read]
      exact ⟨⟨PaperRegistrationPartition.orderAfter order state.base.nextSlot (cells state.base.nextSlot),out.1⟩,out.2⟩
    | cell slot =>
      have domain := cellDomain parent born slot read
      have out := part (width:=width) bits slot v vertices order (records .certificate) state.base.partition
        (cursors .certificate) cells valid old registered (by omega) size domain.2 hv domain.1
      rw [(PaperRegistrationProgram.partition_refines state.base.partition slot v).1] at out
      dsimp only
      simp only [read,PaperRegistrationEntry.branch,meaning_bind,meaning_lift,meaning,PaperBankProgram.put,
        ite_true,show Bank.done ≠ .certificate by decide,ite_false,PaperStoredRegistration.register]
      exact ⟨⟨_,out⟩,done⟩

theorem fresh_footprint {width : Nat} (bits tip v : Nat) (state : LeafMachine.State Nat)
    (records : Records) (cursors : Cursors) (vertices order : List Nat) (cells : Nat → List Nat)
    (valid : IndexedRefinement.Valid state.base.partition cells order)
    (old : Footprint bits vertices order (records .certificate) state.base.partition)
    (done : OnlyDone bits (records .done))
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hd : PaperPositionWordModel.Rep bits (records .done) state.done)
    (hdc : PaperFringeMean.Closed bits state.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (htip : tip<2^bits)
    (registered : v ∈ vertices) (hv : PaperMemberWordModel.Vertex bits v)
    (hnext : state.base.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (positive : 0<state.base.nextSlot)
    (cellDomain : ∀ parent born slot,
      state.base.certificate.heap tip=some ⟨parent,born,.cell slot⟩ → 0<slot ∧ PaperMemberWordModel.Cell bits slot) :
    let p := PaperRegistrationEntry.fresh width bits state.base.certificate.next state.base.nextSlot tip v
    let view := meaning p records cursors
    let machine := (PaperStoredRegistration.register state tip v).state
    (∃ live, Footprint bits vertices live (view.records .certificate) machine.base.partition) ∧
      OnlyDone bits (view.records .done) := by
  let nc := put cursors .certificate (PaperCertificateWord.advance 7 (cursors .certificate) (records .certificate).length)
  have reply := PaperCertificateWord.read_meaning (width:=width) bits tip (records .certificate)
    state.base.certificate.heap (cursors .certificate) hm.certificate (by omega) (by omega) htip
  have out := branch_footprint (width:=width) bits tip v state records nc vertices order cells valid old done hm hc hd hdc
    hw size htip registered hv hnext hslot positive cellDomain
  simpa only [PaperRegistrationEntry.fresh,meaning,reply,put_same,nc] using out

end DynamicLexBFS.PaperWholeSpaceRegister
