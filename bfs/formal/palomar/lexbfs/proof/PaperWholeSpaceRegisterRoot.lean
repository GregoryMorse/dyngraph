module
public import PaperWholeSpaceRegisterPart
public import PaperRegistrationRoot
public import PaperWholeSpaceSplitMember
public import PaperWholeSpaceDoneInventory

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

/-! D4 / LEX:extra:registration. If the registered vertex is attached
at the done tip, the actual node fork and map installs preserve the
certificate partition footprint. The done-map write has a separate bank. -/
namespace DynamicLexBFS.PaperWholeSpaceRegister
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperBankProgram
open PaperIndexedWordFrame PaperWholeSpaceFieldSupport PaperWholeSpaceDoneInventory

theorem root_footprint {width : Nat} (bits tip w time v : Nat) (state : LeafMachine.State Nat)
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
    (hwv : w<2^bits) (htime : time<2^bits) (hnext : state.base.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) (positive : 0<state.base.nextSlot) :
    let p := PaperRegistrationRoot.program width bits state.base.certificate.next state.base.nextSlot tip w time v
    let final := (PaperRegistrationProgram.atRoot state tip w time v).value.1
    let view := meaning p records cursors
    Footprint bits vertices (PaperRegistrationPartition.orderAfter order state.base.nextSlot (cells state.base.nextSlot))
      (view.records .certificate) final.base.partition ∧ OnlyDone bits (view.records .done) := by
  let slot := state.base.nextSlot
  let next := state.base.certificate.next
  let a := PaperRequestProgram.meaning (PaperRegistrationPart.program width bits slot v)
    (cursors .certificate) (records .certificate)
  let b := PaperRequestProgram.meaning (PaperCertificateWord.fork width bits next tip .root 0 (.done w time) (.cell slot))
    a.cursor a.records
  let d := PaperRequestProgram.meaning (PaperCellMapWord.write width bits slot (some (next+1))) b.cursor b.records
  let e := PaperRequestProgram.meaning (PaperRegistrationRoot.doneWrite width bits w next) (cursors .done) (records .done)
  let grow := PaperRegistrationProgram.partition state.base.partition slot v
  let live := PaperRegistrationPartition.orderAfter order slot (cells slot)
  have bound := PaperMemberWordModel.cell_bound bits slot hc.slot
  have partPost := PaperRegistrationPart.correct (width:=width) bits slot v (records .certificate) state.base.partition
    (cursors .certificate) hm.partition hc.partition hc.cells (by omega) size hc.slot hv
  have partFoot := part (width:=width) bits slot v vertices order (records .certificate) state.base.partition
    (cursors .certificate) cells valid old registered (by omega) size hc.slot hv positive
  have middle := PaperMachineWord.part_model bits (records .certificate) state.base a grow.value hm hc size
    partPost.represented partPost.closed partPost.cells partPost.frame
  have node := PaperCertificateWord.fork_correct (width:=width) bits tip .root 0 (.done w time) (.cell slot)
    a.records state.base.certificate a.cursor middle.1.certificate middle.2.certificate (by omega) (by omega)
    htip hnext (Nat.two_pow_pos bits) True.intro ⟨hwv,htime⟩ bound
  have value : ∀ n,some (next+1) = some n → n<2^bits := by
    intro n eq
    cases eq
    change state.base.certificate.next+1<2^bits
    omega
  have retained : Keeps (OffFields bits) a.records d.records :=
    keeps_trans _ a.records b.records d.records (node_off_fields bits a.records b.records node.frame)
      (write_map_off_fields bits slot (some (next+1)) b.records b.cursor (by omega) size bound value)
  have fields := keep_off_fields bits a.records d.records partFoot.fields retained
  have members := PaperWholeSpaceMemberInventory.frame_canonical bits vertices a.records d.records
    (by rintro q ⟨back,address,h,rfl⟩; exact retained _ (PaperWholeSpaceSplitMember.member_off_fields bits size back address h))
    partFoot.members
  have scratch := PaperWholeSpaceScratch.transport bits a.records d.records partFoot.scratch
    (fun q h => retained q (PaperWholeSpaceScratch.off_fields bits q size h))
  have owned := PaperWholeSpaceOuterCallers.support_frame bits (0 :: live) a.records d.records
    partFoot.ownership.supported (outer_of_off_fields bits a.records d.records size retained)
  have post := PaperRegistrationRoot.correct (width:=width) bits tip w time v state records cursors hm hc hd hdc
    hw size htip hv hwv htime hnext hslot
  let view := meaning (PaperRegistrationRoot.program width bits next slot tip w time v) records cursors
  have stores : view.records .certificate=d.records ∧ view.records .done=e.records := by
    simp only [view,PaperRegistrationRoot.program,meaning_bind,meaning_lift,meaning,put,ite_true,
      show Bank.certificate ≠ .done by decide,show Bank.done ≠ .certificate by decide,ite_false] <;> exact ⟨rfl,rfl⟩
  have doneKeys : OnlyDone bits e.records :=
    write_only (width:=width) bits w next (records .done) (cursors .done) (by omega) hwv done
  change Footprint bits vertices live (view.records .certificate) grow.value ∧ OnlyDone bits (view.records .done)
  refine ⟨⟨⟨post.represented.partition,post.closed.partition,post.closed.cells,partFoot.ownership.live,?_⟩,?_,?_,?_⟩,?_⟩
  · rw [stores.1]
    exact owned
  · rw [stores.1]
    exact members
  · rw [stores.1]
    exact scratch
  · rw [stores.1]
    exact fields
  · rw [stores.2]
    exact doneKeys

end DynamicLexBFS.PaperWholeSpaceRegister
