module
public import PaperWholeSpaceRegisterTip
public import PaperWholeSpaceEntryInvariant
public import PaperRawEntryFacts

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1400000

/-! D4 / LEX:extra:registration. Derive the actual registration entry's
certificate and done-bank footprint from the old cached tail. The
existing tracked-owner read distinguishes duplicate registrations. -/
namespace DynamicLexBFS.PaperWholeSpaceRegister
open History Completion CertificateHeap PaperBankProgram PaperGraphSupport
open PaperWholeSpaceStoredStep PaperWholeSpaceDoneInventory

def machine (state : PaperStoredRegistration.State Nat) : LeafMachine.State Nat :=
  state.base.base.base.core.machine

theorem cell_positive (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (state : PaperStoredRegistration.State Nat) (hm : PaperStoredRegistration.Model E r V order state) :
    ∀ parent born slot, (machine state).base.certificate.heap state.tip=some ⟨parent,born,.cell slot⟩ → 0<slot := by
  obtain ⟨cached,valid,_,ending⟩ := hm.2
  cases ending with
  | cell tail positive =>
    obtain ⟨p,b,read⟩ := PaperRegistrationTail.read_cell _ cached 0 0 state.tip _ valid.stored tail
    intro parent born slot found
    change state.base.base.base.core.machine.base.certificate.heap state.tip=some ⟨parent,born,.cell slot⟩ at found
    rw [read] at found
    cases found
    exact positive
  | done target v time =>
    intro parent born slot found
    have read : (machine state).base.certificate.heap state.tip=some ⟨0,0,.done v time⟩ := valid.stored
    rw [read] at found
    cases found

theorem entry_footprint {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r v : Nat) (V order : List Nat)
    (state : PaperGrowingStored.State Nat) (records : Records) (cursors : Cursors)
    (positions : List PaperHashBuckets.Entry) (bounds : Nat → Option Nat)
    (old : PaperWholeSpaceEntry.Invariant bits E r V order state records positions bounds)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v)
    (nodeRoom : (machine state.bfs).base.certificate.next+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits ((machine state.bfs).base.nextSlot+1)) :
    let m := machine state.bfs
    let W := includeVertex V v
    let p := PaperRegistrationEntry.program width bits m.base.certificate.next m.base.nextSlot state.bfs.tip
      state.bfs.base.base.base.core.registered v
    let view := meaning p records cursors
    let next := (PaperEndpointRegistration.ensure state.bfs v).1
    (∃ live, Footprint bits W live (view.records .certificate) (machine next).base.partition) ∧
      OnlyDone bits (view.records .done) := by
  let m := machine state.bfs
  let W := includeVertex V v
  let p := PaperRegistrationEntry.program width bits m.base.certificate.next m.base.nextSlot state.bfs.tip
    state.bfs.base.base.base.core.registered v
  let next := (PaperEndpointRegistration.ensure state.bfs v).1
  let first := meaning (PaperRegistrationEntry.probe width bits v) records cursors
  have hm := old.logical.2
  obtain ⟨live,stored⟩ := old.stored
  obtain ⟨cells,cellOrder,shape,valid,_,_⟩ := hm.1.core.core.core.core.machine.2
  have canonical := PaperWholeSpaceMemberInventory.weaken_vertices bits V W (records .certificate)
    (include_subset V v) old.inventory.1
  have base : Footprint bits W live (records .certificate) m.base.partition :=
    ⟨⟨stored.word.certificate.partition,stored.word.closed.partition,stored.word.closed.cells,stored.live,stored.owned⟩,
      canonical,old.scratch,stored.legal⟩
  have sameOrder := PartitionIdentity.rep_unique m.base.partition.outer 0 cellOrder live valid.partition.outer stored.live
  have partition : IndexedRefinement.Valid m.base.partition cells live := sameOrder ▸ valid.partition
  have probed := PaperRegistrationEntry.probe_correct (width:=width) bits v m records cursors
    stored.word.certificate stored.word.closed stored.word.done hw size hv
  have recordsEq : first.records=records := probed.1
  have answerEq : first.answer=PaperEndpointRegistration.tracked m v := probed.2.1
  have domain := PaperRegistrationDomain.cache_domains bits E r V order state.bfs hm stored.word.closed
  have positive := cell_positive E r V order state.bfs hm
  dsimp only [first] at recordsEq answerEq
  have branches : ∀ parent born slot, m.base.certificate.heap state.bfs.tip=some ⟨parent,born,.cell slot⟩ →
      0<slot ∧ PaperMemberWordModel.Cell bits slot :=
    fun parent born slot read => ⟨positive parent born slot read,domain.2 parent born slot read⟩
  change (∃ after, Footprint bits W after ((meaning p records cursors).records .certificate) (machine next).base.partition) ∧
    OnlyDone bits ((meaning p records cursors).records .done)
  cases seen : PaperEndpointRegistration.tracked m v with
  | true =>
    have nextEq : next=state.bfs := by
      unfold next PaperEndpointRegistration.ensure
      rw [show PaperEndpointRegistration.tracked state.bfs.base.base.base.core.machine v=true from seen]
      rfl
    unfold p PaperRegistrationEntry.program
    rw [meaning_bind]
    dsimp only
    rw [answerEq,seen,recordsEq,nextEq]
    simp only [ite_true,meaning]
    exact ⟨⟨live,base⟩,old.doneKeys⟩
  | false =>
    have nextEq : machine next=(PaperStoredRegistration.register m state.bfs.tip v).state := by
      unfold next PaperEndpointRegistration.ensure
      rw [show PaperEndpointRegistration.tracked state.bfs.base.base.base.core.machine v=false from seen]
      rfl
    have registered : v ∈ W := include_member V v
    have after := fresh_footprint (width:=width) bits state.bfs.tip v m records first.cursors W live cells
      partition base old.doneKeys stored.word.certificate stored.word.closed stored.word.done stored.word.done_closed
      hw size domain.1 registered hv nodeRoom slotRoom valid.positive branches
    unfold p PaperRegistrationEntry.program
    rw [meaning_bind]
    dsimp only
    rw [answerEq,seen,recordsEq,nextEq]
    simp only [Bool.false_eq_true,ite_false,meaning_bind,meaning]
    exact after

end DynamicLexBFS.PaperWholeSpaceRegister
