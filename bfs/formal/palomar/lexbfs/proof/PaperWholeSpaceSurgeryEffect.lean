module
public import PaperWholeSpaceForkEffect
public import PaperBoundaryApplyMean

@[expose] public section

set_option maxHeartbeats 1000000

/-! The active surgery keeps every key outside the certificate columns
and removes, rather than inserts, done keys. Discovery supplies the
actual bounded fragment and the applied edit chooses both surgical paths. -/
namespace DynamicLexBFS.PaperWholeSpaceReclaimEffect
open History CertificateHeap CertificateContext PaperHashBuckets PaperLinearCursor
open PaperLeafFringeMean PaperReclaimMeanBase

theorem surgery_effect {width : Nat} (bits : Nat) (state : CollapseView.State Nat) (partition : IndexedRefinement.State Nat)
    (cells : Nat → List Nat) (ctx : Context Nat) (fragment : Shape Nat) (ins : Bool) (pivot y time : Nat)
    (event : MemberLists.CellEvent Nat) (hm : CollapseView.Model state cells (plug ctx fragment))
    (he : interpret cells fragment=embed pivot time event) (side : BoundaryLocal.Side ins y event)
    (records doneRecords nr dr : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (word : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (closed : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (done : PaperPositionWordModel.Rep bits doneRecords state.stores.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hnext : state.nextNode+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+2)) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (room : records.length+64<2^(width-2)) (doneRoom : doneRecords.length+16<2^(width-2))
    (returned : ∀ seed,∃ nc nd,Models seed nr dr nc nd
      (PaperBoundarySurgeryMean.surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed
        (old seed)).value.registers.banks) :
    Effect bits records doneRecords nr dr := by
  have target : root fragment<2^bits := Nat.lt_trans
    (hm.stored.bounded (root fragment) ((mem_handles_plug ctx fragment _).mpr (Or.inr (root_member fragment))))
    (by change state.nextNode<2^bits;omega)
  have originalSlot := PaperMemberWordModel.cell_bound bits state.nextSlot closed.slot
  obtain ⟨ar,ad,ac,adc,postA,stableA,effectA⟩ := collapse_returns (width:=width) bits state.nextNode (root fragment)
    state.nextSlot state.stores records doneRecords cc dc old hold ⟨word.certificate,word.map,done⟩
    closed.certificate (by omega) size target originalSlot (by omega) doneRoom
  let middle := (CollapseView.collapse state (root fragment)).1
  let cleared := fun seed => (PaperCollapseMean.collapse bits state.nextNode (root fragment) state.nextSlot seed (old seed)).value
  have edit := (PaperBoundaryRows.edit_refines ins y event).1
  cases changed : (BoundaryLists.edit ins y event).1 with
  | unsplit members =>
    let seed := PaperAffineHash.sample width 0 0
    obtain ⟨_,_,targetStores⟩ := returned seed
    rw [PaperBoundarySurgeryMean.surgery,edit,changed] at targetStores
    exact transfer_effect seed (cleared seed) bits records doneRecords ar ad nr dr
      (postA seed).certificate (postA seed).done targetStores.certificate targetStores.done effectA
  | split hits misses =>
    have listCorrect := BoundaryLists.edit_correct_cost ins y event
    have members : (MemberLists.contents (BoundaryLists.edit ins y event).1).Perm (vertices (interpret cells fragment)) := by
      rw [listCorrect.1,he,embed_vertices]
      exact BoundaryLocal.edit_preserves ins y event side
    have clearModel := CollapseView.collapse_correct_cost state cells ctx fragment _ hm members
    have middleWord : PaperMachineWord.Rep bits ar (CollapseView.join middle partition) :=
      ⟨PaperCutMeanDomains.partition_frame bits records ar partition word.partition size stableA.frame,
       stableA.represented.heap,stableA.represented.cell⟩
    have middleClosed : PaperMachineWord.Closed bits (CollapseView.join middle partition) :=
      ⟨closed.partition,closed.cells,stableA.heap_closed,
       PaperBoundaryQuery.model_cell_closed bits middle _ _ clearModel.1 (by change state.nextNode<2^bits;omega),
       by change state.nextNode<2^bits;omega,(PaperBoundarySurgeryMean.cell_next bits state.nextSlot hslot).2⟩
    have nextSlot : PaperMemberWordModel.Cell bits (middle.nextSlot+1) := hslot
    have nextNode : middle.nextNode+2<2^bits := hnext
    have afterFork : ∀ seed,∃ nc nd,Models seed nr dr nc nd
        (PaperBoundaryForkMean.fork bits middle.nextNode middle.nextSlot (root fragment) state.nextSlot pivot time seed
          (cleared seed)).value.banks := by
      intro seed
      obtain ⟨nc,nd,actual⟩ := returned seed
      rw [PaperBoundarySurgeryMean.surgery,edit,changed] at actual
      exact ⟨nc,nd,actual⟩
    have effectB := fork_effect (width:=width) bits (root fragment) state.nextSlot pivot time middle
      partition ar ad nr dr ac adc cleared postA middleWord middleClosed stableA.represented.done hw size
      target originalSlot nextNode nextSlot hpivot htime (by have h:=stableA.certificate_length;omega) afterFork
    exact effect_trans bits records doneRecords ar ad nr dr effectA effectB

theorem apply_effect {width : Nat} (bits : Nat) (state : CollapseView.State Nat) (partition : IndexedRefinement.State Nat)
    (cells : Nat → List Nat) (shape : Shape Nat) (ins : Bool) (pivot y time : Nat) (A : Nat → Bool)
    (hm : CollapseView.Model state cells shape)
    (classified : BoundaryClassified.Classified pivot time A (interpret cells shape))
    (active : y∈(fringe (interpret cells shape)).flatten) (arc : A y = !ins)
    (records doneRecords nr dr : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (word : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (closed : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (done : PaperPositionWordModel.Rep bits doneRecords state.stores.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hnext : state.nextNode+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+2)) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (room : records.length+64<2^(width-2)) (doneRoom : doneRecords.length+16<2^(width-2))
    (returned : ∀ seed,∃ nc nd,Models seed nr dr nc nd
      (PaperBoundaryApplyMean.apply bits state.nextNode state.nextSlot (CutContext.liveCells cells shape) ins pivot y time
        (PaperBoundaryQuery.source state (CutContext.liveCells cells shape) pivot y time) seed (old seed)).value.registers.banks) :
    Effect bits records doneRecords nr dr := by
  let rows := CutContext.liveCells cells shape
  obtain ⟨ctx,fragment,event,hshape,history,eventModel,member,_,found,_⟩ :=
    BoundaryLocate.locate_correct_cost state cells shape pivot y time A hm classified active
  have localModel : CollapseView.Model state cells (plug ctx fragment) := hshape ▸ hm
  have side := BoundaryClassified.event_side ins A y event eventModel member arc
  have slotsRead := BoundarySlots.read_correct_cost state cells ctx fragment pivot time event localModel history
  have located : PaperBoundaryQuery.source state rows pivot y time=some ((root fragment,event),CertificateHeap.slots fragment) := by
    unfold PaperBoundaryQuery.source
    rw [(PaperBoundaryLocate.locate_refines state rows pivot y time).1,found]
    simp only [Option.map_some,(PaperBoundaryLocate.slots_refines state (root fragment)).1,slotsRead.1]
  apply surgery_effect (width:=width) bits state partition cells ctx fragment ins pivot y time event localModel history side
    records doneRecords nr dr cc dc old hold word closed done hw size hnext hslot hpivot htime room doneRoom
  intro seed
  obtain ⟨nc,nd,actual⟩ := returned seed
  change Models seed nr dr nc nd
    (PaperBoundaryApplyMean.apply bits state.nextNode state.nextSlot rows ins pivot y time
      (PaperBoundaryQuery.source state rows pivot y time) seed (old seed)).value.registers.banks at actual
  rw [located] at actual
  exact ⟨nc,nd,actual⟩

end DynamicLexBFS.PaperWholeSpaceReclaimEffect
