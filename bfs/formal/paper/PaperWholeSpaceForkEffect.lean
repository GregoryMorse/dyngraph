module
public import PaperWholeSpaceCollapseEffect
public import PaperBoundaryForkMean

@[expose] public section

set_option maxHeartbeats 1000000

/-! The installed boundary fork has the same precise certificate
footprint as collapse. It leaves the done dictionary unchanged. -/
namespace DynamicLexBFS.PaperWholeSpaceReclaimEffect
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperLeafFringeMean PaperBoundaryForkMean PaperWholeSpaceFieldSupport PaperIndexedWordFrame

theorem fork_outside {width : Nat} (bits target source pivot time : Nat) (state : CollapseView.State Nat)
    (partition : IndexedRefinement.State Nat) (records : List Entry) (c : Cursor)
    (hm : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (hc : PaperCertificateWord.Closed bits state.stores.heap)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (targetBound : target<2^bits) (sourceBound : source<2^bits)
    (next : state.nextNode+2<2^bits) (slot : state.nextSlot<2^bits)
    (pivotBound : pivot<2^bits) (timeBound : time<2^bits) :
    Keeps (OffFields bits) records
      (meaning (program width bits state.nextNode state.nextSlot target source pivot time) c records).records := by
  let machine := CollapseView.join state partition
  let node := PaperCertificateWord.fork width bits state.nextNode target (.hit pivot) time (.cell state.nextSlot) (.cell source)
  let a := meaning node c records
  have checked := PaperCertificateWord.fork_correct (width:=width) bits target (.hit pivot) time (.cell state.nextSlot) (.cell source)
    records machine.certificate c hm.certificate hc (by omega) (by omega) targetBound next timeBound pivotBound slot sourceBound
  have first := node_off_fields bits records a.records checked.frame
  have last := hit_map_off_fields (width:=width) bits source state.nextSlot state.nextNode a.records a.cursor
    (by omega) size sourceBound slot (by omega)
  simpa only [program,meaning_charge,meaning_bind,meaning] using keeps_trans _ records a.records _ first last

theorem fork_effect {width : Nat} (bits target source pivot time : Nat) (state : CollapseView.State Nat)
    (partition : IndexedRefinement.State Nat) (records doneRecords nr dr : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (hc : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (hd : PaperPositionWordModel.Rep bits doneRecords state.stores.done)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (targetBound : target<2^bits) (sourceBound : source<2^bits)
    (next : state.nextNode+2<2^bits) (slot : PaperMemberWordModel.Cell bits (state.nextSlot+1))
    (pivotBound : pivot<2^bits) (timeBound : time<2^bits) (room : records.length+32<2^(width-2))
    (returned : ∀ seed,∃ nc nd,Models seed nr dr nc nd
      (fork bits state.nextNode state.nextSlot target source pivot time seed (old seed)).value.banks) :
    Effect bits records doneRecords nr dr := by
  let seed := PaperAffineHash.sample width 0 0
  let p := program width bits state.nextNode state.nextSlot target source pivot time
  let spec := meaning p cc records
  let bank := (fork bits state.nextNode state.nextSlot target source pivot time seed (old seed)).value.banks
  have checked := program_correct (width:=width) bits target source pivot time state partition records doneRecords cc hm hc hd
    (hold seed).certificate.words hw size targetBound sourceBound next slot pivotBound timeBound
  have bound : spec.calls≤30 := checked.2.2.2
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate)
    cc records (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor)
    (by change records.length+spec.calls<2^(width-2);omega)
  have framed : Effect bits records doneRecords spec.records doneRecords := by
    refine ⟨fork_outside (width:=width) bits target source pivot time state partition records cc hm hc.certificate
      hw size targetBound sourceBound next (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot)
      pivotBound timeBound,fun _ h => h⟩
  obtain ⟨_,_,targetStore⟩ := returned seed
  exact transfer_effect seed bank bits records doneRecords spec.records doneRecords nr dr
    (law.1 seed).1 (hold seed).done targetStore.certificate targetStore.done framed

end DynamicLexBFS.PaperWholeSpaceReclaimEffect
