module
public import PaperPreparedBoundary

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / LEX:lem:correction and LEX:thm:complexity. Reuse the existing
certificate fork and two cell-map writes, preserving the caller's partition.
This is their actual reply-driven composition, not a new record encoding. -/
namespace DynamicLexBFS.PaperBoundaryForkMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperLeafFringeMean

structure Registers where
  nextNode : Nat
  nextSlot : Nat
  banks : Banks

structure Post (bits : Nat) (before beforeDone records doneRecords : List Entry)
    (state : CollapseView.State Nat) (partition : IndexedRefinement.State Nat) (growth : Nat) : Prop where
  represented : PaperMachineWord.Rep bits records (CollapseView.join state partition)
  closed : PaperMachineWord.Closed bits (CollapseView.join state partition)
  done : PaperPositionWordModel.Rep bits doneRecords state.stores.done
  certificate_length : records.length≤before.length+growth
  done_length : doneRecords.length≤beforeDone.length

def program (width bits next slot target source pivot time : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperCertificateWord.fork width bits next target (.hit pivot) time (.cell slot) (.cell source)) (fun fresh =>
    bind (PaperCellMapWord.hit width bits source slot next) (fun _ => .halt (fresh,slot+1) 64)))

def fork {width : Nat} (bits next slot target source pivot time : Nat)
    (seed : PaperAffineHash.Seed width) (old : Banks) : PaperVerifierMeter.Result Registers :=
  let out := run seed (program width bits next slot target source pivot time) old.certificate
  ⟨⟨out.value.1.1,out.value.1.2,⟨out.value.2,old.done⟩⟩,PaperVerifierMeter.units out+64,0⟩

theorem program_correct {width : Nat} (bits target source pivot time : Nat) (state : CollapseView.State Nat)
    (partition : IndexedRefinement.State Nat) (records doneRecords : List Entry) (c : Cursor)
    (hm : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (hc : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (hd : PaperPositionWordModel.Rep bits doneRecords state.stores.done)
    (hf : PaperHashHistory.WellFormed width records)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (htarget : target<2^bits) (hsource : source<2^bits)
    (hnext : state.nextNode+2<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1))
    (hpivot : pivot<2^bits) (htime : time<2^bits) :
    let view := meaning (program width bits state.nextNode state.nextSlot target source pivot time) c records
    let out := (PaperBoundarySurgery.fork state target source pivot time).value
    Post bits records doneRecords view.records doneRecords out partition 32 ∧
      view.answer=(out.nextNode,out.nextSlot) ∧ view.words≤4096 ∧ view.calls≤30 := by
  let machine := CollapseView.join state partition
  let recorded := PaperRecordingStep.fork machine.certificate target (.hit pivot) time (.cell state.nextSlot) (.cell source)
  let a := meaning (PaperCertificateWord.fork width bits state.nextNode target (.hit pivot) time (.cell state.nextSlot) (.cell source)) c records
  have cert := PaperCertificateWord.fork_correct (width:=width) bits target (.hit pivot) time (.cell state.nextSlot) (.cell source)
    records machine.certificate c hm.certificate hc.certificate (by omega) (by omega) htarget hnext htime hpivot
    (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) hsource
  have mid := PaperMachineWord.certificate_model bits records machine a recorded hm hc hsize cert
  let d := meaning (PaperCellMapWord.hit width bits source state.nextSlot state.nextNode) a.cursor a.records
  have maps := PaperCellMapWord.hit_correct (width:=width) bits source state.nextSlot state.nextNode a.records state.stores.cell a.cursor
    mid.1.map mid.2.map (by omega) hsize hsource (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) (by omega)
  have frames := PaperCellMapWord.hit_frames (width:=width) bits source state.nextSlot state.nextNode a.records recorded.value.heap partition a.cursor
    mid.1.certificate mid.1.partition (by omega) hsize hsource (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) (by omega)
  have sourceBound := PaperCertificateWord.source_bounds machine.certificate target (.hit pivot) time (.cell state.nextSlot) (.cell source) (.cell 0) 0 0 false
  have words : (meaning (program width bits state.nextNode state.nextSlot target source pivot time) c records).words≤4096 := by
    simp only [program,meaning_charge,meaning_bind,meaning]
    change a.words+(d.words+64)+64≤4096
    have ha : a.words=recorded.words+448*recorded.requests := cert.words
    have hd : d.words=128 := maps.2.2.1
    change recorded.words≤256 ∧ recorded.requests≤4 ∧ _ at sourceBound
    omega
  have calls : (meaning (program width bits state.nextNode state.nextSlot target source pivot time) c records).calls≤30 := by
    simp only [program,meaning_charge,meaning_bind,meaning]
    change a.calls+(d.calls+0)≤30
    have ha : a.calls=7*recorded.requests := cert.calls
    have hd : d.calls=2 := maps.2.2.2
    change recorded.words≤256 ∧ recorded.requests≤4 ∧ _ at sourceBound
    omega
  have growth := PaperTreeWordState.client_growth (program width bits state.nextNode state.nextSlot target source pivot time) c records hf
  have normalized : meaning (program width bits state.nextNode state.nextSlot target source pivot time) c records=
      ⟨(a.answer,state.nextSlot+1),d.records,d.cursor,a.words+(d.words+64)+64,a.calls+(d.calls+0)⟩ := by
    simp only [program,meaning_charge,meaning_bind,meaning] <;> rfl
  rw [normalized] at words calls growth ⊢
  refine ⟨⟨⟨frames.2,frames.1,maps.1⟩,⟨mid.2.partition,mid.2.cells,mid.2.certificate,maps.2.1,mid.2.counter,hslot⟩,
    hd,?_,Nat.le_refl _⟩,?_,words,calls⟩
  · change d.records.length≤records.length+32
    have h1 : d.records.length≤records.length+(a.calls+(d.calls+0)) := growth
    have h2 : a.calls+(d.calls+0)≤30 := calls
    omega
  · change (a.answer,state.nextSlot+1)=(recorded.value.next,state.nextSlot+1)
    have answer : a.answer=recorded.value.next := cert.answer
    exact congrArg (fun n => (n,state.nextSlot+1)) answer

theorem fork_mean {width : Nat} (bits target source pivot time : Nat) (state : CollapseView.State Nat)
    (partition : IndexedRefinement.State Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (hc : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (hd : PaperPositionWordModel.Rep bits doneRecords state.stores.done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (htarget : target<2^bits) (hsource : source<2^bits)
    (hnext : state.nextNode+2<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1))
    (hpivot : pivot<2^bits) (htime : time<2^bits) (hroom : records.length+32<2^(width-2)) :
    let sourceView := (PaperBoundarySurgery.fork state target source pivot time).value
    ∃ nr nc,
      (∀ seed,Models seed nr doneRecords nc dc
          (fork bits state.nextNode state.nextSlot target source pivot time seed (old seed)).value.banks ∧
        (fork bits state.nextNode state.nextSlot target source pivot time seed (old seed)).value.nextNode=sourceView.nextNode ∧
        (fork bits state.nextNode state.nextSlot target source pivot time seed (old seed)).value.nextSlot=sourceView.nextSlot) ∧
      Post bits records doneRecords nr doneRecords sourceView partition 32 ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (fork bits state.nextNode state.nextSlot target source pivot time seed (old seed)))≤33554432*PaperAffineHash.samples width := by
  let p := program width bits state.nextNode state.nextSlot target source pivot time
  let spec := meaning p cc records
  have correct := program_correct (width:=width) bits target source pivot time state partition records doneRecords cc hm hc hd
    (hold (PaperAffineHash.sample width 0 0)).certificate.words hw hsize htarget hsource hnext hslot hpivot htime
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate) cc records
    (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor)
    (by have h : spec.calls≤30 := correct.2.2.2;change records.length+spec.calls<2^(width-2);omega)
  refine ⟨spec.records,spec.cursor,?_,correct.1,?_⟩
  · intro seed
    have h := law.1 seed
    have answer : (run seed p (old seed).certificate).value.1=(_,_) := h.2.1.trans correct.2.1
    exact ⟨⟨h.1,h.2.2,(hold seed).done,(hold seed).done_cursor⟩,congrArg Prod.fst answer,congrArg Prod.snd answer⟩
  · have cost : (fun seed => PaperVerifierMeter.units (fork bits state.nextNode state.nextSlot target source pivot time seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed p (old seed).certificate)+64) := by funext seed;rfl
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have bound : spec.words+262144*(spec.calls+1)+64≤33554432 := by
      have h1 : spec.words≤4096 := correct.2.2.1
      have h2 : spec.calls≤30 := correct.2.2.2
      omega
    have lm : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed).certificate))≤
        (spec.words+262144*(spec.calls+1))*PaperAffineHash.samples width := law.2
    have final : (spec.words+262144*(spec.calls+1))*PaperAffineHash.samples width+64*PaperAffineHash.samples width≤
        33554432*PaperAffineHash.samples width := by
      simpa only [Nat.add_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) bound
    rw [Nat.mul_comm (PaperAffineHash.samples width) 64]
    exact Nat.le_trans (Nat.add_le_add_right lm _) final

end DynamicLexBFS.PaperBoundaryForkMean
