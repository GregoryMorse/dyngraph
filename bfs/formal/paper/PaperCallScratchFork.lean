module
public import PaperBoundaryForkMean
public import PaperCallScratchBase

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 next-call scratch, LEX:thm:correct / thm:complexity / extra:mixed_sequences.
Strengthen the existing same-execution phase proof; no program, encoding or
primitive law changes. Complete target: CALL_SCRATCH_TARGETS.json. -/
namespace DynamicLexBFS.PaperCallScratchFork
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperLeafFringeMean

open PaperBoundaryForkMean

theorem program_frame {width : Nat} (bits target source pivot time : Nat) (state : CollapseView.State Nat)
    (partition : IndexedRefinement.State Nat) (records : List Entry) (c : Cursor)
    (hm : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (hc : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (htarget : target<2^bits) (hsource : source<2^bits)
    (hnext : state.nextNode+2<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1))
    (hpivot : pivot<2^bits) (htime : time<2^bits) :
    PaperInitializerMemoCells.Frame bits records
      (meaning (program width bits state.nextNode state.nextSlot target source pivot time) c records).records := by
  let machine := CollapseView.join state partition
  let a := meaning (PaperCertificateWord.fork width bits state.nextNode target (.hit pivot) time (.cell state.nextSlot) (.cell source)) c records
  have cert := PaperCertificateWord.fork_correct (width:=width) bits target (.hit pivot) time (.cell state.nextSlot) (.cell source)
    records machine.certificate c hm.certificate hc.certificate (by omega) (by omega) htarget hnext htime hpivot
    (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) hsource
  have first := PaperRegistrationPart.node_memo bits records a.records cert.frame
  have last := PaperInitializerMemoMachine.hit (width:=width) bits source state.nextSlot state.nextNode a.records a.cursor
    (by omega) hsize hsource
    (by have bound := PaperMemberWordModel.cell_bound bits (state.nextSlot+1) hslot;omega) (by omega)
  simp only [program,PaperRequestBind.meaning_charge,PaperRequestBind.meaning_bind,meaning]
  exact PaperIndexedWordFrame.keeps_trans _ records a.records _ first last

theorem fork_mean {width : Nat} (bits target source pivot time : Nat) (state : CollapseView.State Nat)
    (partition : IndexedRefinement.State Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (hc : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (hd : PaperPositionWordModel.Rep bits doneRecords state.stores.done)
    (memo : PaperPositionWordModel.Rep bits records (fun _ => none))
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
      PaperPositionWordModel.Rep bits nr (fun _ => none) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (fork bits state.nextNode state.nextSlot target source pivot time seed (old seed)))≤33554432*PaperAffineHash.samples width := by
  let p := program width bits state.nextNode state.nextSlot target source pivot time
  let spec := meaning p cc records
  have correct := program_correct (width:=width) bits target source pivot time state partition records doneRecords cc hm hc hd
    (hold (PaperAffineHash.sample width 0 0)).certificate.words hw hsize htarget hsource hnext hslot hpivot htime
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate) cc records
    (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor)
    (by have h : spec.calls≤30 := correct.2.2.2;change records.length+spec.calls<2^(width-2);omega)
  have frame := program_frame (width:=width) bits target source pivot time state partition records cc hm hc
    hw hsize htarget hsource hnext hslot hpivot htime
  have empty := PaperRegistrationPart.memo_transport bits records spec.records (fun _ => none) memo frame
  refine ⟨spec.records,spec.cursor,?_,correct.1,empty,?_⟩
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

end DynamicLexBFS.PaperCallScratchFork
