module
public import PaperFrontWordPop
public import PaperFrontWordFocus

@[expose] public section

namespace DynamicLexBFS.PaperFrontWordCost
open PaperHashBuckets PaperAffineHash PaperLinearCursor PaperLinearDictionary PaperRequestProgram PaperVerifierMeter
open PaperOuterWordModel PaperCellWordRange

theorem peek_correct_mean {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (c : Cursor) (old : Seed width → State) (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hr : Cells bits state.outer)
    (hroom : records.length+32<2^(width-2)) :
    let p := PaperFrontWordRead.peek width bits
    (∀ seed,Model seed (run seed p (old seed)).value.2 records ∧
      (run seed p (old seed)).value.1=(PaperRecordingFront.peek state).value) ∧
    mean (fun seed => units (run seed p (old seed)))≤16777216*samples width := by
  have hs := PaperFrontWordRead.peek_meaning bits records state c hm hw hrow hr
  have hb := PaperFrontWordRead.peek_bounds state
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) (PaperFrontWordRead.peek width bits) old c records hdict hcursor
    (by rw [hs];change records.length+(PaperRecordingFront.peek state).requests<2^(width-2);omega)
  refine ⟨?_,?_⟩
  · intro seed
    have ht := hout.1 seed
    rw [hs] at ht
    exact ⟨ht.1,ht.2.1⟩
  · have ht := hout.2
    rw [hs] at ht
    have hbound : (PaperRecordingFront.peek state).words+262144*((PaperRecordingFront.peek state).requests+1)≤16777216 := by
      rw [hb.1]
      omega
    exact Nat.le_trans ht (Nat.mul_le_mul_right (samples width) hbound)

theorem result_mean {width : Nat} {α : Type} (bits : Nat) (p : Program width α) (records : List Entry)
    (c : Cursor) (old : Seed width → State) (out : Result (α × IndexedRefinement.State Nat))
    (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : PaperFrontWordModel.Matches bits (meaning p c records) out)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hwords : out.words≤1024) (hcalls : out.requests≤32)
    (hroom : records.length+32<2^(width-2)) :
    let spec := meaning p c records
    (∀ seed,Model seed (run seed p (old seed)).value.2 spec.records ∧ (run seed p (old seed)).value.1=out.value.1) ∧
    Rep bits spec.records out.value.2 ∧ Words width bits out.value.2 ∧ Cells bits out.value.2.outer ∧
    mean (fun seed => units (run seed p (old seed)))≤16777216*samples width := by
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) p old c records hdict hcursor (by rw [hm.calls];omega)
  refine ⟨fun seed => ⟨(hout.1 seed).1,(hout.1 seed).2.1.trans hm.answer⟩,hm.represented,
    word_domain width bits _ hw hrow hm.closed,hm.cells,?_⟩
  have hb : (meaning p c records).words+262144*((meaning p c records).calls+1)≤16777216 := by rw [hm.words,hm.calls];omega
  exact Nat.le_trans hout.2 (Nat.mul_le_mul_right (samples width) hb)

theorem pop_correct_mean {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (c : Cursor) (old : Seed width → State) (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hr : Cells bits state.outer)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hroom : records.length+32<2^(width-2)) :
    let p := PaperFrontWordPop.program width bits
    let spec := meaning p c records
    (∀ seed,Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(PaperRecordingFront.pop state).value.1) ∧
    Rep bits spec.records (PaperRecordingFront.pop state).value.2 ∧ Words width bits (PaperRecordingFront.pop state).value.2 ∧
    Cells bits (PaperRecordingFront.pop state).value.2.outer ∧
    mean (fun seed => units (run seed p (old seed)))≤16777216*samples width :=
  result_mean bits (PaperFrontWordPop.program width bits) records c old (PaperRecordingFront.pop state) hdict hcursor
    (PaperFrontWordPop.program_correct bits records state c hm hc hr hw hrow) hw hrow
    (PaperFrontWordPop.source_bounds state).1 (PaperFrontWordPop.source_bounds state).2 hroom

theorem focus_correct_mean {width : Nat} (bits v : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (c : Cursor) (old : Seed width → State) (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hr : Cells bits state.outer)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : PaperMemberWordModel.Vertex bits v)
    (hroom : records.length+32<2^(width-2)) :
    let p := PaperFrontWordFocus.program width bits v
    let spec := meaning p c records
    (∀ seed,Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(PaperRecordingFront.focus state v).value.1) ∧
    Rep bits spec.records (PaperRecordingFront.focus state v).value.2 ∧ Words width bits (PaperRecordingFront.focus state v).value.2 ∧
    Cells bits (PaperRecordingFront.focus state v).value.2.outer ∧
    mean (fun seed => units (run seed p (old seed)))≤16777216*samples width :=
  result_mean bits (PaperFrontWordFocus.program width bits v) records c old (PaperRecordingFront.focus state v) hdict hcursor
    (PaperFrontWordFocus.program_correct bits v records state c hm hc hr hw hrow hv) hw hrow
    (PaperFrontWordFocus.source_bounds state v).1 (PaperFrontWordFocus.source_bounds state v).2 hroom

end DynamicLexBFS.PaperFrontWordCost
