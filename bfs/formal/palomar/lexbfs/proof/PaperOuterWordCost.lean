module
public import PaperOuterWordProgram

@[expose] public section

namespace DynamicLexBFS.PaperOuterWordCost
open PaperHashBuckets PaperAffineHash PaperLinearCursor PaperLinearDictionary PaperRequestProgram
open PaperOuterWordModel PaperOuterWordProgram PaperVerifierMeter

theorem split_bounds (state : IndexedRefinement.State Nat) (source fresh : Nat) (hits : List Nat) :
    (PaperRecordingCells.split state source fresh hits).words≤320*hits.length+384 ∧
    (PaperRecordingCells.split state source fresh hits).requests≤11*hits.length+10 := by
  have hm := PaperMemberWordLoops.batch_bounds false fresh hits state.members
  rw [PaperMemberWordLoops.transfer_source] at hm
  have ho := PaperIndexedWordCost.source_bounds (.splice (PaperRecordingCells.emptyCell (PaperRecordingCells.transfer fresh hits state.members).value source).value)
    state.outer source fresh
  change (PaperRecordingLinks.splice state.outer source fresh
      (PaperRecordingCells.emptyCell (PaperRecordingCells.transfer fresh hits state.members).value source).value).words≤192 ∧
    (PaperRecordingLinks.splice state.outer source fresh
      (PaperRecordingCells.emptyCell (PaperRecordingCells.transfer fresh hits state.members).value source).value).requests≤9 at ho
  simp only [PaperRecordingCells.emptyCell] at ho
  simp only [PaperRecordingCells.split,PaperRecordingCells.emptyCell]
  omega

theorem append_bounds (state : IndexedRefinement.State Nat) (target : Nat) (vs : List Nat) :
    (PaperRecordingCells.appendCell state target vs).words≤320*vs.length+384 ∧
    (PaperRecordingCells.appendCell state target vs).requests≤11*vs.length+10 := by
  have hm := PaperMemberWordLoops.batch_bounds true target vs state.members
  rw [PaperMemberWordLoops.seeding_source] at hm
  simp only [PaperRecordingCells.appendCell,PaperRecordingLinks.insertBefore]
  omega

theorem split_correct_mean {width : Nat} (bits source fresh : Nat) (hits : List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor) (old : Seed width → State)
    (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈hits → PaperMemberWordModel.Vertex bits v)
    (hs : PaperMemberWordModel.Cell bits source) (hf : PaperMemberWordModel.Cell bits fresh)
    (hroom : records.length+11*hits.length+10<2^(width-2)) :
    let p := split width bits source fresh hits
    let spec := meaning p c records
    (∀ seed,Model seed (run seed p (old seed)).value.2 spec.records) ∧
    Rep bits spec.records (PaperRecordingCells.split state source fresh hits).value ∧
    Words width bits (PaperRecordingCells.split state source fresh hits).value ∧
    mean (fun seed => units (run seed p (old seed)))≤8388608*(hits.length+1)*samples width := by
  have hp := split_correct bits source fresh hits records state c hm hc hw hrow hv hs hf
  have hb := split_bounds state source fresh hits
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) (split width bits source fresh hits) old c records hdict hcursor
    (by rw [hp.calls];omega)
  refine ⟨fun seed => (hout.1 seed).1,hp.represented,word_domain width bits _ hw hrow hp.closed,?_⟩
  have hbound : (meaning (split width bits source fresh hits) c records).words+
      262144*((meaning (split width bits source fresh hits) c records).calls+1)≤8388608*(hits.length+1) := by
    rw [hp.words,hp.calls];omega
  exact Nat.le_trans hout.2 (Nat.mul_le_mul_right (samples width) hbound)

theorem append_correct_mean {width : Nat} (bits target : Nat) (vs : List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor) (old : Seed width → State)
    (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈vs → PaperMemberWordModel.Vertex bits v) (ht : PaperMemberWordModel.Cell bits target)
    (hroom : records.length+11*vs.length+10<2^(width-2)) :
    let p := appendCell width bits target vs
    let spec := meaning p c records
    (∀ seed,Model seed (run seed p (old seed)).value.2 spec.records) ∧
    Rep bits spec.records (PaperRecordingCells.appendCell state target vs).value ∧
    Words width bits (PaperRecordingCells.appendCell state target vs).value ∧
    mean (fun seed => units (run seed p (old seed)))≤8388608*(vs.length+1)*samples width := by
  have hp := append_correct bits target vs records state c hm hc hw hrow hv ht
  have hb := append_bounds state target vs
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) (appendCell width bits target vs) old c records hdict hcursor
    (by rw [hp.calls];omega)
  refine ⟨fun seed => (hout.1 seed).1,hp.represented,word_domain width bits _ hw hrow hp.closed,?_⟩
  have hbound : (meaning (appendCell width bits target vs) c records).words+
      262144*((meaning (appendCell width bits target vs) c records).calls+1)≤8388608*(vs.length+1) := by
    rw [hp.words,hp.calls];omega
  exact Nat.le_trans hout.2 (Nat.mul_le_mul_right (samples width) hbound)

end DynamicLexBFS.PaperOuterWordCost
