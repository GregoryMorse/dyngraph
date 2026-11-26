module
public import PaperMemberWordLoops
public import PaperMemberWordEmpty

@[expose] public section

namespace DynamicLexBFS.PaperMemberWordCost
open PaperHashBuckets PaperAffineHash PaperLinearCursor PaperLinearDictionary PaperRequestProgram
open PaperMemberWordModel PaperMemberWordProgram PaperMemberWordCorrect PaperMemberWordLoops PaperVerifierMeter

theorem edit_correct_mean {width : Nat} (bits : Nat) (op : Op) (v target : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (old : Seed width → State)
    (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : Vertex bits v) (htarget : Cell bits target) (hroom : records.length+11<2^(width-2)) :
    let p := program width bits op v target
    let spec := meaning p c records
    (∀ seed,Model seed (run seed p (old seed)).value.2 spec.records) ∧
    Rep bits spec.records (source op state v target).value ∧ Words width bits (source op state v target).value ∧
    mean (fun seed => units (run seed p (old seed)))≤4194304*samples width := by
  have hs := program_correct bits op v target records state c hm hc hw hrow hv htarget
  have hb := source_bounds op state v target
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) (program width bits op v target) old c records hdict hcursor
    (by rw [hs.calls];omega)
  refine ⟨fun seed => (hout.1 seed).1,hs.represented,word_domain width bits _ hw hrow hs.closed,?_⟩
  have hbound : (meaning (program width bits op v target) c records).words+
      262144*((meaning (program width bits op v target) c records).calls+1)≤4194304 := by rw [hs.words,hs.calls];omega
  exact Nat.le_trans hout.2 (Nat.mul_le_mul_right (samples width) hbound)

theorem batch_correct_mean {width : Nat} (bits : Nat) (inserting : Bool) (target : Nat) (vs : List Nat)
    (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor) (old : Seed width → State)
    (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈vs → Vertex bits v) (htarget : Cell bits target) (hroom : records.length+11*vs.length<2^(width-2)) :
    let p := batch width bits inserting target vs
    let spec := meaning p c records
    (∀ seed,Model seed (run seed p (old seed)).value.2 spec.records) ∧
    Rep bits spec.records (batchSource inserting target vs state).value ∧ Words width bits (batchSource inserting target vs state).value ∧
    mean (fun seed => units (run seed p (old seed)))≤4194304*(vs.length+1)*samples width := by
  have hs := batch_correct bits inserting target vs records state c hm hc hw hrow hv htarget
  have hb := batch_bounds inserting target vs state
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) (batch width bits inserting target vs) old c records hdict hcursor
    (by rw [hs.calls];omega)
  refine ⟨fun seed => (hout.1 seed).1,hs.represented,word_domain width bits _ hw hrow hs.closed,?_⟩
  have hbound : (meaning (batch width bits inserting target vs) c records).words+
      262144*((meaning (batch width bits inserting target vs) c records).calls+1)≤4194304*(vs.length+1) := by
    rw [hs.words,hs.calls];omega
  exact Nat.le_trans hout.2 (Nat.mul_le_mul_right (samples width) hbound)

theorem empty_correct_mean {width : Nat} (bits target : Nat) (records : List Entry) (state : IndexedCells.State Nat)
    (c : Cursor) (old : Seed width → State) (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (htarget : Cell bits target) (hroom : records.length+1<2^(width-2)) :
    let p := PaperMemberWordEmpty.program width bits target
    (∀ seed,Model seed (run seed p (old seed)).value.2 records ∧
      (run seed p (old seed)).value.1=(PaperRecordingCells.emptyCell state target).value) ∧ Words width bits state ∧
    mean (fun seed => units (run seed p (old seed)))≤4194304*samples width := by
  have hs := PaperMemberWordEmpty.meaning_correct bits target records state c hm hw hrow htarget
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) (PaperMemberWordEmpty.program width bits target) old c records hdict hcursor
    (by rw [hs];exact hroom)
  refine ⟨?_,word_domain width bits state hw hrow hc,?_⟩
  · intro seed
    have ht := hout.1 seed
    rw [hs] at ht
    exact ⟨ht.1,ht.2.1⟩
  · have ht := hout.2
    rw [hs] at ht
    exact Nat.le_trans ht (Nat.mul_le_mul_right (samples width) (by omega : 64+262144*(1+1)≤4194304))

end DynamicLexBFS.PaperMemberWordCost
