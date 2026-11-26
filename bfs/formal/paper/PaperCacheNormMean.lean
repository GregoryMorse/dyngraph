module
public import PaperCacheNormWord

@[expose] public section

namespace DynamicLexBFS.PaperCacheNormMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram

theorem mean {width : Nat} (bits tip : Nat) (records : List Entry) (state : LeafMachine.State Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperMachineWord.Rep bits records state.base) (hc : PaperMachineWord.Closed bits state.base)
    (ha : CertificateRecord.StoreBound state.base.certificate) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (htip : tip<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (hroom : records.length+16<2^(width-2)) :
    let p := PaperCacheNormWord.program width bits state.base.nextSlot tip
    let spec := meaning p c records
    PaperCacheNormWord.Correct bits records spec (PaperCacheNormalize.normalize state tip) ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=((PaperCacheNormalize.normalize state tip).state.base.nextSlot,tip)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤8388608*PaperAffineHash.samples width := by
  have hp := PaperCacheNormWord.correct bits tip records state c hm hc ha hw hsize htip hslot
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (PaperCacheNormWord.program width bits state.base.nextSlot tip) old c records hd hcur (by have h := hp.calls;omega)
  refine ⟨hp,fun seed => ⟨(ht.1 seed).1,?_⟩,?_⟩
  · exact (ht.1 seed).2.1.trans (hp.answer.trans (by rw [PaperCacheNormSource.normalize_tip]))
  · have hb : (meaning (PaperCacheNormWord.program width bits state.base.nextSlot tip) c records).words+
        262144*((meaning (PaperCacheNormWord.program width bits state.base.nextSlot tip) c records).calls+1)≤8388608 := by
      have hwords := hp.words;have hcalls := hp.calls;omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem cache_and_mean {width : Nat} (bits tip : Nat) (records : List Entry) (state : LeafMachine.State Nat) (c : Cursor)
    (seen : List Nat) (h : Tree Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperMachineWord.Rep bits records state.base) (hc : PaperMachineWord.Closed bits state.base)
    (hleaf : LeafMachine.Model state seen h) (hbase : CertificateMachine.Model state.base cells order shape)
    (he : Equiv (interpret cells shape) h) (hdone : CertificateLeafMap.Rep state.done shape) (hend : PaperCacheWalk.Ending shape tip)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (htip : tip<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) (hroom : records.length+16<2^(width-2)) :
    let out := PaperCacheNormalize.normalize state tip
    let p := PaperCacheNormWord.program width bits state.base.nextSlot tip
    let spec := meaning p c records
    LeafMachine.Model out.state seen h ∧ PaperStoredRegistration.Cache out.state out.tip ∧
    PaperCacheNormWord.Correct bits records spec out ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(out.state.base.nextSlot,tip)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤8388608*PaperAffineHash.samples width := by
  have hs := PaperCacheNormalize.normalize_correct state seen h cells order shape tip hleaf hbase he hdone hend
  have hw' := mean bits tip records state c old hd hcur hm hc hbase.certificate.allocated hw hsize htip hslot hroom
  exact ⟨hs.1,hs.2.1,hw'.1,hw'.2.1,hw'.2.2⟩

end DynamicLexBFS.PaperCacheNormMean
