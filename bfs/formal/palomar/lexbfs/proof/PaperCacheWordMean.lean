module
public import PaperCacheWordWalk

@[expose] public section

namespace DynamicLexBFS.PaperCacheWordMean
open CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperCacheWordWalk

theorem up_mean {width : Nat} (bits T fuel i : Nat) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperCertificateWord.Rep bits records heap) (hc : PaperCertificateWord.Closed bits heap)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits) (hT : T<2^bits)
    (hroom : records.length+7*(PaperActiveCache.ascend heap T fuel i).requests<2^(width-2)) :
    let p := up width bits T fuel i
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 records ∧
      (run seed p (old seed)).value.1=(PaperActiveCache.ascend heap T fuel i).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        2097152*((PaperActiveCache.ascend heap T fuel i).requests+1)*PaperAffineHash.samples width := by
  have hp := up_meaning bits T fuel i records heap c hm hc hw hsize hi hT
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (up width bits T fuel i) old c records hd hcur
    (by rw [hp.2.2.2.2];exact hroom)
  refine ⟨fun seed => ⟨?_,(ht.1 seed).2.1.trans hp.1⟩,?_⟩
  · rw [←hp.2.1];exact (ht.1 seed).1
  · have hs := PaperCacheWordSource.up_words heap T fuel i
    have hb : (meaning (up width bits T fuel i) c records).words+
        262144*((meaning (up width bits T fuel i) c records).calls+1)≤2097152*((PaperActiveCache.ascend heap T fuel i).requests+1) := by
      have hw' := hp.2.2.2.1;have hc' := hp.2.2.2.2;omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem down_mean {width : Nat} (bits fuel i : Nat) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperCertificateWord.Rep bits records heap) (hc : PaperCertificateWord.Closed bits heap)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits)
    (hroom : records.length+7*(PaperActiveCache.descend heap fuel i).requests<2^(width-2)) :
    let p := down width bits fuel i
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 records ∧
      (run seed p (old seed)).value.1=(PaperActiveCache.descend heap fuel i).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        2097152*((PaperActiveCache.descend heap fuel i).requests+1)*PaperAffineHash.samples width := by
  have hp := down_meaning bits fuel i records heap c hm hc hw hsize hi
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (down width bits fuel i) old c records hd hcur
    (by rw [hp.2.2.2.2];exact hroom)
  refine ⟨fun seed => ⟨?_,(ht.1 seed).2.1.trans hp.1⟩,?_⟩
  · rw [←hp.2.1];exact (ht.1 seed).1
  · have hs := PaperCacheWordSource.down_words heap fuel i
    have hb : (meaning (down width bits fuel i) c records).words+
        262144*((meaning (down width bits fuel i) c records).calls+1)≤2097152*((PaperActiveCache.descend heap fuel i).requests+1) := by
      have hw' := hp.2.2.2.1;have hc' := hp.2.2.2.2;omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperCacheWordMean
