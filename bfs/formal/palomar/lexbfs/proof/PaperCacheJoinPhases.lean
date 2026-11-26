module
public import PaperCacheJoinCounters

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Extend the existing cache phase laws with their actual returned cursor
and normalization record growth, so the next phase consumes the same table.
All algorithms and dictionary/word encodings are reused unchanged. -/
namespace DynamicLexBFS.PaperCacheJoinPhases
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperVerifierMeter

attribute [local irreducible] PaperRequestProgram.run PaperActiveCache.ascend PaperActiveCache.descend PaperCacheNormalize.normalize

theorem up {width : Nat} (bits T fuel tip : Nat) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperCertificateWord.Rep bits records heap) (hc : PaperCertificateWord.Closed bits heap)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : tip<2^bits) (hT : T<2^bits)
    (room : records.length+7*(PaperActiveCache.ascend heap T fuel tip).requests<2^(width-2)) :
    let client := PaperCacheWordWalk.up width bits T fuel tip
    let view := meaning client c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 records ∧
      (run seed client (old seed)).value.2.cursor=view.cursor ∧
      (run seed client (old seed)).value.1=(PaperActiveCache.ascend heap T fuel tip).value) ∧
    (PaperActiveCache.ascend heap T fuel tip).value<2^bits ∧
    PaperAffineHash.mean (fun seed => units (run seed client (old seed)))≤
      2097152*((PaperActiveCache.ascend heap T fuel tip).requests+1)*PaperAffineHash.samples width := by
  have view := PaperCacheWordWalk.up_meaning bits T fuel tip records heap c hm hc hw hsize hi hT
  have law := PaperCacheWordMean.up_mean bits T fuel tip records heap c old hd hcur hm hc hw hsize hi hT room
  have controlled := PaperRequestMean.correct_mean (by omega : 2≤width)
    (PaperCacheWordWalk.up width bits T fuel tip) old c records hd hcur (by rw [view.2.2.2.2];exact room)
  refine ⟨fun seed => ⟨(law.1 seed).1,(controlled.1 seed).2.2,(law.1 seed).2⟩,?_,law.2⟩
  rw [←view.1]
  exact view.2.2.1

theorem down {width : Nat} (bits fuel tip : Nat) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperCertificateWord.Rep bits records heap) (hc : PaperCertificateWord.Closed bits heap)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : tip<2^bits)
    (room : records.length+7*(PaperActiveCache.descend heap fuel tip).requests<2^(width-2)) :
    let client := PaperCacheWordWalk.down width bits fuel tip
    let view := meaning client c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 records ∧
      (run seed client (old seed)).value.2.cursor=view.cursor ∧
      (run seed client (old seed)).value.1=(PaperActiveCache.descend heap fuel tip).value) ∧
    (PaperActiveCache.descend heap fuel tip).value<2^bits ∧
    PaperAffineHash.mean (fun seed => units (run seed client (old seed)))≤
      2097152*((PaperActiveCache.descend heap fuel tip).requests+1)*PaperAffineHash.samples width := by
  have view := PaperCacheWordWalk.down_meaning bits fuel tip records heap c hm hc hw hsize hi
  have law := PaperCacheWordMean.down_mean bits fuel tip records heap c old hd hcur hm hc hw hsize hi room
  have controlled := PaperRequestMean.correct_mean (by omega : 2≤width)
    (PaperCacheWordWalk.down width bits fuel tip) old c records hd hcur (by rw [view.2.2.2.2];exact room)
  refine ⟨fun seed => ⟨(law.1 seed).1,(controlled.1 seed).2.2,(law.1 seed).2⟩,?_,law.2⟩
  rw [←view.1]
  exact view.2.2.1

theorem normalize {width : Nat} (bits tip : Nat) (records : List Entry) (state : LeafMachine.State Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperMachineWord.Rep bits records state.base) (hc : PaperMachineWord.Closed bits state.base)
    (ha : CertificateRecord.StoreBound state.base.certificate) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (htip : tip<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (room : records.length+16<2^(width-2)) :
    let client := PaperCacheNormWord.program width bits state.base.nextSlot tip
    let view := meaning client c records
    PaperCacheNormWord.Correct bits records view (PaperCacheNormalize.normalize state tip) ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 view.records ∧
      (run seed client (old seed)).value.2.cursor=view.cursor ∧
      (run seed client (old seed)).value.1=
        ((PaperCacheNormalize.normalize state tip).state.base.nextSlot,(PaperCacheNormalize.normalize state tip).tip)) ∧
    view.records.length≤records.length+16 ∧
    PaperAffineHash.mean (fun seed => units (run seed client (old seed)))≤8388608*PaperAffineHash.samples width := by
  let client := PaperCacheNormWord.program width bits state.base.nextSlot tip
  let view := meaning client c records
  have law := PaperCacheNormMean.mean bits tip records state c old hd hcur hm hc ha hw hsize htip hslot room
  have controlled := PaperRequestMean.correct_mean (by omega : 2≤width) client old c records hd hcur
    (by have calls : view.calls≤16 := law.1.calls;change records.length+view.calls<_;omega)
  have growth := PaperTreeWordState.client_growth client c records (hd (PaperAffineHash.sample width 0 0)).words
  refine ⟨law.1,?_,?_,law.2.2⟩
  · intro seed
    refine ⟨(law.2.1 seed).1,(controlled.1 seed).2.2,?_⟩
    exact (controlled.1 seed).2.1.trans law.1.answer
  · have calls : view.calls≤16 := law.1.calls
    exact Nat.le_trans growth (Nat.add_le_add_left calls records.length)

end DynamicLexBFS.PaperCacheJoinPhases
