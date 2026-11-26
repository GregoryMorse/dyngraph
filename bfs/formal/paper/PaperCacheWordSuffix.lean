module
public import PaperCacheWordMean
public import CandidateBounds

@[expose] public section

/-! Instantiate walk counts on the actual cached update's two certificates.
The word encodings at both walk entries are explicit local input domains;
construction of the middle update's word state is still a separate task. -/
namespace DynamicLexBFS.PaperCacheWordSuffix
open History Completion CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperCacheWordWalk

theorem update_walks {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre post : List Nat) (state : PaperStoredRegistration.State Nat)
    (hm : PaperStoredRegistration.Model E r V (pre++pivot::post) state) (succ pred : Nat → List Nat)
    (oldRecords newRecords : List Entry) (oldCursor newCursor : Cursor)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w,w∈succ v ↔ Dynamic.update ins E pivot y v w=true) (hsn : ∀ v,(succ v).Nodup)
    (hpred : ∀ v p,p∈pred v ↔ Dynamic.update ins E pivot y p v=true)
    (hcold : Closed E V) (hcnew : Closed (Dynamic.update ins E pivot y) V)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (htip : state.tip<2^bits) (hV : V.length+1<2^bits)
    (hold : PaperCertificateWord.Rep bits oldRecords state.base.base.base.core.machine.base.certificate.heap)
    (hclosedOld : PaperCertificateWord.Closed bits state.base.base.base.core.machine.base.certificate.heap)
    (hnew : PaperCertificateWord.Rep bits newRecords
      (PaperLexCore.update ins E r pivot y V pre post state.base hm.1 succ pred).state.base.base.core.machine.base.certificate.heap)
    (hclosedNew : PaperCertificateWord.Closed bits
      (PaperLexCore.update ins E r pivot y V pre post state.base hm.1 succ pred).state.base.base.core.machine.base.certificate.heap) :
    let core := state.base.base.base.core
    let T := (core.globalOrder.position pivot).getD 0
    let changed := PaperLexCore.update ins E r pivot y V pre post state.base hm.1 succ pred
    let rawUp := PaperCacheAscent.ascend core.machine.base.certificate.heap T (core.registered+3) state.tip
    let rawDown := PaperCacheWalk.descend changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) rawUp.node
    let upView := meaning (up width bits T (core.registered+3) state.tip) oldCursor oldRecords
    let downView := meaning (down width bits (core.registered+3) upView.answer) newCursor newRecords
    let U := remaining V (pre++[pivot])
    upView.answer=rawUp.node ∧ downView.answer=rawDown.node ∧
      upView.records=oldRecords ∧ downView.records=newRecords ∧
      upView.words+downView.words≤512*(2*U.length+6) ∧ upView.calls+downView.calls≤7*(2*U.length+4) := by
  let core := state.base.base.base.core
  let T := (core.globalOrder.position pivot).getD 0
  let changed := PaperLexCore.update ins E r pivot y V pre post state.base hm.1 succ pred
  let rawUp := PaperCacheAscent.ascend core.machine.base.certificate.heap T (core.registered+3) state.tip
  let rawDown := PaperCacheWalk.descend changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) rawUp.node
  let upView := meaning (up width bits T (core.registered+3) state.tip) oldCursor oldRecords
  let downView := meaning (down width bits (core.registered+3) upView.answer) newCursor newRecords
  let out := PaperCachedRepair.update ins E r pivot y V pre post state hm succ pred
  have hcore : OrderCore.Model E r V (pre++pivot::post) core := hm.1.core.core.core.core
  have hT : T<2^bits := by
    change (core.globalOrder.position pivot).getD 0<2^bits
    rw [GlobalOrder.pivot_position _ pre post pivot hcore.globalOrder]
    have hlen := CandidateBounds.order_length E r V (pre++pivot::post) hr hn hcore.rooted
    simp only [List.length_append,List.length_cons] at hlen
    change pre.length+1<2^bits
    omega
  have hu := up_meaning bits T (core.registered+3) state.tip oldRecords core.machine.base.certificate.heap oldCursor hold hclosedOld hw hsize htip hT
  have hur := PaperActiveCache.ascend_refines core.machine.base.certificate.heap T (core.registered+3) state.tip
  have hid : upView.answer=rawUp.node := hu.1.trans hur.1
  have hi : rawUp.node<2^bits := by rw [←hid];exact hu.2.2.1
  have hd := down_meaning bits (core.registered+3) rawUp.node newRecords changed.state.base.base.core.machine.base.certificate.heap newCursor hnew hclosedNew hw hsize hi
  have hdr := PaperActiveCache.descend_refines changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) rawUp.node
  have hnode : downView.answer=rawDown.node := by
    change (meaning (down width bits (core.registered+3) upView.answer) newCursor newRecords).answer=_
    rw [hid]
    exact hd.1.trans hdr.1
  have hrecords : downView.records=newRecords := by
    change (meaning (down width bits (core.registered+3) upView.answer) newCursor newRecords).records=_
    rw [hid]
    exact hd.2.1
  have huc : upView.calls=7*out.upReads := by
    rw [hu.2.2.2.2,hur.2.2]
    rfl
  have hdc : downView.calls=7*out.downReads := by
    change (meaning (down width bits (core.registered+3) upView.answer) newCursor newRecords).calls=_
    rw [hid,hd.2.2.2.2,hdr.2.2]
    rfl
  have huw : upView.words≤512*(out.upReads+1) := by
    have hs := PaperCacheWordSource.up_words core.machine.base.certificate.heap T (core.registered+3) state.tip
    have he : upView.words=(PaperActiveCache.ascend core.machine.base.certificate.heap T (core.registered+3) state.tip).words+
      448*(PaperActiveCache.ascend core.machine.base.certificate.heap T (core.registered+3) state.tip).requests := hu.2.2.2.1
    have hr' : (PaperActiveCache.ascend core.machine.base.certificate.heap T (core.registered+3) state.tip).requests=out.upReads := hur.2.2
    omega
  have hdw : downView.words≤512*(out.downReads+1) := by
    change (meaning (down width bits (core.registered+3) upView.answer) newCursor newRecords).words≤_
    rw [hid,hd.2.2.2.1]
    have hs := PaperCacheWordSource.down_words changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) rawUp.node
    have hr' : (PaperActiveCache.descend changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) rawUp.node).requests=out.downReads := hdr.2.2
    omega
  have hb := (PaperCachedRepair.update_cache_bound ins E r pivot y V pre post state hm succ pred hr hn hy hkeep ha hsucc hsn hpred hcold hcnew).2
  change out.upReads+out.downReads≤2*(remaining V (pre++[pivot])).length+4 at hb
  refine ⟨hid,hnode,hu.2.1,hrecords,?_,?_⟩
  · change upView.words+downView.words≤512*(2*(remaining V (pre++[pivot])).length+6)
    omega
  · change upView.calls+downView.calls≤7*(2*(remaining V (pre++[pivot])).length+4)
    rw [huc,hdc]
    omega

end DynamicLexBFS.PaperCacheWordSuffix
