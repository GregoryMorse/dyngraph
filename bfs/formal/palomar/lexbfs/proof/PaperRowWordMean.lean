module
public import PaperRowWordProgram
public import PaperGraphIndex

@[expose] public section

namespace DynamicLexBFS.PaperRowWordMean
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRowWordModel PaperRowWordProgram

theorem edit_mean {width : Nat} (bits : Nat) (ins : Bool) (p v : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hl : CircularIndex.Model state rows)
    (hw : 2*bits+2≤width) (hp : p<2^bits) (hv : v<2^bits) (hnext : state.nextId+1<2^bits)
    (hroom : records.length+6<2^(width-2)) :
    let client := program width bits ins p v (native state)
    let spec := meaning client c records
    Correct bits spec (source ins state p v).value ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 spec.records ∧
      (run seed client (old seed)).value.1=native (source ins state p v).value) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤4194304*PaperAffineHash.samples width := by
  have hs := correct bits ins p v records state rows c hm hc hl hw hp hv hnext
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (program width bits ins p v (native state)) old c records hd hcur (by have h := hs.calls;omega)
  refine ⟨hs,fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hs.native⟩,?_⟩
  have hb : (meaning (program width bits ins p v (native state)) c records).words+
      262144*((meaning (program width bits ins p v (native state)) c records).calls+1)≤4194304 := by
    have h1 := hs.words;have h2 := hs.calls;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem transfer_mean {width : Nat} (bits : Nat) (appendFirst : Bool) (p q v : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hl : CircularIndex.Model state rows)
    (hw : 2*bits+2≤width) (hp : p<2^bits) (hq : q<2^bits) (hv : v<2^bits) (hnext : state.nextId+2<2^bits)
    (hroom : records.length+12<2^(width-2)) :
    let client := transfer width bits appendFirst p q v (native state)
    let spec := meaning client c records
    let out := (transferSource appendFirst state p q v).value
    Rep bits spec.records out ∧ spec.answer=native out ∧ Closed bits out ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 spec.records ∧
      (run seed client (old seed)).value.1=native out) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤8388608*PaperAffineHash.samples width := by
  have hs := transfer_correct bits appendFirst p q v records state rows c hm hc hl hw hp hq hv hnext
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (transfer width bits appendFirst p q v (native state)) old c records hd hcur (by have h := hs.2.2.2.2;omega)
  refine ⟨hs.1,hs.2.1,hs.2.2.1,fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hs.2.1⟩,?_⟩
  have hb : (meaning (transfer width bits appendFirst p q v (native state)) c records).words+
      262144*((meaning (transfer width bits appendFirst p q v (native state)) c records).calls+1)≤8388608 := by
    have h1 := hs.2.2.2.1;have h2 := hs.2.2.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem graph_edit_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (graph : PaperGraphIndex.State Nat) (x y : Nat) (recordsOut recordsIn : List Entry) (cOut cIn : Cursor)
    (oldOut oldIn : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdOut : ∀ seed,PaperLinearDictionary.Model seed (oldOut seed) recordsOut) (hcurOut : ∀ seed,(oldOut seed).cursor=cOut)
    (hdIn : ∀ seed,PaperLinearDictionary.Model seed (oldIn seed) recordsIn) (hcurIn : ∀ seed,(oldIn seed).cursor=cIn)
    (hg : PaperGraphIndex.Model E graph) (hmOut : Rep bits recordsOut graph.outgoing) (hcOut : Closed bits graph.outgoing)
    (hmIn : Rep bits recordsIn graph.incoming) (hcIn : Closed bits graph.incoming)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (hnextOut : graph.outgoing.nextId+1<2^bits) (hnextIn : graph.incoming.nextId+1<2^bits)
    (hroomOut : recordsOut.length+6<2^(width-2)) (hroomIn : recordsIn.length+6<2^(width-2)) :
    let out := (PaperGraphIndex.edit ins graph x y).value
    let po := program width bits ins x y (native graph.outgoing)
    let pi := program width bits ins y x (native graph.incoming)
    PaperGraphIndex.Model (Dynamic.update ins E x y) out ∧
    Correct bits (meaning po cOut recordsOut) out.outgoing ∧ Correct bits (meaning pi cIn recordsIn) out.incoming ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed po (oldOut seed)).value.2 (meaning po cOut recordsOut).records ∧
      (run seed po (oldOut seed)).value.1=native out.outgoing ∧
      PaperLinearDictionary.Model seed (run seed pi (oldIn seed)).value.2 (meaning pi cIn recordsIn).records ∧
      (run seed pi (oldIn seed)).value.1=native out.incoming) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed po (oldOut seed))+
      PaperVerifierMeter.units (run seed pi (oldIn seed))+64)≤16777216*PaperAffineHash.samples width := by
  obtain ⟨rowsOut,hrowsOut,_⟩ := hg.1
  obtain ⟨rowsIn,hrowsIn,_⟩ := hg.2
  have ho := edit_mean bits ins x y recordsOut graph.outgoing rowsOut cOut oldOut hdOut hcurOut hmOut hcOut hrowsOut hw hx hy hnextOut hroomOut
  have hi := edit_mean bits ins y x recordsIn graph.incoming rowsIn cIn oldIn hdIn hcurIn hmIn hcIn hrowsIn hw hy hx hnextIn hroomIn
  refine ⟨(PaperGraphIndex.edit_correct_bound ins graph E x y hg).1,ho.1,hi.1,?_,?_⟩
  · intro seed
    exact ⟨(ho.2.1 seed).1,(ho.2.1 seed).2,(hi.2.1 seed).1,(hi.2.1 seed).2⟩
  · rw [PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have h1 := ho.2.2;have h2 := hi.2.2
    omega

end DynamicLexBFS.PaperRowWordMean
