module
public import PaperPrefixScanWord

@[expose] public section

namespace DynamicLexBFS.PaperNeighborScanWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def program (width bits T y q : Nat) (side : PaperRowWordModel.Native) : Program width (Option Nat) :=
  charge 64 (bind (PaperRowReadWord.program width bits q side) (fun neighbors =>
    PaperPrefixScanWord.scan width bits T y neighbors none))

theorem correct {width : Nat} (bits T y q : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (position : PositionStore.Store Nat) (c : Cursor)
    (hm : PaperRowWordModel.Rep bits records state) (hc : PaperRowWordModel.Closed bits state)
    (hl : CircularIndex.Model state rows) (hp : PaperPositionWordModel.Rep bits records position)
    (hw : 2*bits+2≤width) (hq : q<2^bits) :
    let view := meaning (program width bits T y q (PaperRowWordModel.native state)) c records
    let neighbors := (PaperGraphRead.row state q).value
    view.answer=(PaperTreeHeads.scan position T y neighbors none).value ∧ view.records=records ∧
      PaperRowPointerDomain.Pointer bits view.answer ∧
      view.words≤2097152*(neighbors.length+1) ∧ view.calls≤2*neighbors.length+2 := by
  let a := meaning (PaperRowReadWord.program width bits q (PaperRowWordModel.native state)) c records
  let b := meaning (PaperPrefixScanWord.scan width bits T y a.answer none) a.cursor a.records
  have ha := PaperRowReadWord.correct bits q records state rows c hm hc hl hw hq
  have hposition : PaperPositionWordModel.Rep bits a.records position := by rw [ha.records];exact hp
  have hb := PaperPrefixScanWord.scan_correct bits T y a.answer none a.records position a.cursor hposition hw
    ha.values (by intro v he;cases he)
  have hlen : a.answer.length=(PaperGraphRead.row state q).value.length := congrArg List.length ha.answer
  simp only [program,meaning_charge,meaning_bind]
  refine ⟨?_,hb.2.1.trans ha.records,hb.2.2.1,?_,?_⟩
  · rw [hb.1,ha.answer]
  · have h1 : a.words≤1048576*((PaperGraphRead.row state q).value.length+1) := ha.words
    have h2 : b.words≤1024*(a.answer.length+1) := hb.2.2.2.1
    change a.words+b.words+64≤2097152*((PaperGraphRead.row state q).value.length+1)
    omega
  · have h1 : a.calls=2 := ha.calls
    have h2 : b.calls≤2*a.answer.length := hb.2.2.2.2
    change a.calls+b.calls≤2*(PaperGraphRead.row state q).value.length+2
    omega

theorem mean {width : Nat} (bits T y q : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (position : PositionStore.Store Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperRowWordModel.Rep bits records state) (hc : PaperRowWordModel.Closed bits state)
    (hl : CircularIndex.Model state rows) (hp : PaperPositionWordModel.Rep bits records position)
    (hw : 2*bits+2≤width) (hq : q<2^bits)
    (_hposition : ∀ v,v<2^bits → PaperRowPointerDomain.Pointer width (position v))
    (_hT : T<2^width) (_hy : y<2^bits)
    (hroom : records.length+2*(PaperGraphRead.row state q).value.length+2<2^(width-2)) :
    let client := program width bits T y q (PaperRowWordModel.native state)
    let neighbors := (PaperGraphRead.row state q).value
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 records ∧
      (run seed client (old seed)).value.1=(PaperTreeHeads.scan position T y neighbors none).value) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      8388608*(neighbors.length+1)*PaperAffineHash.samples width := by
  have hs := correct bits T y q records state rows position c hm hc hl hp hw hq
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (program width bits T y q (PaperRowWordModel.native state)) old c records hd hcur (by have h := hs.2.2.2.2;omega)
  refine ⟨?_,?_⟩
  · intro seed;have h := ht.1 seed;rw [hs.2.1] at h;exact ⟨h.1,h.2.1.trans hs.1⟩
  · have hbound : (meaning (program width bits T y q (PaperRowWordModel.native state)) c records).words+
        262144*((meaning (program width bits T y q (PaperRowWordModel.native state)) c records).calls+1)≤
          8388608*((PaperGraphRead.row state q).value.length+1) := by
      have h1 := hs.2.2.2.1;have h2 := hs.2.2.2.2;omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)

end DynamicLexBFS.PaperNeighborScanWord
