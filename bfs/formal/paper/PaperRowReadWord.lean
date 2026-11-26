module
public import PaperRowReadNative

@[expose] public section

namespace DynamicLexBFS.PaperRowReadWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperRowWordModel

def program (width bits p : Nat) (side : Native) : Program width (List Nat) :=
  charge 64 (bind (get width bits 1 p 0) (fun head => bind (count width bits p) (fun size =>
    let out := PaperRowReadNative.row side head size
    .halt out.value (out.words+64))))

structure Correct (width bits : Nat) (records : List Entry) (view : View (List Nat))
    (state : CircularIndex.State Nat Nat) (p : Nat) : Prop where
  answer : view.answer=(PaperGraphRead.row state p).value
  records : view.records=records
  values : ∀ v,v∈view.answer → v<2^bits
  addresses : ∀ h,h∈(match state.nodes.heads p with
    | none => [] | some h => PaperRowReadNative.touched (native state) (some h) (state.counts p+1) (some h)) → h<2^bits
  payloadAddresses : ∀ h,h∈(PaperRowReadNative.handles (native state) (state.nodes.heads p) (state.counts p)).value → h<2^bits
  fuel : state.counts p+1<2^width
  words : view.words≤1048576*((PaperGraphRead.row state p).value.length+1)
  calls : view.calls=2

theorem correct {width : Nat} (bits p : Nat) (records : List Entry) (state : CircularIndex.State Nat Nat)
    (rows : Nat → List Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hl : CircularIndex.Model state rows) (hw : 2*bits+2≤width) (hp : p<2^bits) :
    Correct width bits records (meaning (program width bits p (native state)) c records) state p := by
  have hh := get_head bits p records state c hm hw hp
  have hn := get_count bits p records state (PaperLinearPolicy.choose c records.length) hm hw hp
  let c2 := PaperLinearPolicy.choose (PaperLinearPolicy.choose c records.length) records.length
  let out := PaperRowReadNative.row (native state) (state.nodes.heads p) (state.counts p)
  have hs := PaperRowReadNative.row_source state p
  have hb := PaperRowReadNative.row_correct state rows hl p
  have hd := PaperRowReadNative.row_domains bits state rows hl hc p hp
  have hsource := PaperGraphRead.row_correct_bound state rows hl p
  have hwords : out.words≤524288*((PaperGraphRead.row state p).value.length+1) := by
    rw [hsource.1]
    exact hb.2.1
  have hview : meaning (program width bits p (native state)) c records=⟨out.value,records,c2,out.words+256,2⟩ := by
    simp only [program,meaning_charge,meaning_bind,hh,hn,meaning]
    change (⟨out.value,records,c2,64+(64+(out.words+64))+64,1+(1+0)⟩ : View (List Nat))=_
    congr 1 <;> omega
  rw [hview]
  refine ⟨hs.1,rfl,hd.2.2,hd.1,hd.2.1,PaperRowReadNative.fuel_word bits state p hc hp hw,?_,rfl⟩
  change out.words+256≤1048576*((PaperGraphRead.row state p).value.length+1)
  omega

theorem mean {width : Nat} (bits p : Nat) (records : List Entry) (state : CircularIndex.State Nat Nat)
    (rows : Nat → List Nat) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hl : CircularIndex.Model state rows)
    (hw : 2*bits+2≤width) (hp : p<2^bits) (hroom : records.length+2<2^(width-2)) :
    let client := program width bits p (native state)
    let spec := meaning client c records
    Correct width bits records spec state p ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 records ∧
      (run seed client (old seed)).value.1=(PaperGraphRead.row state p).value) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      2097152*((PaperGraphRead.row state p).value.length+1)*PaperAffineHash.samples width := by
  have hs := correct bits p records state rows c hm hc hl hw hp
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (program width bits p (native state)) old c records hd hcur (by rw [hs.calls];exact hroom)
  refine ⟨hs,fun seed => ⟨?_,(ht.1 seed).2.1.trans hs.answer⟩,?_⟩
  · rw [←hs.records];exact (ht.1 seed).1
  · have hb : (meaning (program width bits p (native state)) c records).words+
        262144*((meaning (program width bits p (native state)) c records).calls+1)≤2097152*((PaperGraphRead.row state p).value.length+1) := by
      have h1 := hs.words;rw [hs.calls];omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperRowReadWord
