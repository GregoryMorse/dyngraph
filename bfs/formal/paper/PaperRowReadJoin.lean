module
public import PaperRowQueryWord

@[expose] public section

namespace DynamicLexBFS.PaperRowReadJoin
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperRowWordModel

def program (width bits : Nat) (ins : Bool) (x y q : Nat) (side : Native) : Program width (Native × List Nat) :=
  charge 64 (bind (PaperRowWordProgram.program width bits ins x y side) (fun next =>
    bind (PaperRowReadWord.program width bits q next) (fun values => .halt (next,values) 64)))

structure Correct (bits : Nat) (view : View (Native × List Nat)) (state : CircularIndex.State Nat Nat) (q : Nat) : Prop where
  native : view.answer.1=native state
  answer : view.answer.2=(PaperGraphRead.row state q).value
  represented : Rep bits view.records state
  closed : Closed bits state
  values : ∀ v,v∈view.answer.2 → v<2^bits
  words : view.words≤2097152*((PaperGraphRead.row state q).value.length+1)
  calls : view.calls≤8

theorem correct {width : Nat} (bits : Nat) (ins : Bool) (x y q : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hl : CircularIndex.Model state rows)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits) (hq : q<2^bits) (hnext : state.nextId+1<2^bits) :
    Correct bits (meaning (program width bits ins x y q (native state)) c records)
      (PaperRowWordProgram.source ins state x y).value q := by
  let changed := PaperRowWordProgram.source ins state x y
  let a := meaning (PaperRowWordProgram.program width bits ins x y (native state)) c records
  have ha := PaperRowWordProgram.correct bits ins x y records state rows c hm hc hl hw hx hy hnext
  obtain ⟨newRows,hnewRows⟩ := PaperRowWordProgram.source_model ins state rows hl x y
  let b := meaning (PaperRowReadWord.program width bits q (native changed.value)) a.cursor a.records
  have hb := PaperRowReadWord.correct bits q a.records changed.value newRows a.cursor ha.represented ha.closed hnewRows hw hq
  have hview : meaning (program width bits ins x y q (native state)) c records=
      ⟨(native changed.value,b.answer),b.records,b.cursor,a.words+(b.words+64)+64,a.calls+(b.calls+0)⟩ := by
    simp only [program,meaning_charge,meaning_bind,meaning]
    rw [ha.native]
  rw [hview]
  refine ⟨rfl,hb.answer,?_,ha.closed,hb.values,?_,?_⟩
  · rw [hb.records];exact ha.represented
  · have h1 : a.words≤4096 := ha.words
    have h2 : b.words≤1048576*((PaperGraphRead.row changed.value q).value.length+1) := hb.words
    change a.words+(b.words+64)+64≤2097152*((PaperGraphRead.row changed.value q).value.length+1)
    omega
  · have h1 : a.calls≤6 := ha.calls
    have h2 : b.calls=2 := hb.calls
    change a.calls+(b.calls+0)≤8
    omega

theorem mean {width : Nat} (bits : Nat) (ins : Bool) (x y q : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hl : CircularIndex.Model state rows)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits) (hq : q<2^bits)
    (hnext : state.nextId+1<2^bits) (hroom : records.length+8<2^(width-2)) :
    let client := program width bits ins x y q (native state)
    let spec := meaning client c records
    let changed := (PaperRowWordProgram.source ins state x y).value
    Correct bits spec changed q ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 spec.records ∧
      (run seed client (old seed)).value.1=(native changed,(PaperGraphRead.row changed q).value)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      8388608*((PaperGraphRead.row changed q).value.length+1)*PaperAffineHash.samples width := by
  have hs := correct bits ins x y q records state rows c hm hc hl hw hx hy hq hnext
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (program width bits ins x y q (native state)) old c records hd hcur (by have h := hs.calls;omega)
  refine ⟨hs,fun seed => ⟨(ht.1 seed).1,?_⟩,?_⟩
  · exact (ht.1 seed).2.1.trans (Prod.ext hs.native hs.answer)
  · have hb : (meaning (program width bits ins x y q (native state)) c records).words+
        262144*((meaning (program width bits ins x y q (native state)) c records).calls+1)≤
          8388608*((PaperGraphRead.row (PaperRowWordProgram.source ins state x y).value q).value.length+1) := by
      have h1 := hs.words;have h2 := hs.calls;omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem edited_neighbors_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (state : CircularIndex.State Nat Nat) (x y q : Nat) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hg : PaperGraphIndex.Rows state E) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits) (hq : q<2^bits)
    (hnext : state.nextId+1<2^bits) (hroom : records.length+8<2^(width-2)) :
    let client := program width bits ins x y q (native state)
    let changed := (PaperRowWordProgram.source ins state x y).value
    (∀ seed w,w∈(run seed client (old seed)).value.1.2 ↔ Dynamic.update ins E x y q w=true) ∧
    (∀ seed,(run seed client (old seed)).value.1.2.Nodup) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      8388608*((PaperGraphRead.row changed q).value.length+1)*PaperAffineHash.samples width := by
  have he : PaperGraphIndex.Rows (PaperRowWordProgram.source ins state x y).value (Dynamic.update ins E x y) :=
    PaperGraphIndex.editRow_correct ins state E x y hg
  obtain ⟨rows,hrows,_⟩ := hg
  have hs := mean bits ins x y q records state rows c old hd hcur hm hc hrows hw hx hy hq hnext hroom
  obtain ⟨newRows,hnewRows,hlaw⟩ := he
  have hrow := (PaperGraphRead.row_correct_bound _ newRows hnewRows q).1
  refine ⟨?_,?_,hs.2.2⟩
  · intro seed w
    rw [(hs.2.1 seed).2,hrow]
    exact hlaw q w
  · intro seed
    rw [(hs.2.1 seed).2,hrow]
    exact CircularIndexValues.values_nodup _ newRows hnewRows q

end DynamicLexBFS.PaperRowReadJoin
