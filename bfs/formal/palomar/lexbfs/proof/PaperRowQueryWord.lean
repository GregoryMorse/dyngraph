module
public import PaperRowReadWord

@[expose] public section

namespace DynamicLexBFS.PaperRowQueryWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperRowWordModel

inductive Op where | member | size | first | last
inductive Answer where | flag : Bool → Answer | number : Nat → Answer | vertex : Option Nat → Answer

def Bound (bits : Nat) : Answer → Prop
  | .flag _ => True | .number n => n<2^bits | .vertex value => PaperRowPointerDomain.Pointer bits value

def first (side : Native) : Option Nat → Option Nat
  | none => none | some h => side.payload h
def last (side : Native) : Option Nat → Option Nat
  | none => none | some h => (side.heap.prev h).bind side.payload

def source (op : Op) (state : CircularIndex.State Nat Nat) (p v : Nat) : Answer :=
  match op with
  | .member => .flag (CircularIndexValues.contains state p v).1
  | .size => .number (CircularIndexValues.length state p).1
  | .first => .vertex (CircularIndexValues.first state p).1
  | .last => .vertex (CircularIndexValues.last state p).1

def program (width bits : Nat) (op : Op) (p v : Nat) (side : Native) : Program width Answer :=
  match op with
  | .member => charge 64 (bind (get width bits 0 p v) (fun found => .halt (.flag found.isSome) 64))
  | .size => charge 64 (bind (count width bits p) (fun found => .halt (.number found) 64))
  | .first => charge 64 (bind (get width bits 1 p 0) (fun head => .halt (.vertex (first side head)) 128))
  | .last => charge 64 (bind (get width bits 1 p 0) (fun head => .halt (.vertex (last side head)) 256))

theorem native_bound (bits : Nat) (state : CircularIndex.State Nat Nat) (p : Nat)
    (hc : Closed bits state) (hp : p<2^bits) :
    PaperRowPointerDomain.Pointer bits (first (native state) (state.nodes.heads p)) ∧
      PaperRowPointerDomain.Pointer bits (last (native state) (state.nodes.heads p)) := by
  cases hh : state.nodes.heads p with
  | none =>
    refine ⟨?_,?_⟩
    · intro n he;cases he
    · intro n he;cases he
  | some h =>
    have hb : h<2^bits := hc.head p hp h hh
    refine ⟨?_,?_⟩
    · exact fun v he => hc.payload h v hb he
    · change PaperRowPointerDomain.Pointer bits ((state.nodes.heap.prev h).bind state.payload)
      cases hk : state.nodes.heap.prev h with
      | none => intro n he;cases he
      | some k =>
        have hkb : k<2^bits := hc.heap.prev h hb k hk
        exact fun v he => hc.payload k v hkb he

theorem correct {width : Nat} (bits : Nat) (op : Op) (p v : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+2≤width) (hp : p<2^bits) (hv : v<2^bits) :
    let view := meaning (program width bits op p v (native state)) c records
    view.answer=source op state p v ∧ view.records=records ∧ Bound bits view.answer ∧ view.words≤512 ∧ view.calls=1 := by
  cases op with
  | member =>
    have h := get_index bits p v records state c hm hw hp hv
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [program,meaning_charge,meaning_bind,h,meaning,source,CircularIndexValues.contains]
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
    · simp only [program,meaning_charge,meaning_bind,h,meaning,Bound]
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
      change 192≤512;decide
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
  | size =>
    have h := get_count bits p records state c hm hw hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [program,meaning_charge,meaning_bind,h,meaning,source,CircularIndexValues.length]
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
    · simp only [program,meaning_charge,meaning_bind,h,meaning,Bound]
      exact hc.count p hp
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
      change 192≤512;decide
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
  | first =>
    have h := get_head bits p records state c hm hw hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
      cases hh : state.nodes.heads p <;> simp only [source,CircularIndexValues.first,first,native,hh]
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
    · simp only [program,meaning_charge,meaning_bind,h,meaning,Bound]
      exact (native_bound bits state p hc hp).1
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
      change 256≤512;decide
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
  | last =>
    have h := get_head bits p records state c hm hw hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
      cases hh : state.nodes.heads p with
      | none => simp only [source,CircularIndexValues.last,last,hh]
      | some h =>
        cases hk : state.nodes.heap.prev h <;> simp only [source,CircularIndexValues.last,last,native,hh,hk,Option.bind_none,Option.bind_some]
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
    · simp only [program,meaning_charge,meaning_bind,h,meaning,Bound]
      exact (native_bound bits state p hc hp).2
    · simp only [program,meaning_charge,meaning_bind,h,meaning]
      change 384≤512;decide
    · simp only [program,meaning_charge,meaning_bind,h,meaning]

theorem mean {width : Nat} (bits : Nat) (op : Op) (p v : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+2≤width)
    (hp : p<2^bits) (hv : v<2^bits) (hroom : records.length+1<2^(width-2)) :
    let client := program width bits op p v (native state)
    let spec := meaning client c records
    spec.answer=source op state p v ∧ Bound bits spec.answer ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 records ∧
      (run seed client (old seed)).value.1=source op state p v) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤1048576*PaperAffineHash.samples width := by
  have hs := correct bits op p v records state c hm hc hw hp hv
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (program width bits op p v (native state)) old c records hd hcur (by rw [hs.2.2.2.2];exact hroom)
  refine ⟨hs.1,hs.2.2.1,fun seed => ⟨?_,(ht.1 seed).2.1.trans hs.1⟩,?_⟩
  · rw [←hs.2.1];exact (ht.1 seed).1
  · have hb : (meaning (program width bits op p v (native state)) c records).words+
        262144*((meaning (program width bits op p v (native state)) c records).calls+1)≤1048576 := by
      have h1 := hs.2.2.2.1;rw [hs.2.2.2.2];omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperRowQueryWord
