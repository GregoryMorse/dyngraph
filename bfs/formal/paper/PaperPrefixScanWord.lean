module
public import PaperScalarMaintenance
public import PaperTreeHeads
public import PaperPositionWordModel

@[expose] public section

namespace DynamicLexBFS.PaperPrefixScanWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def read (width bits v : Nat) : Program width (Option Nat) :=
  .ask (.get (PaperWordKeys.key width bits 3 0 v)) 64 (fun value => .halt value 0)

theorem read_correct {width : Nat} (bits v : Nat) (records : List Entry)
    (position : PositionStore.Store Nat) (c : Cursor) (hm : PaperPositionWordModel.Rep bits records position)
    (hw : 2*bits+2≤width) (hv : v<2^bits) :
    meaning (read width bits v) c records=⟨position v,records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  simp only [read,meaning]
  change (⟨lookup records (PaperWordKeys.key width bits 3 0 v).val,records,PaperLinearPolicy.choose c records.length,64,1⟩ : View (Option Nat))=_
  rw [PaperWordKeys.key_value width 2 bits 3 0 v (by decide) (Nat.two_pow_pos bits) hv hw,hm v hv]

def choose (width bits T y : Nat) (best : Option Nat) (p : Nat) : Program width (Option Nat) :=
  if p=y then .halt best 64 else charge 64 (bind (read width bits p) (fun found =>
    match found with
    | none => .halt best 64
    | some i => if i≤T then
        match best with
        | none => .halt (some p) 64
        | some b => bind (read width bits b) (fun old => .halt (if i<old.getD 0 then some p else best) 64)
      else .halt best 64))

structure Correct (bits : Nat) (records : List Entry) (view : View (Option Nat)) (answer : Option Nat) : Prop where
  answer : view.answer=answer
  records : view.records=records
  bounded : PaperRowPointerDomain.Pointer bits view.answer
  words : view.words≤512
  calls : view.calls≤2

theorem choose_correct {width : Nat} (bits T y : Nat) (best : Option Nat) (p : Nat)
    (records : List Entry) (position : PositionStore.Store Nat) (c : Cursor)
    (hm : PaperPositionWordModel.Rep bits records position) (hw : 2*bits+2≤width)
    (hp : p<2^bits) (hb : PaperRowPointerDomain.Pointer bits best) :
    Correct bits records (meaning (choose width bits T y best p) c records)
      (PaperTreeHeads.choose position T y best p).value := by
  by_cases he : p=y
  · simp only [choose,PaperTreeHeads.choose,ite_eq_left he,meaning]
    exact ⟨rfl,rfl,hb,by change 64≤512;decide,by change 0≤2;decide⟩
  · have hr := read_correct bits p records position c hm hw hp
    cases hi : position p with
    | none =>
      simp only [choose,PaperTreeHeads.choose,ite_eq_right he,meaning_charge,meaning_bind,hr,hi,meaning]
      exact ⟨rfl,rfl,hb,by change 192≤512;decide,by change 1≤2;decide⟩
    | some i =>
      by_cases ht : i≤T
      · cases hk : best with
        | none =>
          simp only [choose,PaperTreeHeads.choose,ite_eq_right he,meaning_charge,meaning_bind,hr,hi,ite_eq_left ht,meaning]
          refine ⟨rfl,rfl,?_,by change 192≤512;decide,by change 1≤2;decide⟩
          intro v hv;cases hv;exact hp
        | some b =>
          have hbr : b<2^bits := hb b hk
          have hread := read_correct bits b records position (PaperLinearPolicy.choose c records.length) hm hw hbr
          simp only [choose,PaperTreeHeads.choose,ite_eq_right he,meaning_charge,meaning_bind,hr,hi,ite_eq_left ht,hread,meaning]
          refine ⟨rfl,rfl,?_,by change 256≤512;decide,by change 2≤2;decide⟩
          split
          · intro v hv;cases hv;exact hp
          · intro v hv;cases hv;exact hbr
      · simp only [choose,PaperTreeHeads.choose,ite_eq_right he,meaning_charge,meaning_bind,hr,hi,ite_eq_right ht,meaning]
        exact ⟨rfl,rfl,hb,by change 192≤512;decide,by change 1≤2;decide⟩

def scan (width bits T y : Nat) : List Nat → Option Nat → Program width (Option Nat)
  | [],best => .halt best 64
  | p::ps,best => charge 64 (bind (choose width bits T y best p) (fun next => scan width bits T y ps next))

theorem scan_correct {width : Nat} (bits T y : Nat) (xs : List Nat) (best : Option Nat)
    (records : List Entry) (position : PositionStore.Store Nat) (c : Cursor)
    (hm : PaperPositionWordModel.Rep bits records position) (hw : 2*bits+2≤width)
    (hx : ∀ v,v∈xs → v<2^bits) (hb : PaperRowPointerDomain.Pointer bits best) :
    let view := meaning (scan width bits T y xs best) c records
    view.answer=(PaperTreeHeads.scan position T y xs best).value ∧ view.records=records ∧
      PaperRowPointerDomain.Pointer bits view.answer ∧ view.words≤1024*(xs.length+1) ∧ view.calls≤2*xs.length := by
  induction xs generalizing records c best with
  | nil => exact ⟨rfl,rfl,hb,by change 64≤1024;decide,by change 0≤0;decide⟩
  | cons p ps ih =>
    let a := meaning (choose width bits T y best p) c records
    let tail := meaning (scan width bits T y ps a.answer) a.cursor a.records
    have ha := choose_correct bits T y best p records position c hm hw (hx p List.mem_cons_self) hb
    have hp : PaperPositionWordModel.Rep bits a.records position := by rw [ha.records];exact hm
    have ht := ih (best:=a.answer) (records:=a.records) (c:=a.cursor) (hm:=hp)
      (hx:=fun v hv => hx v (List.mem_cons_of_mem _ hv)) (hb:=ha.bounded)
    simp only [scan,meaning_charge,meaning_bind]
    refine ⟨?_,ht.2.1.trans ha.records,ht.2.2.1,?_,?_⟩
    · rw [ht.1,ha.answer]
      simp only [PaperTreeHeads.scan]
    · have h1 : a.words≤512 := ha.words
      have h2 : tail.words≤1024*(ps.length+1) := ht.2.2.2.1
      change a.words+tail.words+64≤1024*((p::ps).length+1)
      simp only [List.length_cons];omega
    · have h1 : a.calls≤2 := ha.calls
      have h2 : tail.calls≤2*ps.length := ht.2.2.2.2
      change a.calls+tail.calls≤2*(p::ps).length
      simp only [List.length_cons];omega

theorem query_word_domains {width : Nat} (bits T : Nat) (position : PositionStore.Store Nat)
    (hposition : ∀ v,v<2^bits → PaperRowPointerDomain.Pointer width (position v))
    (ht : T<2^width) (v : Nat) (hv : v<2^bits) :
    T<2^width ∧ PaperRowPointerDomain.Pointer width (position v) ∧
      (PaperWordKeys.key width bits 3 0 v).val<2^width :=
  ⟨ht,hposition v hv,(PaperWordKeys.key width bits 3 0 v).isLt⟩

theorem scan_mean {width : Nat} (bits T y : Nat) (xs : List Nat) (best : Option Nat)
    (records : List Entry) (position : PositionStore.Store Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : PaperPositionWordModel.Rep bits records position) (hw : 2*bits+2≤width)
    (hx : ∀ v,v∈xs → v<2^bits) (hb : PaperRowPointerDomain.Pointer bits best)
    (_hposition : ∀ v,v<2^bits → PaperRowPointerDomain.Pointer width (position v))
    (_hT : T<2^width) (_hy : y<2^bits)
    (hroom : records.length+2*xs.length<2^(width-2)) :
    let client := scan width bits T y xs best
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 records ∧
      (run seed client (old seed)).value.1=(PaperTreeHeads.scan position T y xs best).value) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      1048576*(xs.length+1)*PaperAffineHash.samples width := by
  have hs := scan_correct bits T y xs best records position c hm hw hx hb
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (scan width bits T y xs best) old c records hd hcur (by have h := hs.2.2.2.2;omega)
  refine ⟨?_,?_⟩
  · intro seed;have h := ht.1 seed;rw [hs.2.1] at h;exact ⟨h.1,h.2.1.trans hs.1⟩
  · have hbound : (meaning (scan width bits T y xs best) c records).words+
        262144*((meaning (scan width bits T y xs best) c records).calls+1)≤1048576*(xs.length+1) := by
      have h1 := hs.2.2.2.1;have h2 := hs.2.2.2.2;omega
    exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)

end DynamicLexBFS.PaperPrefixScanWord
