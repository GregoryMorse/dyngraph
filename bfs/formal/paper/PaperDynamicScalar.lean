module
public import PaperRowReadJoin
public import PaperTreeEdits

@[expose] public section

namespace DynamicLexBFS.PaperDynamicScalar
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor
open PaperRequestProgram PaperRequestBind

inductive Field where | parent | level | present | visited | done | boundary
  deriving DecidableEq

def code : Field → Nat
  | .parent => 0 | .level => 1 | .present => 2 | .visited => 3 | .done => 4 | .boundary => 5

theorem code_bound (f : Field) : code f<8 := by cases f <;> decide

theorem code_injective (f g : Field) (h : code f=code g) : f=g := by
  cases f <;> cases g <;> simp_all [code]

abbrev Store := Field → Nat → Option Nat

def put (state : Store) (f : Field) (v : Nat) (value : Option Nat) : Store :=
  fun g q => if g=f ∧ q=v then value else state g q

def Rep (bits : Nat) (records : List Entry) (state : Store) : Prop :=
  ∀ f v,v<2^bits → lookup records (pack bits 8 (code f) v)=state f v

def Closed (bits : Nat) (state : Store) : Prop :=
  ∀ f v n,v<2^bits → state f v=some n → n<2^bits

def action (width bits : Nat) (f : Field) (v : Nat) (value : Option Nat) :=
  edit width (key width bits 8 (code f) v) value

def read (width bits : Nat) (f : Field) (v : Nat) : Program width (Option Nat) :=
  .ask (.get (key width bits 8 (code f) v)) 64 (fun answer => .halt answer 0)

def write (width bits : Nat) (f : Field) (v : Nat) (value : Option Nat) : Program width Unit :=
  .ask (action width bits f v value) 64 (fun _ => .halt () 0)

theorem read_correct {width : Nat} (bits : Nat) (f : Field) (v : Nat) (records : List Entry)
    (state : Store) (c : Cursor) (hm : Rep bits records state)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hv : v<2^bits) :
    meaning (read width bits f v) c records=
      ⟨state f v,records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  have hf : code f<2^bits := Nat.lt_of_lt_of_le (code_bound f)
    (Nat.pow_le_pow_right (by decide : 1≤2) hb)
  simp only [read,meaning]
  change (⟨lookup records (key width bits 8 (code f) v).val,records,PaperLinearPolicy.choose c records.length,64,1⟩ : View (Option Nat))=_
  rw [key_value width 4 bits 8 (code f) v (by decide) hf hv hw,hm f v hv]

theorem put_closed (bits : Nat) (state : Store) (f : Field) (v : Nat) (value : Option Nat)
    (hc : Closed bits state) (hv : ∀ n,value=some n → n<2^bits) : Closed bits (put state f v value) := by
  intro g q n hq he
  by_cases h : g=f ∧ q=v
  · simp only [put,ite_eq_left h] at he;exact hv n he
  · simp only [put,ite_eq_right h] at he;exact hc g q n hq he

theorem write_correct {width : Nat} (bits : Nat) (f : Field) (v : Nat) (value : Option Nat)
    (records : List Entry) (state : Store) (c : Cursor) (hm : Rep bits records state)
    (hc : Closed bits state) (hw : 2*bits+4≤width) (hb : 3≤bits) (hv : v<2^bits)
    (hn : ∀ n,value=some n → n<2^bits) :
    Rep bits (meaning (write width bits f v value) c records).records (put state f v value) ∧
      Closed bits (put state f v value) ∧
      (meaning (write width bits f v value) c records).words=64 ∧
      (meaning (write width bits f v value) c records).calls=1 := by
  have hf (g : Field) : code g<2^bits := Nat.lt_of_lt_of_le (code_bound g)
    (Nat.pow_le_pow_right (by decide : 1≤2) hb)
  have hvalue : ∀ n,value=some n → n<2^width := fun n he =>
    Nat.lt_of_lt_of_le (hn n he) (Nat.pow_le_pow_right (by decide : 1≤2) (by omega))
  refine ⟨?_,put_closed bits state f v value hc hn,rfl,rfl⟩
  intro g q hq
  change lookup (after records (action width bits f v value)) (pack bits 8 (code g) q)=_
  rw [action,edit_lookup records _ value hvalue,
    key_value width 4 bits 8 (code f) v (by decide) (hf f) hv hw]
  have he : pack bits 8 (code g) q=pack bits 8 (code f) v ↔ g=f ∧ q=v := by
    constructor
    · intro h
      have h' := pack_injective bits 8 (code g) q 8 (code f) v (hf g) hq (hf f) hv h
      exact ⟨code_injective g f h'.2.1,h'.2.2⟩
    · rintro ⟨rfl,rfl⟩;rfl
  simp only [update,he,put,hm g q hq]

theorem write_frame {width : Nat} (bits : Nat) (f : Field) (v : Nat) (value : Option Nat)
    (records : List Entry) (query : Nat) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (hv : v<2^bits) (hn : ∀ n,value=some n → n<2^bits)
    (hq : query≠pack bits 8 (code f) v) :
    lookup (after records (action width bits f v value)) query=lookup records query := by
  have hf : code f<2^bits := Nat.lt_of_lt_of_le (code_bound f)
    (Nat.pow_le_pow_right (by decide : 1≤2) hb)
  have hvalue : ∀ n,value=some n → n<2^width := fun n he =>
    Nat.lt_of_lt_of_le (hn n he) (Nat.pow_le_pow_right (by decide : 1≤2) (by omega))
  rw [action,edit_lookup records _ value hvalue,
    key_value width 4 bits 8 (code f) v (by decide) hf hv hw]
  exact update_other _ _ _ _ hq

def encode (flag : Bool) : Option Nat := if flag then some 1 else none

def project (tree : CircularTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat) : Store
  | .parent => tree.parent | .level => tree.level | .present => fun v => encode (tree.present v)
  | .visited => fun v => encode (visited v) | .done => fun v => encode (done v) | .boundary => bounds

theorem put_field (state : Store) (f : Field) (v : Nat) (value : Option Nat) (g : Field) (h : g≠f) :
    put state f v value g=state g := by
  funext q;simp only [put,h,false_and,ite_false]

theorem read_mean {width : Nat} (bits : Nat) (f : Field) (v : Nat) (records : List Entry)
    (state : Store) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hw : 2*bits+4≤width) (hb : 3≤bits) (hv : v<2^bits)
    (hroom : records.length+1<2^(width-2)) :
    (∀ seed,PaperLinearDictionary.Model seed (run seed (read width bits f v) (old seed)).value.2 records ∧
      (run seed (read width bits f v) (old seed)).value.1=state f v) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed (read width bits f v) (old seed)))≤
      1048576*PaperAffineHash.samples width := by
  have hs := read_correct bits f v records state c hm hw hb hv
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (read width bits f v) old c records hd hcur (by rw [hs];exact hroom)
  refine ⟨?_,?_⟩
  · intro seed;have h := ht.1 seed;rw [hs] at h;exact ⟨h.1,h.2.1⟩
  · have h := ht.2;rw [hs] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right (PaperAffineHash.samples width) (by omega : 64+262144*(1+1)≤1048576))

theorem write_mean {width : Nat} (bits : Nat) (f : Field) (v : Nat) (value : Option Nat)
    (records : List Entry) (state : Store) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (hv : v<2^bits) (hn : ∀ n,value=some n → n<2^bits) (hroom : records.length+1<2^(width-2)) :
    let client := write width bits f v value
    Rep bits (meaning client c records).records (put state f v value) ∧ Closed bits (put state f v value) ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 (meaning client c records).records) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      1048576*PaperAffineHash.samples width := by
  have hs := write_correct bits f v value records state c hm hc hw hb hv hn
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (write width bits f v value) old c records hd hcur (by rw [hs.2.2.2];exact hroom)
  refine ⟨hs.1,hs.2.1,fun seed => (ht.1 seed).1,?_⟩
  have hbound : (meaning (write width bits f v value) c records).words+
      262144*((meaning (write width bits f v value) c records).calls+1)≤1048576 := by
    rw [hs.2.2.1,hs.2.2.2];omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)

end DynamicLexBFS.PaperDynamicScalar
