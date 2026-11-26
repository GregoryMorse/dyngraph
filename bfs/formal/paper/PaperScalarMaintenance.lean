module
public import PaperDynamicScalar

@[expose] public section

namespace DynamicLexBFS.PaperScalarMaintenance
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind PaperDynamicScalar

def metadata (width bits v : Nat) (parent level : Option Nat) (present : Bool) : Program width Unit :=
  bind (write width bits .parent v parent) (fun _ =>
    bind (write width bits .level v level) (fun _ => write width bits .present v (encode present)))

def metadataSource (state : Store) (v : Nat) (parent level : Option Nat) (present : Bool) : Store :=
  put (put (put state .parent v parent) .level v level) .present v (encode present)

theorem metadata_correct {width : Nat} (bits v : Nat) (parent level : Option Nat) (present : Bool)
    (records : List Entry) (state : Store) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hv : v<2^bits)
    (hp : ∀ n,parent=some n → n<2^bits) (hl : ∀ n,level=some n → n<2^bits) :
    Rep bits (meaning (metadata width bits v parent level present) c records).records
      (metadataSource state v parent level present) ∧ Closed bits (metadataSource state v parent level present) ∧
      (meaning (metadata width bits v parent level present) c records).words=192 ∧
      (meaning (metadata width bits v parent level present) c records).calls=3 := by
  have hf : ∀ n,encode present=some n → n<2^bits := by
    cases present <;> simp only [encode,Bool.false_eq_true,ite_false,ite_true] <;>
      intro n he <;> cases he
    have h := Nat.pow_le_pow_right (by decide : 1≤2) hb;omega
  let a := meaning (write width bits .parent v parent) c records
  have ha := write_correct bits .parent v parent records state c hm hc hw hb hv hp
  let b := meaning (write width bits .level v level) a.cursor a.records
  let d := meaning (write width bits .present v (encode present)) b.cursor b.records
  have hb' := write_correct bits .level v level a.records (put state .parent v parent) a.cursor ha.1 ha.2.1 hw hb hv hl
  have hd := write_correct bits .present v (encode present) b.records (put (put state .parent v parent) .level v level)
    b.cursor hb'.1 hb'.2.1 hw hb hv hf
  simp only [metadata,meaning_bind]
  refine ⟨hd.1,hd.2.1,?_,?_⟩
  · have h1 : a.words=64 := ha.2.2.1
    have h2 : b.words=64 := hb'.2.2.1
    have h3 : d.words=64 := hd.2.2.1
    change a.words+(b.words+d.words)=192
    omega
  · have h1 : a.calls=1 := ha.2.2.2
    have h2 : b.calls=1 := hb'.2.2.2
    have h3 : d.calls=1 := hd.2.2.2
    change a.calls+(b.calls+d.calls)=3
    omega

def nodeSource (ins : Bool) (state : Store) (r v : Nat) : Store :=
  if ins then metadataSource state v (some r) (some ((state .level r).getD 0+1)) true
  else metadataSource state v none none false

def node (width bits : Nat) (ins : Bool) (r v : Nat) : Program width Unit :=
  if ins then charge 64 (bind (read width bits .level r) (fun level =>
    metadata width bits v (some r) (some (level.getD 0+1)) true))
  else charge 64 (metadata width bits v none none false)

theorem node_correct {width : Nat} (bits : Nat) (ins : Bool) (r v : Nat) (records : List Entry)
    (state : Store) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hv : v<2^bits)
    (hlevel : (state .level r).getD 0+1<2^bits) :
    Rep bits (meaning (node width bits ins r v) c records).records (nodeSource ins state r v) ∧
      Closed bits (nodeSource ins state r v) ∧
      (meaning (node width bits ins r v) c records).words≤1024 ∧
      (meaning (node width bits ins r v) c records).calls≤4 := by
  cases ins with
  | true =>
    have hread := read_correct bits .level r records state c hm hw hb hr
    have ht := metadata_correct bits v (some r) (some ((state .level r).getD 0+1)) true records state
      (PaperLinearPolicy.choose c records.length) hm hc hw hb hv (by intro n he;cases he;exact hr)
      (by intro n he;cases he;exact hlevel)
    simp only [node,nodeSource,ite_true,meaning_charge,meaning_bind,hread]
    refine ⟨ht.1,ht.2.1,?_,?_⟩
    · have h := ht.2.2.1;omega
    · have h := ht.2.2.2;omega
  | false =>
    have ht := metadata_correct bits v none none false records state c hm hc hw hb hv
      (by intro n he;cases he) (by intro n he;cases he)
    simp only [node,nodeSource,Bool.false_eq_true,ite_false,meaning_charge]
    refine ⟨ht.1,ht.2.1,?_,?_⟩
    · have h := ht.2.2.1;omega
    · have h := ht.2.2.2;omega

theorem node_project (ins : Bool) (tree : CircularTree.State Nat) (visited done : Nat → Bool)
    (bounds : Nat → Option Nat) (r v : Nat) :
    nodeSource ins (project tree visited done bounds) r v=
      project (if ins then (PaperTreeEdits.addNode r tree v).value else (PaperTreeEdits.removeNode r tree v).value)
        visited done bounds := by
  funext f q
  by_cases h : q=v <;> cases ins <;> cases f <;>
    simp [nodeSource,metadataSource,PaperDynamicScalar.put,project,PaperTreeEdits.addNode,
      PaperTreeEdits.removeNode,OwnedChildOwners.writeParent,VirtualTree.writeFlag,h,encode]

theorem node_mean {width : Nat} (bits : Nat) (ins : Bool) (r v : Nat) (records : List Entry)
    (state : Store) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (hr : r<2^bits) (hv : v<2^bits) (hlevel : (state .level r).getD 0+1<2^bits)
    (hroom : records.length+4<2^(width-2)) :
    let client := node width bits ins r v
    Rep bits (meaning client c records).records (nodeSource ins state r v) ∧ Closed bits (nodeSource ins state r v) ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 (meaning client c records).records) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤4194304*PaperAffineHash.samples width := by
  have hs := node_correct bits ins r v records state c hm hc hw hb hr hv hlevel
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (node width bits ins r v) old c records hd hcur (by have h := hs.2.2.2;omega)
  refine ⟨hs.1,hs.2.1,fun seed => (ht.1 seed).1,?_⟩
  have hbound : (meaning (node width bits ins r v) c records).words+
      262144*((meaning (node width bits ins r v) c records).calls+1)≤4194304 := by
    have h1 := hs.2.2.1;have h2 := hs.2.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)

def marks (width bits : Nat) (f : Field) (flag : Bool) : List Nat → Program width Unit
  | [] => .halt () 64
  | v::vs => charge 64 (bind (write width bits f v (encode flag)) (fun _ => marks width bits f flag vs))

def marked (state : Store) (f : Field) (flag : Bool) (xs : List Nat) : Store :=
  xs.foldl (fun acc v => put acc f v (encode flag)) state

theorem marks_correct {width : Nat} (bits : Nat) (f : Field) (flag : Bool) (xs : List Nat)
    (records : List Entry) (state : Store) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hv : ∀ v,v∈xs → v<2^bits) :
    Rep bits (meaning (marks width bits f flag xs) c records).records (marked state f flag xs) ∧
      Closed bits (marked state f flag xs) ∧
      (meaning (marks width bits f flag xs) c records).words=128*xs.length+64 ∧
      (meaning (marks width bits f flag xs) c records).calls=xs.length := by
  induction xs generalizing records state c with
  | nil => exact ⟨hm,hc,rfl,rfl⟩
  | cons v vs ih =>
    have hflag : ∀ n,encode flag=some n → n<2^bits := by
      cases flag <;> simp only [encode,Bool.false_eq_true,ite_false,ite_true] <;>
        intro n he <;> cases he
      have h := Nat.pow_le_pow_right (by decide : 1≤2) hb;omega
    let a := meaning (write width bits f v (encode flag)) c records
    let tail := meaning (marks width bits f flag vs) a.cursor a.records
    have ha := write_correct bits f v (encode flag) records state c hm hc hw hb (hv v List.mem_cons_self) hflag
    have ht := ih a.records (put state f v (encode flag)) a.cursor ha.1 ha.2.1
      (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    simp only [marks,meaning_charge,meaning_bind,marked,List.foldl_cons]
    refine ⟨ht.1,ht.2.1,?_,?_⟩
    · have h1 : a.words=64 := ha.2.2.1
      have h2 : tail.words=128*vs.length+64 := ht.2.2.1
      change a.words+tail.words+64=128*((v::vs).length)+64
      simp only [List.length_cons];omega
    · have h1 : a.calls=1 := ha.2.2.2
      have h2 : tail.calls=vs.length := ht.2.2.2
      change a.calls+tail.calls=(v::vs).length
      simp only [List.length_cons];omega

theorem marked_frame (state : Store) (f g : Field) (flag : Bool) (xs : List Nat) (h : g≠f) :
    marked state f flag xs g=state g := by
  induction xs generalizing state with
  | nil => rfl
  | cons v vs ih =>
    change marked (put state f v (encode flag)) f flag vs g=state g
    rw [ih,put_field state f v (encode flag) g h]

theorem marks_mean {width : Nat} (bits : Nat) (f : Field) (flag : Bool) (xs : List Nat)
    (records : List Entry) (state : Store) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcur : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (hv : ∀ v,v∈xs → v<2^bits) (hroom : records.length+xs.length<2^(width-2)) :
    let client := marks width bits f flag xs
    Rep bits (meaning client c records).records (marked state f flag xs) ∧ Closed bits (marked state f flag xs) ∧
    (∀ seed,PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 (meaning client c records).records) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      1048576*(xs.length+1)*PaperAffineHash.samples width := by
  have hs := marks_correct bits f flag xs records state c hm hc hw hb hv
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (marks width bits f flag xs) old c records hd hcur (by rw [hs.2.2.2];exact hroom)
  refine ⟨hs.1,hs.2.1,fun seed => (ht.1 seed).1,?_⟩
  have hbound : (meaning (marks width bits f flag xs) c records).words+
      262144*((meaning (marks width bits f flag xs) c records).calls+1)≤1048576*(xs.length+1) := by
    rw [hs.2.2.1,hs.2.2.2];omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)

end DynamicLexBFS.PaperScalarMaintenance
