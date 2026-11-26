module
public import PaperVerifierWordTable

@[expose] public section

/-! Reset exactly the queried key lists, including duplicates. No global
zero-table premise, fresh namespace or uncharged whole-table clear is used. -/
namespace DynamicLexBFS.PaperVerifierWordReset
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable

def reset (width bits tag owner : Nat) : List Nat → Program width Unit
  | [] => .halt () 64
  | v::vs => .ask (action width bits tag owner v (some 0)) 64 (fun _ => reset width bits tag owner vs)

theorem reset_correct {width : Nat} (bits tag owner : Nat) (L : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hb : ∀ v,v∈L → v<2^bits) :
    let view := meaning (reset width bits tag owner L) c records
    (view.words=64*(L.length+1) ∧ view.calls=L.length) ∧
      ∀ q,q<2^bits → lookup view.records (pack bits tag owner q)=
        if q∈L then some 0 else lookup records (pack bits tag owner q) := by
  induction L generalizing c records with
  | nil =>
    refine ⟨⟨rfl,rfl⟩,?_⟩
    intro q hq
    simp only [List.not_mem_nil,ite_false] <;> rfl
  | cons v vs ih =>
    let next := after records (action width bits tag owner v (some 0))
    let cursor := PaperLinearPolicy.choose c next.length
    have htail := ih (records:=next) (c:=cursor) (fun q hq => hb q (List.mem_cons_of_mem v hq))
    refine ⟨⟨?_,?_⟩,?_⟩
    · change (meaning (reset width bits tag owner vs) cursor next).words+64=64*((vs.length+1)+1)
      have h := htail.1.1;omega
    · change (meaning (reset width bits tag owner vs) cursor next).calls+1=vs.length+1
      have h := htail.1.2;omega
    · intro q hq
      change lookup (meaning (reset width bits tag owner vs) cursor next).records (pack bits tag owner q)=_
      rw [htail.2 q hq,write_lookup bits tag owner v (some 0) records q hw ht ho (hb v List.mem_cons_self) hq
        (by intro n he;cases he;exact Nat.two_pow_pos width)]
      by_cases he : q=v
      · subst q;simp [List.mem_cons]
      · by_cases hm : q∈vs <;> simp [List.mem_cons,hm,he]

def both (width bits tag owner : Nat) (C D : List Nat) : Program width Unit :=
  charge 64 (bind (reset width bits tag owner C) (fun _ => reset width bits tag owner D))

theorem both_correct {width : Nat} (bits tag owner : Nat) (C D : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hc : ∀ v,v∈C → v<2^bits) (hd : ∀ v,v∈D → v<2^bits) :
    let view := meaning (both width bits tag owner C D) c records
    Counts bits tag owner (fun q => q∈C ∨ q∈D) view.records (fun _ => 0) ∧
      view.words=64*(C.length+D.length+3) ∧ view.calls=C.length+D.length := by
  let first := meaning (reset width bits tag owner C) c records
  let second := meaning (reset width bits tag owner D) first.cursor first.records
  have hf := reset_correct bits tag owner C records c hw ht ho hc
  have hs := reset_correct bits tag owner D first.records first.cursor hw ht ho hd
  simp only [both,meaning_charge,meaning_bind]
  refine ⟨?_,?_,?_⟩
  · intro q hq
    have hword : q<2^bits := hq.elim (hc q) (hd q)
    change lookup second.records (pack bits tag owner q)=some 0
    rw [hs.2 q hword,hf.2 q hword]
    rcases hq with hq | hq <;> simp only [hq,ite_true,ite_self]
  · change first.words+second.words+64=64*(C.length+D.length+3)
    have hfw : first.words=64*(C.length+1) := hf.1.1
    have hsw : second.words=64*(D.length+1) := hs.1.1
    omega
  · change first.calls+second.calls=C.length+D.length
    have hfc : first.calls=C.length := hf.1.2
    have hsc : second.calls=D.length := hs.1.2
    omega

end DynamicLexBFS.PaperVerifierWordReset
