module
public import PaperVerifierWriteScope

@[expose] public section

/-! Execute a finite map initialization sweep. Missing entries are erased;
count entries can be explicitly zeroed. Every visited key is charged. -/
namespace DynamicLexBFS.PaperVerifierMapInit
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperRequestProgram
open PaperVerifierWordTable PaperVerifierWriteScope

def sweep (width bits tag owner : Nat) (value : Option Nat) : List Nat → Program width Unit
  | [] => .halt () 64
  | v::vs => .ask (action width bits tag owner v value) 64 (fun _ => sweep width bits tag owner value vs)

theorem sweep_correct {width : Nat} (bits tag owner : Nat) (value : Option Nat) (L : List Nat)
    (records : List Entry) (c : Cursor) (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hb : ∀ v,v∈L → v<2^bits) (hvalue : ∀ n,value=some n → n<2^width) :
    let view := meaning (sweep width bits tag owner value L) c records
    (view.words=64*(L.length+1) ∧ view.calls=L.length) ∧
      ∀ q,q<2^bits → lookup view.records (pack bits tag owner q)=
        if q∈L then value else lookup records (pack bits tag owner q) := by
  induction L generalizing records c with
  | nil =>
    refine ⟨⟨rfl,rfl⟩,?_⟩
    intro q hq
    simp only [List.not_mem_nil,ite_false] <;> rfl
  | cons v vs ih =>
    let next := after records (action width bits tag owner v value)
    let cursor := PaperLinearPolicy.choose c next.length
    have hs := ih (records:=next) (c:=cursor) (fun q hq => hb q (List.mem_cons_of_mem v hq))
    refine ⟨⟨?_,?_⟩,?_⟩
    · change (meaning (sweep width bits tag owner value vs) cursor next).words+64=64*((vs.length+1)+1)
      have h := hs.1.1;omega
    · change (meaning (sweep width bits tag owner value vs) cursor next).calls+1=vs.length+1
      have h := hs.1.2;omega
    · intro q hq
      change lookup (meaning (sweep width bits tag owner value vs) cursor next).records (pack bits tag owner q)=_
      rw [hs.2 q hq,write_lookup bits tag owner v value records q hw ht ho (hb v List.mem_cons_self) hq hvalue]
      by_cases he : q=v
      · subst q;simp [List.mem_cons]
      · by_cases hm : q∈vs <;> simp [List.mem_cons,hm,he]

theorem sweep_writes {width : Nat} (bits tag owner : Nat) (value : Option Nat) (L : List Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hb : ∀ v,v∈L → v<2^bits) :
    Writes (Region bits tag owner) (sweep width bits tag owner value L) := by
  induction L with
  | nil => exact True.intro
  | cons v vs ih => exact ⟨action_region bits tag owner v value hw ht ho (hb v List.mem_cons_self),
      fun _ => ih (fun q hq => hb q (List.mem_cons_of_mem v hq))⟩

end DynamicLexBFS.PaperVerifierMapInit
