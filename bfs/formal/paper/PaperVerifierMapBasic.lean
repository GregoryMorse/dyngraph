module
public import PaperVerifierWriteScope
public import PaperVerifierMapSource

@[expose] public section

namespace DynamicLexBFS.PaperVerifierMapBasic
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor PaperRequestProgram
open PaperVerifierWordTable PaperVerifierWriteScope

def Rep (bits tag owner : Nat) (domain : Nat → Prop) (records : List Entry) (M : RawMapCheck.Index Nat Nat) : Prop :=
  ∀ q,domain q → lookup records (pack bits tag owner q)=M q

theorem rep_after_other {width : Nat} {α : Type} (bits tag owner writtenTag writtenOwner : Nat)
    (domain : Nat → Prop) (p : Program width α) (records : List Entry) (c : Cursor) (M : RawMapCheck.Index Nat Nat)
    (hm : Rep bits tag owner domain records M) (hp : Writes (Region bits writtenTag writtenOwner) p)
    (ho : owner<2^bits) (hwo : writtenOwner<2^bits) (hd : ∀ q,domain q → q<2^bits)
    (hne : tag≠writtenTag ∨ owner≠writtenOwner) :
    Rep bits tag owner domain (meaning p c records).records M := by
  intro q hq
  rw [meaning_frame _ p records c _ hp (other_region bits writtenTag writtenOwner tag owner q hwo ho (hd q hq) hne)]
  exact hm q hq

theorem write_rep {width : Nat} (bits tag owner v : Nat) (value : Option Nat) (domain : Nat → Prop)
    (records : List Entry) (M : RawMapCheck.Index Nat Nat) (hm : Rep bits tag owner domain records M)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hv : v<2^bits)
    (hd : ∀ q,domain q → q<2^bits) (hvalue : ∀ n,value=some n → n<2^width) :
    Rep bits tag owner domain (after records (action width bits tag owner v value)) (update M v value) := by
  intro q hq
  rw [write_lookup bits tag owner v value records q hw ht ho hv (hd q hq) hvalue]
  by_cases he : q=v
  · simp only [update,ite_eq_left he]
  · simp only [update,ite_eq_right he,hm q hq]

def install (width bits tag owner : Nat) : List (Nat × Nat) → Program width Unit
  | [] => .halt () 64
  | (v,b)::rows => .ask (action width bits tag owner v (some b)) 64 (fun _ => install width bits tag owner rows)

theorem install_correct {width : Nat} (bits tag owner : Nat) (domain : Nat → Prop) (rows : List (Nat × Nat))
    (records : List Entry) (c : Cursor) (M : RawMapCheck.Index Nat Nat) (hm : Rep bits tag owner domain records M)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hd : ∀ q,domain q → q<2^bits)
    (hr : ∀ row,row∈rows → row.1<2^bits ∧ row.2<2^width) :
    let view := meaning (install width bits tag owner rows) c records
    Rep bits tag owner domain view.records (PaperVerifierMaps.install M rows).value ∧
      view.words=64*(rows.length+1) ∧ view.calls=rows.length := by
  induction rows generalizing records c M with
  | nil => exact ⟨hm,rfl,rfl⟩
  | cons row rows ih =>
    rcases row with ⟨v,b⟩
    have hv := hr (v,b) List.mem_cons_self
    let next := after records (action width bits tag owner v (some b))
    let cursor := PaperLinearPolicy.choose c next.length
    have hm' : Rep bits tag owner domain next (RawMapCheck.put M v b) :=
      write_rep bits tag owner v (some b) domain records M hm hw ht ho hv.1 hd (by intro n he;cases he;exact hv.2)
    have hs := ih (records:=next) (c:=cursor) (M:=RawMapCheck.put M v b) hm'
      (fun row hrow => hr row (List.mem_cons_of_mem (v,b) hrow))
    refine ⟨?_,?_,?_⟩
    · rw [PaperVerifierMapSource.install_cons]
      exact hs.1
    · change (meaning (install width bits tag owner rows) cursor next).words+64=64*((rows.length+1)+1)
      have h := hs.2.1;omega
    · change (meaning (install width bits tag owner rows) cursor next).calls+1=rows.length+1
      have h := hs.2.2;omega

theorem install_writes {width : Nat} (bits tag owner : Nat) (rows : List (Nat × Nat))
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hr : ∀ row,row∈rows → row.1<2^bits) :
    Writes (Region bits tag owner) (install width bits tag owner rows) := by
  induction rows with
  | nil => exact True.intro
  | cons row rows ih =>
    rcases row with ⟨v,b⟩
    exact ⟨action_region bits tag owner v (some b) hw ht ho (hr (v,b) List.mem_cons_self),
      fun _ => ih (fun row hrow => hr row (List.mem_cons_of_mem (v,b) hrow))⟩

end DynamicLexBFS.PaperVerifierMapBasic
