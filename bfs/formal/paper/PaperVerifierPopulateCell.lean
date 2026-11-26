module
public import PaperVerifierPopulateModel

@[expose] public section

namespace DynamicLexBFS.PaperVerifierPopulateCell
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable PaperVerifierPopulateModel

def install (width bits tag leafOwner i : Nat) : List Nat → Program width Unit
  | [] => .halt () 64
  | v::vs => bind (write width bits tag leafOwner v (some i)) (fun _ => install width bits tag leafOwner i vs)

theorem install_correct {width : Nat} (bits tag leafOwner restOwner i : Nat) (C : List Nat) (leafDomain restDomain : Nat → Prop)
    (records : List Entry) (c : Cursor) (M : CandidatePopulate.Maps Nat) (hm : Rep bits tag leafOwner restOwner leafDomain restDomain records M)
    (hw : 2*bits+3≤width) (ht : tag<8) (hl : leafOwner<2^bits) (hr : restOwner<2^bits) (hne : leafOwner≠restOwner)
    (hd : ∀ q,leafDomain q → q<2^bits) (he : ∀ q,restDomain q → q<2^bits)
    (hi : i<2^bits) (hc : ∀ v,v∈C → v<2^bits) :
    let view := meaning (install width bits tag leafOwner i C) c records
    Rep bits tag leafOwner restOwner leafDomain restDomain view.records ⟨(PaperVerifierMaps.installCell M.leaf i C).value,M.rest⟩ ∧
      view.words=64*(C.length+1) ∧ view.calls=C.length := by
  induction C generalizing records c M with
  | nil => exact ⟨hm,rfl,rfl⟩
  | cons v vs ih =>
    let first := meaning (write width bits tag leafOwner v (some i)) c records
    have hm' := leaf_write bits tag leafOwner restOwner v i leafDomain restDomain records c M hm hw ht hl hr hne hd he (hc v List.mem_cons_self) hi
    have hs := ih (records:=first.records) (c:=first.cursor) (M:=⟨RawMapCheck.put M.leaf v i,M.rest⟩) hm'
      (fun q hq => hc q (List.mem_cons_of_mem v hq))
    simp only [install,meaning_bind,write_meaning]
    refine ⟨?_,?_,?_⟩
    · rw [PaperVerifierPopulateSource.cell_cons]
      exact hs.1
    · have h := hs.2.1
      change 64+(meaning (install width bits tag leafOwner i vs) first.cursor first.records).words=64*((vs.length+1)+1)
      omega
    · have h := hs.2.2
      change 1+(meaning (install width bits tag leafOwner i vs) first.cursor first.records).calls=vs.length+1
      omega

end DynamicLexBFS.PaperVerifierPopulateCell
