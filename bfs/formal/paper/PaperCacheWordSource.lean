module
public import PaperActiveCache

@[expose] public section

namespace DynamicLexBFS.PaperCacheWordSource
open History CertificateHeap PaperVerifierMeter

theorem up_zero (heap : Heap Nat) (T i : Nat) : PaperActiveCache.ascend heap T 0 i=⟨i,64,0⟩ := by rfl

theorem up_step (heap : Heap Nat) (T fuel i : Nat) :
    PaperActiveCache.ascend heap T (fuel+1) i=
      match heap i with
      | none => ⟨i,64,1⟩
      | some node => if T≤node.born then
          let tail := PaperActiveCache.ascend heap T fuel node.parent
          ⟨tail.value,tail.words+64,tail.requests+1⟩
        else ⟨i,64,1⟩ := by
  cases hh : heap i <;> simp only [PaperActiveCache.ascend,hh]

theorem down_zero (heap : Heap Nat) (i : Nat) : PaperActiveCache.descend heap 0 i=⟨i,64,0⟩ := by rfl

theorem down_step (heap : Heap Nat) (fuel i : Nat) :
    PaperActiveCache.descend heap (fuel+1) i=
      match heap i with
      | some ⟨_,_,.branch _ _ _ right⟩ =>
          let tail := PaperActiveCache.descend heap fuel right
          ⟨tail.value,tail.words+64,tail.requests+1⟩
      | _ => ⟨i,64,1⟩ := by
  cases hh : heap i with
  | none => simp only [PaperActiveCache.descend,hh]
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data <;> simp only [PaperActiveCache.descend,hh]

theorem up_words (heap : Heap Nat) (T fuel i : Nat) :
    (PaperActiveCache.ascend heap T fuel i).words≤64*((PaperActiveCache.ascend heap T fuel i).requests+1) := by
  induction fuel generalizing i with
  | zero => exact Nat.le_refl 64
  | succ fuel ih =>
    cases hh : heap i with
    | none => simp only [up_step,hh];decide
    | some node =>
      by_cases ht : T≤node.born
      · simp only [up_step,hh,ite_eq_left ht]
        have h := ih node.parent
        change (PaperActiveCache.ascend heap T fuel node.parent).words+64≤64*((PaperActiveCache.ascend heap T fuel node.parent).requests+1+1)
        omega
      · simp only [up_step,hh,ite_eq_right ht];decide

theorem down_words (heap : Heap Nat) (fuel i : Nat) :
    (PaperActiveCache.descend heap fuel i).words≤64*((PaperActiveCache.descend heap fuel i).requests+1) := by
  induction fuel generalizing i with
  | zero => exact Nat.le_refl 64
  | succ fuel ih =>
    cases hh : heap i with
    | none => simp only [down_step,hh];decide
    | some node =>
      rcases node with ⟨parent,born,data⟩
      cases data with
      | cell cell => simp only [down_step,hh];decide
      | done v t => simp only [down_step,hh];decide
      | branch k t left right =>
        simp only [down_step,hh]
        have h := ih right
        change (PaperActiveCache.descend heap fuel right).words+64≤64*((PaperActiveCache.descend heap fuel right).requests+1+1)
        omega

end DynamicLexBFS.PaperCacheWordSource
