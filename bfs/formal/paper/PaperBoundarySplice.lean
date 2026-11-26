module
public import PaperBoundaryRows

@[expose] public section

/-! Actual affected-row removal/replacement. Membership, survivor conses
and copying the fresh row list all pay for their executed traversals. -/
namespace DynamicLexBFS.PaperBoundarySplice
open PaperVerifierMeter
variable {α : Type}

def drop (slots : List Nat) : List (Nat × List α) → Result (List (Nat × List α))
  | [] => ⟨[],64,0⟩
  | row::rest =>
    let test := PaperBoundaryRows.member row.1 slots
    let out := drop slots rest
    ⟨if test.value then out.value else row::out.value,
      test.words+out.words+64,test.requests+out.requests⟩

theorem drop_refines (slots : List Nat) (rows : List (Nat × List α)) :
    (drop slots rows).value=(BoundarySplice.drop slots rows).1 ∧
      units (drop slots rows) ≤ 256*(BoundarySplice.drop slots rows).2+64 := by
  induction rows with
  | nil => exact ⟨rfl,by change 64 ≤ 320; decide⟩
  | cons row rest ih =>
    have ht := PaperBoundaryRows.member_refines row.1 slots
    refine ⟨by simp only [drop,BoundarySplice.drop,ht.1,ih.1],?_⟩
    simp only [drop,BoundarySplice.drop,units]
    simp only [units] at ht ih
    omega

def replace (slots : List Nat) (fresh : List (Nat × List α)) :
    List (Nat × List α) → Result (List (Nat × List α))
  | [] => ⟨[],64,0⟩
  | row::rest =>
    let test := PaperBoundaryRows.member row.1 slots
    if test.value then
      let tail := drop slots rest
      let out := PaperBoundaryRows.append fresh tail.value
      ⟨out.value,test.words+tail.words+out.words+64,test.requests+tail.requests+out.requests⟩
    else
      let out := replace slots fresh rest
      ⟨row::out.value,test.words+out.words+64,test.requests+out.requests⟩

theorem replace_refines (slots : List Nat) (fresh rows : List (Nat × List α)) :
    (replace slots fresh rows).value=(BoundarySplice.replace slots fresh rows).1 ∧
      units (replace slots fresh rows) ≤ 512*(BoundarySplice.replace slots fresh rows).2+64 := by
  induction rows with
  | nil => exact ⟨rfl,by change 64 ≤ 576; decide⟩
  | cons row rest ih =>
    have ht := PaperBoundaryRows.member_refines row.1 slots
    by_cases hb : (BoundaryRows.member row.1 slots).1=true
    · have hd := drop_refines slots rest
      have ha := PaperBoundaryRows.append_refines fresh (BoundarySplice.drop slots rest).1
      refine ⟨?_,?_⟩
      · simp only [replace,ht.1,ite_eq_left hb,hd.1,ha.1,BoundarySplice.replace]
      · simp only [replace,ht.1,ite_eq_left hb,hd.1,BoundarySplice.replace,units]
        simp only [units] at ht hd ha
        omega
    · refine ⟨?_,?_⟩
      · simp only [replace,ht.1,ite_eq_right hb,ih.1,BoundarySplice.replace]
      · simp only [replace,ht.1,ite_eq_right hb,BoundarySplice.replace,units]
        simp only [units] at ht ih
        omega

end DynamicLexBFS.PaperBoundarySplice
