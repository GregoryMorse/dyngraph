module
public import PaperWholeSpaceBoundary

@[expose] public section

/-! D4: the source branches, recursive calls and copied conses determine
allocation. No invariant, allocation count or total-space budget is an input. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryLists
open PaperWholeSpacePrepare PaperWholeSpaceBoundary

theorem member_bound (y : Nat) (xs : List Nat) :
    memberAlloc y xs≤128*((BoundaryRows.member y xs).2+1) := by
  induction xs with
  | nil => change 128≤128*(1+1);omega
  | cons v rest ih =>
    by_cases hit : v=y
    · simp only [memberAlloc,BoundaryRows.member,ite_eq_left hit];omega
    · simp only [memberAlloc,BoundaryRows.member,ite_eq_right hit];omega

theorem seek_bound (y : Nat) (rows : Rows) :
    seekAlloc y rows≤128*((BoundaryRows.seek y rows).2+1) := by
  induction rows with
  | nil => change 128≤128*(1+1);omega
  | cons row rest ih =>
    have first:=member_bound y row.2
    by_cases found : (BoundaryRows.member y row.2).1=true
    · simp only [seekAlloc,BoundaryRows.seek,ite_eq_left found];omega
    · simp only [seekAlloc,BoundaryRows.seek,ite_eq_right found];omega

theorem get_bound (slot : Nat) (rows : Rows) :
    getAlloc slot rows≤128*((BoundaryRows.get slot rows).2+1) := by
  induction rows with
  | nil => change 128≤128*(1+1);omega
  | cons row rest ih =>
    rcases row with ⟨c,C⟩
    by_cases hit : slot=c
    · simp only [getAlloc,BoundaryRows.get,ite_eq_left hit];omega
    · simp only [getAlloc,BoundaryRows.get,ite_eq_right hit];omega

theorem erase_bound (y : Nat) (xs : List Nat) :
    eraseAlloc y xs≤128*((BoundaryLists.erase y xs).2+1) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    by_cases hit : v=y
    · simp only [eraseAlloc,BoundaryLists.erase,ite_eq_left hit];omega
    · simp only [eraseAlloc,BoundaryLists.erase,ite_eq_right hit];omega

theorem append_bound {α : Type} (left right : List α) :
    appendAlloc left≤128*((BoundaryLists.append left right).2+1) := by
  induction left with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    simp only [appendAlloc,BoundaryLists.append]
    omega

theorem edit_bound (ins : Bool) (y : Nat) (event : MemberLists.CellEvent Nat) :
    editAlloc ins y event≤128*((BoundaryLists.edit ins y event).2+1) := by
  cases event with
  | unsplit C =>
    have erased:=erase_bound y C
    cases ins <;> simp only [editAlloc,BoundaryLists.edit,Bool.false_eq_true,ite_false,ite_true] <;> omega
  | split H M =>
    have left:=erase_bound y H
    have right:=erase_bound y M
    have appended:=append_bound H M
    cases ins with
    | true => simp only [editAlloc,BoundaryLists.edit,ite_true];omega
    | false =>
      by_cases empty : (BoundaryLists.erase y H).1=[]
      · simp only [editAlloc,BoundaryLists.edit,Bool.false_eq_true,ite_false,ite_eq_left empty];omega
      · simp only [editAlloc,BoundaryLists.edit,Bool.false_eq_true,ite_false,ite_eq_right empty];omega

theorem drop_bound (slots : List Nat) (rows : Rows) :
    dropAlloc slots rows≤128*((BoundarySplice.drop slots rows).2+1) := by
  induction rows with
  | nil => change 128≤128*(1+1);omega
  | cons row rest ih =>
    have first:=member_bound row.1 slots
    simp only [dropAlloc,BoundarySplice.drop]
    omega

theorem replace_bound (slots : List Nat) (fresh rows : Rows) :
    replaceAlloc slots fresh rows≤128*((BoundarySplice.replace slots fresh rows).2+1) := by
  induction rows with
  | nil => change 128≤128*(1+1);omega
  | cons row rest ih =>
    have first:=member_bound row.1 slots
    have dropped:=drop_bound slots rest
    have appended:=append_bound fresh (BoundarySplice.drop slots rest).1
    by_cases hit : (BoundaryRows.member row.1 slots).1=true
    · simp only [replaceAlloc,BoundarySplice.replace,ite_eq_left hit];omega
    · simp only [replaceAlloc,BoundarySplice.replace,ite_eq_right hit];omega

end DynamicLexBFS.PaperWholeSpaceBoundaryLists
