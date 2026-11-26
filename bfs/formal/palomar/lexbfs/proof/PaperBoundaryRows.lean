module
public import PaperCutPreparation
public import PaperRecordingSeed

@[expose] public section

/-! S03.cost/maintenance: actual held-row scans, early exits, copies and
all four boundary-list edits. No row/member traversal is a free primitive. -/
namespace DynamicLexBFS.PaperBoundaryRows
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def member (y : α) : List α → Result Bool
  | [] => ⟨false,64,0⟩
  | v::vs => if v=y then ⟨true,64,0⟩ else
      let out := member y vs
      ⟨out.value,out.words+64,out.requests⟩

theorem member_refines (y : α) (C : List α) :
    (member y C).value=(BoundaryRows.member y C).1 ∧
      units (member y C) ≤ 128*(BoundaryRows.member y C).2 := by
  induction C with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons v vs ih =>
    by_cases he : v=y
    · exact ⟨by simp only [member,BoundaryRows.member,ite_eq_left he],
        by simp only [member,BoundaryRows.member,ite_eq_left he,units]; omega⟩
    · refine ⟨by simp only [member,BoundaryRows.member,ite_eq_right he,ih.1],?_⟩
      simp only [member,BoundaryRows.member,ite_eq_right he,units]
      simp only [units] at ih
      omega

def seek (y : α) : List (Nat × List α) → Result (Option (Nat × List α))
  | [] => ⟨none,64,0⟩
  | row::rest =>
    let test := member y row.2
    if test.value then ⟨some row,test.words+64,test.requests⟩ else
      let out := seek y rest
      ⟨out.value,test.words+out.words+64,test.requests+out.requests⟩

theorem seek_refines (y : α) (rows : List (Nat × List α)) :
    (seek y rows).value=(BoundaryRows.seek y rows).1 ∧
      units (seek y rows) ≤ 256*(BoundaryRows.seek y rows).2 := by
  induction rows with
  | nil => exact ⟨rfl,by change 64 ≤ 256; decide⟩
  | cons row rest ih =>
    have ht := member_refines y row.2
    by_cases hb : (BoundaryRows.member y row.2).1=true
    · refine ⟨by simp only [seek,ht.1,BoundaryRows.seek,ite_eq_left hb],?_⟩
      simp only [seek,ht.1,BoundaryRows.seek,ite_eq_left hb,units]
      simp only [units] at ht
      omega
    · refine ⟨by simp only [seek,ht.1,BoundaryRows.seek,ite_eq_right hb,ih.1],?_⟩
      simp only [seek,ht.1,BoundaryRows.seek,ite_eq_right hb,units]
      simp only [units] at ht ih
      omega

def get (slot : Nat) : List (Nat × List α) → Result (List α)
  | [] => ⟨[],64,0⟩
  | (c,C)::rest => if slot=c then ⟨C,64,0⟩ else
      let out := get slot rest
      ⟨out.value,out.words+64,out.requests⟩

omit [DecidableEq α] in
theorem get_refines (slot : Nat) (rows : List (Nat × List α)) :
    (get slot rows).value=(BoundaryRows.get slot rows).1 ∧
      units (get slot rows) ≤ 128*(BoundaryRows.get slot rows).2 := by
  induction rows with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons row rest ih =>
    rcases row with ⟨c,C⟩
    by_cases he : slot=c
    · exact ⟨by simp only [get,BoundaryRows.get,ite_eq_left he],
        by simp only [get,BoundaryRows.get,ite_eq_left he,units]; omega⟩
    · refine ⟨by simp only [get,BoundaryRows.get,ite_eq_right he,ih.1],?_⟩
      simp only [get,BoundaryRows.get,ite_eq_right he,units]
      simp only [units] at ih
      omega

def append {β : Type} : List β → List β → Result (List β)
  | [],right => ⟨right,64,0⟩
  | v::vs,right =>
    let out := append vs right
    ⟨v::out.value,out.words+64,out.requests⟩

omit [DecidableEq α] in
theorem append_refines {β : Type} (left right : List β) :
    (append left right).value=(BoundaryLists.append left right).1 ∧
      units (append left right) ≤ 128*(BoundaryLists.append left right).2+64 := by
  induction left with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    refine ⟨by simp only [append,BoundaryLists.append,ih.1],?_⟩
    simp only [append,BoundaryLists.append,units]
    simp only [units] at ih
    omega

theorem erase_normalizes (y : α) (C : List α) :
    units (PaperRecordingSeed.erase y C) ≤ 128*(BoundaryLists.erase y C).2+64 := by
  induction C with
  | nil => change 64 ≤ 64; decide
  | cons v vs ih =>
    by_cases he : v=y
    · simp only [PaperRecordingSeed.erase,BoundaryLists.erase,ite_eq_left he,units]; omega
    · simp only [PaperRecordingSeed.erase,BoundaryLists.erase,ite_eq_right he,units]
      simp only [units] at ih
      omega

def edit (ins : Bool) (y : α) : MemberLists.CellEvent α → Result (MemberLists.CellEvent α)
  | .unsplit C =>
    if ins then
      let removed := PaperRecordingSeed.erase y C
      ⟨.split [y] removed.value,removed.words+64,removed.requests⟩
    else ⟨.unsplit C,64,0⟩
  | .split H M =>
    if ins then
      let removed := PaperRecordingSeed.erase y M
      ⟨.split (y::H) removed.value,removed.words+64,removed.requests⟩
    else
      let removed := PaperRecordingSeed.erase y H
      if removed.value=[] then
        let merged := append H M
        ⟨.unsplit merged.value,removed.words+merged.words+64,removed.requests+merged.requests⟩
      else ⟨.split removed.value (y::M),removed.words+64,removed.requests⟩

theorem edit_refines (ins : Bool) (y : α) (event : MemberLists.CellEvent α) :
    (edit ins y event).value=(BoundaryLists.edit ins y event).1 ∧
      units (edit ins y event) ≤ 512*(BoundaryLists.edit ins y event).2+64 := by
  cases event with
  | unsplit C =>
    have he := (PaperRecordingSeed.erase_refines y C).1
    have hn := erase_normalizes y C
    cases ins <;> refine ⟨?_,?_⟩
    · rfl
    · change 64 ≤ 512+64; decide
    · simp only [edit,BoundaryLists.edit,ite_true,he]
    · simp only [edit,BoundaryLists.edit,ite_true,units]
      simp only [units] at hn
      omega
  | split H M =>
    cases ins with
    | true =>
      have he := (PaperRecordingSeed.erase_refines y M).1
      have hn := erase_normalizes y M
      refine ⟨by simp only [edit,BoundaryLists.edit,ite_true,he],?_⟩
      simp only [edit,BoundaryLists.edit,ite_true,units]
      simp only [units] at hn
      omega
    | false =>
      have he := (PaperRecordingSeed.erase_refines y H).1
      have hn := erase_normalizes y H
      have ha := append_refines H M
      by_cases hb : (BoundaryLists.erase y H).1=[]
      · refine ⟨?_,?_⟩
        · simp only [edit,BoundaryLists.edit,Bool.false_eq_true,ite_false,he,ite_eq_left hb,ha.1]
        · simp only [edit,BoundaryLists.edit,Bool.false_eq_true,ite_false,he,ite_eq_left hb,units]
          simp only [units] at hn ha
          omega
      · refine ⟨?_,?_⟩
        · simp only [edit,BoundaryLists.edit,Bool.false_eq_true,ite_false,he,ite_eq_right hb]
        · simp only [edit,BoundaryLists.edit,Bool.false_eq_true,ite_false,he,ite_eq_right hb,units]
          simp only [units] at hn
          omega

end DynamicLexBFS.PaperBoundaryRows
