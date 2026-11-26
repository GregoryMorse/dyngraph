module
public import BoundaryFork

@[expose] public section

/-! Count the actual held-list operations used by boundary surgery. These
procedures inspect only their supplied cell members, never the certificate
tree or the retained prefix. Their outputs equal the existing list rules. -/
namespace DynamicLexBFS.BoundaryLists
variable {α : Type} [DecidableEq α]

def erase (y : α) : List α → List α × Nat
  | [] => ([],0)
  | v :: rest => if v = y then (rest,1) else
      let out := erase y rest
      (v :: out.1,out.2+2)

theorem erase_correct_cost (y : α) (C : List α) :
    (erase y C).1 = C.erase y ∧ (erase y C).2 ≤ 2 * C.length := by
  induction C with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons v rest ih =>
    by_cases he : v = y
    · subst v
      simp [erase]
      omega
    · simp only [erase,ite_eq_right he]
      refine ⟨?_,?_⟩
      · simpa [he] using congrArg (List.cons v) ih.1
      · have h := ih.2
        simp only [List.length_cons]
        omega

def append : List α → List α → List α × Nat
  | [], right => (right,0)
  | v :: rest, right =>
    let out := append rest right
    (v :: out.1,out.2+1)

omit [DecidableEq α] in
theorem append_correct_cost (left right : List α) :
    (append left right).1 = left ++ right ∧ (append left right).2 = left.length := by
  induction left with
  | nil => exact ⟨rfl,rfl⟩
  | cons v rest ih => simp [append,ih.1,ih.2]

def edit (ins : Bool) (y : α) : MemberLists.CellEvent α → MemberLists.CellEvent α × Nat
  | .unsplit C => if ins then
      let removed := erase y C
      (.split [y] removed.1,removed.2+4)
    else (.unsplit C,1)
  | .split H M => if ins then
      let removed := erase y M
      (.split (y :: H) removed.1,removed.2+4)
    else
      let removed := erase y H
      if removed.1 = [] then
        let merged := append H M
        (.unsplit merged.1,removed.2+merged.2+4)
      else (.split removed.1 (y :: M),removed.2+4)

theorem edit_correct_cost (ins : Bool) (y : α) (event : MemberLists.CellEvent α) :
    (edit ins y event).1 = Dynamic.edit ins y event ∧
      (edit ins y event).2 ≤ 3 * (MemberLists.contents event).length + 5 := by
  cases event with
  | unsplit C =>
    cases ins with
    | false => simp [edit,Dynamic.edit,MemberLists.delete,MemberLists.contents]
    | true =>
      have h := erase_correct_cost y C
      refine ⟨?_,?_⟩
      · simp [edit,Dynamic.edit,MemberLists.insert,h.1]
      · simp only [edit,ite_true,MemberLists.contents]
        have hc := h.2
        omega
  | split H M =>
    cases ins with
    | true =>
      have h := erase_correct_cost y M
      refine ⟨?_,?_⟩
      · simp [edit,Dynamic.edit,MemberLists.insert,h.1]
      · simp only [edit,ite_true,MemberLists.contents,List.length_append]
        have hc := h.2
        omega
    | false =>
      have h := erase_correct_cost y H
      have ha := append_correct_cost H M
      by_cases he : H.erase y = []
      · refine ⟨?_,?_⟩
        · simp [edit,Dynamic.edit,MemberLists.delete,h.1,he,ha.1]
        · simp only [edit,Bool.false_eq_true,ite_false,h.1,ite_eq_left he,ha.2,
            MemberLists.contents,List.length_append]
          have hc := h.2
          omega
      · refine ⟨?_,?_⟩
        · simp [edit,Dynamic.edit,MemberLists.delete,h.1,he]
        · simp only [edit,Bool.false_eq_true,ite_false,h.1,ite_eq_right he,
            MemberLists.contents,List.length_append]
          have hc := h.2
          omega

end DynamicLexBFS.BoundaryLists
