module

public import LNF.Reducible.DfsDeletionTree

public section

/-! Position of an `add_edge_after` insertion: with the anchor present, the new child sits directly
    behind the first occurrence of the anchor and everything before it is untouched.  This is the list
    fact behind the relocation-at-the-cursor argument (new index >= anchor index + 1). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem insAfter_split (A B : List W) (v y : W) (hv : v ∉ A) :
    insAfter (A ++ v :: B) v y = A ++ v :: y :: B := by
  induction A with
  | nil => simp [insAfter]
  | cons a A ih =>
    have h1 : a ≠ v := fun e => hv (e ▸ List.mem_cons_self)
    have h2 : v ∉ A := fun m => hv (List.mem_cons_of_mem _ m)
    simp [insAfter, h1, ih h2]

/-- first occurrence split -/
theorem split_first (l : List W) (v : W) (hv : v ∈ l) :
    ∃ A B : List W, v ∉ A ∧ l = A ++ v :: B := by
  induction l with
  | nil => exact absurd hv (by simp)
  | cons a l ih =>
    by_cases h : a = v
    · exact ⟨[], l, by simp, by simp [h]⟩
    · have hm : v ∈ l := by
        rcases List.mem_cons.mp hv with e | m
        · exact absurd e.symm h
        · exact m
      obtain ⟨A, B, hA, e⟩ := ih hm
      refine ⟨a :: A, B, ?_, by simp [e]⟩
      intro m
      rcases List.mem_cons.mp m with e2 | m2
      · exact h e2.symm
      · exact hA m2

/-- an anchor in the list: the insertion index is exactly one past the anchor's index -/
theorem insAfter_getElem (l : List W) (v y : W) (hv : v ∈ l) :
    ∃ A B : List W, v ∉ A ∧ l = A ++ v :: B ∧ insAfter l v y = A ++ v :: y :: B ∧
      (insAfter l v y)[A.length + 1]? = some y := by
  obtain ⟨A, B, hA, e⟩ := split_first l v hv
  refine ⟨A, B, hA, e, ?_, ?_⟩
  · rw [e]; exact insAfter_split A B v y hA
  · rw [e, insAfter_split A B v y hA]
    simp

/-- moving a child `t` that lies strictly after the anchor `v` to directly behind `v`: the prefix up
    to and including `v` is untouched and `t` is the very next child -/
theorem erase_insAfter_next (A B : List W) (v t : W) (hv : v ∉ A) (htA : t ∉ A) (htv : t ≠ v) :
    insAfter ((A ++ v :: B).erase t) v t = A ++ v :: t :: B.erase t := by
  have h1 : (A ++ v :: B).erase t = A ++ v :: B.erase t := by
    rw [List.erase_append_right _ htA]
    simp [List.erase_cons, Ne.symm htv]
  rw [h1]
  exact insAfter_split A (B.erase t) v t hv

theorem erase_insAfter_next_get (A B : List W) (v t : W) (hv : v ∉ A) (htA : t ∉ A) (htv : t ≠ v) :
    (insAfter ((A ++ v :: B).erase t) v t)[A.length + 1]? = some t := by
  rw [erase_insAfter_next A B v t hv htA htv]
  simp

end LNF.Reducible.DfsDel
