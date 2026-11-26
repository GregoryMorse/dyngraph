module
public import RecordedSubtree

@[expose] public section

/-! The selected cell survives in the completed certificate as its pop
branch or its singleton selected leaf. Later recording changes neither
the selected leaf nor the cell's vertex multiset. -/
namespace DynamicLexBFS.PopSlice
open History RecordedSubtree
variable {α : Type} [DecidableEq α]

def fragment (E : α → α → Bool) (v : α) (t : Nat) (C post : List α) : Tree α :=
  run E t (v :: post) (.cell C)

def PopShape (v : α) (t : Nat) (C : List α) (h : Tree α) : Prop :=
  if C.erase v = [] then h = .done v t else
    ∃ rest, h = .branch (.pop v) t [] (.done v t) rest

theorem fragment_members (E : α → α → Bool) (v : α) (t : Nat) (C post : List α) :
    (vertices (fragment E v t C post)).Perm C :=
  run_vertices E t (v :: post) (.cell C)

theorem fragment_singleton (E : α → α → Bool) (v : α) (t : Nat) (C post : List α)
    (hv : v ∈ C) (he : C.erase v = []) :
    fragment E v t C post = .done v t := by
  simp only [fragment, run, step, pop, ite_eq_left hv, ite_eq_left he, refine, run_done]

theorem fragment_split (E : α → α → Bool) (v : α) (t : Nat) (C post : List α)
    (hv : v ∈ C) (he : C.erase v ≠ []) :
    fragment E v t C post = .branch (.pop v) t [] (.done v t)
      (run E (t+1) post (refine v t (E v) (.cell (C.erase v)))) := by
  simp only [fragment, run, step, pop, ite_eq_left hv, ite_eq_right he, refine,
    run_branch, run_done]

theorem fragment_shape (E : α → α → Bool) (v : α) (t : Nat) (C post : List α)
    (hv : v ∈ C) : PopShape v t C (fragment E v t C post) := by
  by_cases he : C.erase v = []
  · simpa only [PopShape, ite_eq_left he] using fragment_singleton E v t C post hv he
  · simp only [PopShape, ite_eq_right he]
    exact ⟨_, fragment_split E v t C post hv he⟩

theorem shape_equiv (v : α) (t : Nat) (C : List α) (h h' : Tree α)
    (hs : PopShape v t C h) (he : Equiv h h') : PopShape v t C h' := by
  by_cases hc : C.erase v = []
  · simp only [PopShape, ite_eq_left hc] at hs ⊢
    subst h
    cases he
    rfl
  · simp only [PopShape, ite_eq_right hc] at hs ⊢
    obtain ⟨rest, hh⟩ := hs
    subst h
    cases he with
    | branch hl hr =>
      cases hl
      exact ⟨_, rfl⟩

theorem selected_fragment (E : α → α → Bool) (v : α) (t : Nat) (C post : List α)
    (h : Tree α) (hc : C ∈ fringe h) :
    IsSubtree (fragment E v t C post) (run E t (v :: post) h) :=
  run_subtree E t (v :: post) (.cell C) h (fringe_cell h C hc)

theorem stored_fragment (E : α → α → Bool) (v : α) (t : Nat) (C post : List α)
    (h stored : Tree α) (hc : C ∈ fringe h) (hv : v ∈ C)
    (he : Equiv stored (run E t (v :: post) h)) :
    ∃ sub, IsSubtree sub stored ∧ (vertices sub).Perm C ∧ PopShape v t C sub := by
  obtain ⟨sub, hs, he'⟩ := equiv_subtree _ _ stored
    (selected_fragment E v t C post h hc) he.symm
  exact ⟨sub, hs, he'.vertices.symm.trans (fragment_members E v t C post),
    shape_equiv v t C _ sub (fragment_shape E v t C post hv) he'⟩

end DynamicLexBFS.PopSlice
