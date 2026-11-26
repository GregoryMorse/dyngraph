module
public import ForestSound

@[expose] public section

namespace DynamicLexBFS.RootForm
open History RecordedSubtree
variable {α : Type}

def Form (r : α) (h : Tree α) : Prop :=
  h = .done r 1 ∨ ∃ right, h = .branch .root 0 [] (.done r 1) right

theorem root_cell [DecidableEq α] (E : α → α → Bool) (r : α) (tail : List α) :
    run E 1 (r :: tail) (.cell [r]) = .done r 1 := by
  simp [run, step, pop, refine, run_done]

theorem canonical [DecidableEq α] (E : α → α → Bool) (r : α)
    (V tail : List α) : Form r (run E 1 (r :: tail) (Size.initial r V)) := by
  by_cases he : V.erase r = []
  · rw [Size.initial, ite_eq_left he, root_cell]
    exact Or.inl rfl
  · rw [Size.initial, ite_eq_right he, run_branch, root_cell]
    exact Or.inr ⟨_, rfl⟩

theorem equiv (r : α) (h h' : Tree α) (hf : Form r h) (he : Equiv h h') : Form r h' := by
  rcases hf with hd | ⟨right, hb⟩
  · subst h
    cases he
    exact Or.inl rfl
  · subst h
    cases he with
    | branch hl hr =>
        cases hl
        exact Or.inr ⟨_, rfl⟩

theorem stored [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α)
    (ho : Completion.RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) : Form r h := by
  cases order with
  | nil =>
      have hh := ho.1
      simp at hh
  | cons v tail =>
      have hv : v = r := by simpa using ho.1
      subst v
      exact equiv r _ h (canonical E r V tail) he.symm

end DynamicLexBFS.RootForm
