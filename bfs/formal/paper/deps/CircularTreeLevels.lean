module
public import CircularTreeNodes

@[expose] public section

/-! A delayed level write changes the same metadata field in both
representations and leaves the indexed child families untouched. -/
namespace DynamicLexBFS.CircularTreeLevels
open CircularTree
variable {α : Type} [DecidableEq α]

def setLevel (state : State α) (v : α) (n : Nat) : State α × Nat :=
  ({state with level := fun w => if w = v then some n else state.level w},2)

theorem set_refines (r : α) (state : State α) (reference : VirtualTree.State α) (v : α) (n : Nat)
    (hr : Related r state reference) :
    Related r (setLevel state v n).1 (VirtualLevels.setLevel reference v n).1 ∧
      (setLevel state v n).2 ≤ 4*(VirtualLevels.setLevel reference v n).2 := by
  refine ⟨⟨hr.parent,?_,hr.present,hr.children,hr.roots,hr.childOwners,hr.rootOwners⟩,
    by change 2 ≤ 4*2; decide⟩
  funext w
  simp only [setLevel,VirtualLevels.setLevel,hr.level]

end DynamicLexBFS.CircularTreeLevels
