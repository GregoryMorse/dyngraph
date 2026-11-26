module
public import LevelSlotRecursiveNumericInputs

@[expose] public section

/-! Exact numeric key reindexing along PROVED equal dimensions/budgets.
Both inverse maps preserve every full lifted getter, including all tags. -/
namespace ReducibleFlow.Formal

def levelFiniteRefinedKeyResizeLabels {dimension childBudget nextDimension nextChildBudget : Nat}
    (dimensions : dimension = nextDimension) (budgets : childBudget = nextChildBudget) :
    LabelIso (LevelFiniteRefinedKey dimension childBudget) (LevelFiniteRefinedKey nextDimension nextChildBudget) := by
  cases dimensions
  cases budgets
  exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem level_finite_refined_key_resize_entry {dimension childBudget nextDimension nextChildBudget : Nat}
    (dimensions : dimension = nextDimension) (budgets : childBudget = nextChildBudget)
    (key : LevelFiniteRefinedKey dimension childBudget) :
    levelFiniteRefinedEntry ((levelFiniteRefinedKeyResizeLabels dimensions budgets).forward key) = levelFiniteRefinedEntry key := by
  cases dimensions
  cases budgets
  rfl

theorem level_finite_refined_key_resize_histogram {dimension childBudget nextDimension nextChildBudget : Nat}
    (dimensions : dimension = nextDimension) (budgets : childBudget = nextChildBudget)
    (key : LevelFiniteRefinedKey dimension childBudget) (tag : Nat × Bool) :
    levelFiniteRefinedHistogram ((levelFiniteRefinedKeyResizeLabels dimensions budgets).forward key) tag =
      levelFiniteRefinedHistogram key tag := by
  cases dimensions
  cases budgets
  rfl

theorem level_finite_refined_key_resize_return {dimension childBudget nextDimension nextChildBudget : Nat}
    (dimensions : dimension = nextDimension) (budgets : childBudget = nextChildBudget)
    (key : LevelFiniteRefinedKey dimension childBudget) :
    levelFiniteRefinedReturn ((levelFiniteRefinedKeyResizeLabels dimensions budgets).forward key) = levelFiniteRefinedReturn key := by
  cases dimensions
  cases budgets
  rfl

end ReducibleFlow.Formal

