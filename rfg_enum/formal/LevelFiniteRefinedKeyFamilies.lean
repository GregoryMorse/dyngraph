module
public import LevelActualCoefficientBounds

@[expose] public section

/-! Complete finite numeric support for arbitrary parent size and child
budget. Invalid keys remain present with their eventual zero graph fibers. -/
namespace ReducibleFlow.Formal

abbrev LevelBoundedDegreeShot (k : Nat) := Fin (k + 1) × Bool

abbrev LevelFiniteRefinedKey (k childBudget : Nat) :=
  LevelBoundedDegreeShot k × ((LevelBoundedDegreeShot k → Fin (childBudget + 1)) × Fin (k + 1))

def levelFiniteRefinedEntry {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat × Bool :=
  (key.1.1.val, key.1.2)

def levelFiniteRefinedReturn {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat := key.2.2.val

def levelFiniteRefinedHistogram {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) (tag : Nat × Bool) : Nat :=
  if inside : tag.1 ≤ k then (key.2.1 (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2)).val else 0

def levelFiniteRefinedKeyZero (k childBudget : Nat) : LevelFiniteRefinedKey k childBudget :=
  ((⟨0, Nat.zero_lt_succ k⟩, false), (fun _ => ⟨0, Nat.zero_lt_succ childBudget⟩, ⟨0, Nat.zero_lt_succ k⟩))

def levelBoundedDegreeShotListing (k : Nat) : FiniteListing (LevelBoundedDegreeShot k) :=
  productListing (finListing (k + 1)) boolListing

noncomputable def levelFiniteRefinedKeyListing (k childBudget : Nat) : FiniteListing (LevelFiniteRefinedKey k childBudget) :=
  productListing (levelBoundedDegreeShotListing k)
    (productListing (functionListing (levelBoundedDegreeShotListing k) (finListing (childBudget + 1)) ⟨0, Nat.zero_lt_succ childBudget⟩)
      (finListing (k + 1)))

theorem level_finite_refined_histogram_at {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget)
    (tag : LevelBoundedDegreeShot k) :
    levelFiniteRefinedHistogram key (tag.1.val, tag.2) = (key.2.1 tag).val := by
  rw [levelFiniteRefinedHistogram, dite_eq_left (Nat.le_of_lt_succ tag.1.isLt)]

theorem level_finite_refined_histogram_outside {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget)
    (tag : Nat × Bool) (outside : k < tag.1) : levelFiniteRefinedHistogram key tag = 0 := by
  rw [levelFiniteRefinedHistogram, dite_eq_right (by omega)]

end ReducibleFlow.Formal

