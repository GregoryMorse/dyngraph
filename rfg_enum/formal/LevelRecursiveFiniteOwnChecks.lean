module
public import LevelRecursiveActualKeySupport

@[expose] public section

/-! Executable Boolean checks for the ENTIRE original numeric own-key
condition. Complete support proves the finite histogram comparisons exact. -/
namespace ReducibleFlow.Formal

universe u
variable {R : Type u}

theorem level_finite_listing_boolean_all (listing : FiniteListing R) (check : R → Bool) :
    listing.elements.all check = true ↔ ∀ value, check value = true := by
  rw [List.all_eq_true]
  exact ⟨fun all value => all value (listing.complete value), fun all value _ => all value⟩

def levelRecursiveFiniteOwnRuleCheck (roots : List R) (contentKey : R → Nat × Bool) (ownEscape : R → Bool) : Bool :=
  roots.all (fun root => decide ((contentKey root).1 - bitValue (contentKey root).2 = 0 → ownEscape root = true))

theorem level_recursive_finite_own_rule_check (roots : FiniteListing R) (contentKey : R → Nat × Bool) (ownEscape : R → Bool) :
    levelRecursiveFiniteOwnRuleCheck roots.elements contentKey ownEscape = true ↔
      LevelRecursiveNumericOwnRule contentKey ownEscape := by
  simp only [levelRecursiveFiniteOwnRuleCheck, level_finite_listing_boolean_all, decide_eq_true_eq, LevelRecursiveNumericOwnRule]

def levelRecursiveFiniteSelectionCheck (roots : List R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    (ownEscape : R → Bool) {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Bool :=
  decide (levelRecursiveArithmeticEntry assemblyKey = levelFiniteRefinedEntry target) &&
    (levelBoundedDegreeShotListing bound).elements.all (fun tag => decide
      (levelRecursiveArithmeticChildren roots isChild (fun root => levelFiniteRefinedEntry (word root))
        (fun root => levelFiniteRefinedHistogram (word root)) ownEscape (tag.1.val, tag.2) =
          levelFiniteRefinedHistogram target (tag.1.val, tag.2))) &&
    decide (levelRecursiveArithmeticReturn roots assemblyKey (fun root => levelFiniteRefinedReturn (word root)) = levelFiniteRefinedReturn target)

theorem level_recursive_finite_selection_check (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    (ownEscape : R → Bool) {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget)
    (degrees : ∀ root, dimensions root + 1 ≤ bound) :
    levelRecursiveFiniteSelectionCheck roots.elements assemblyKey isChild dimensions childBudgets word ownEscape target = true ↔
      levelRecursiveArithmeticSelection roots.elements assemblyKey isChild (fun root => levelFiniteRefinedEntry (word root))
        (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root)) ownEscape
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) := by
  have compare := level_supported_histogram_finite_comparison bound
    (levelRecursiveArithmeticChildren roots.elements isChild (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) ownEscape) (levelFiniteRefinedHistogram target)
    (level_recursive_finite_word_child_support roots.elements isChild dimensions childBudgets word ownEscape bound degrees)
    (level_finite_refined_histogram_outside target)
  simp only [levelRecursiveFiniteSelectionCheck, Bool.and_eq_true, level_finite_listing_boolean_all, decide_eq_true_eq,
    levelRecursiveArithmeticSelection]
  rw [← compare]
  exact and_assoc

def levelRecursiveFiniteOwnCheck (roots : List R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    (ownEscape : R → Bool) {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Bool :=
  levelRecursiveFiniteOwnRuleCheck roots (fun root => levelFiniteRefinedEntry (word root)) ownEscape &&
    levelRecursiveFiniteSelectionCheck roots assemblyKey isChild dimensions childBudgets word ownEscape target

theorem level_recursive_finite_own_check (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    (ownEscape : R → Bool) {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget)
    (degrees : ∀ root, dimensions root + 1 ≤ bound) :
    levelRecursiveFiniteOwnCheck roots.elements assemblyKey isChild dimensions childBudgets word ownEscape target = true ↔
      LevelRecursiveNumericOwnRule (fun root => levelFiniteRefinedEntry (word root)) ownEscape ∧
        levelRecursiveArithmeticSelection roots.elements assemblyKey isChild (fun root => levelFiniteRefinedEntry (word root))
          (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root)) ownEscape
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) := by
  rw [levelRecursiveFiniteOwnCheck, Bool.and_eq_true, level_recursive_finite_own_rule_check,
    level_recursive_finite_selection_check roots assemblyKey isChild dimensions childBudgets word ownEscape target degrees]

end ReducibleFlow.Formal

