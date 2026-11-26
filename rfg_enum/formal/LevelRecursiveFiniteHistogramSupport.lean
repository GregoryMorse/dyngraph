module
public import LevelRefinedSourceFiniteKeyConvolution

@[expose] public section

/-! Full arithmetic histogram support, including the root own-bit
increment. Finite comparisons are equivalent to ALL original tag queries. -/
namespace ReducibleFlow.Formal

universe u
variable {R : Type u}

theorem level_recursive_arithmetic_root_degree_bound (contentKey : Nat × Bool) (ownEscape : Bool) :
    (levelRecursiveArithmeticRootKey contentKey ownEscape).1 ≤ contentKey.1 + 1 := by
  cases ownEscape <;> simp only [levelRecursiveArithmeticRootKey, bitValue] <;> omega

theorem level_recursive_arithmetic_child_support (roots : List R) (isChild : R → Bool)
    (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat) (ownEscape : R → Bool)
    (bound : Nat) (degrees : ∀ root, (contentKey root).1 + 1 ≤ bound)
    (supported : ∀ root tag, bound < tag.1 → interior root tag = 0)
    (tag : Nat × Bool) (outside : bound < tag.1) :
    levelRecursiveArithmeticChildren roots isChild contentKey interior ownEscape tag = 0 := by
  have each (root : R) : interior root tag + bitValue (decide
      (isChild root = true ∧ levelRecursiveArithmeticRootKey (contentKey root) (ownEscape root) = tag)) = 0 := by
    have degree := level_recursive_arithmetic_root_degree_bound (contentKey root) (ownEscape root)
    have upper := degrees root
    have different : levelRecursiveArithmeticRootKey (contentKey root) (ownEscape root) ≠ tag := by
      intro equal
      have values := congrArg Prod.fst equal
      omega
    simp [supported root tag outside, different, bitValue]
  unfold levelRecursiveArithmeticChildren
  have maps : roots.map (fun root => interior root tag + bitValue (decide
      (isChild root = true ∧ levelRecursiveArithmeticRootKey (contentKey root) (ownEscape root) = tag))) =
      roots.map (fun _ => 0) := List.map_congr_left (fun root _ => each root)
  rw [maps, sum_map_zero_weights]

theorem level_supported_histogram_finite_comparison (bound : Nat) (first second : (Nat × Bool) → Nat)
    (firstSupport : ∀ tag, bound < tag.1 → first tag = 0)
    (secondSupport : ∀ tag, bound < tag.1 → second tag = 0) :
    (∀ tag, first tag = second tag) ↔
      ∀ tag : LevelBoundedDegreeShot bound, first (tag.1.val, tag.2) = second (tag.1.val, tag.2) := by
  constructor
  · intro equal tag
    exact equal (tag.1.val, tag.2)
  · intro equal tag
    by_cases inside : tag.1 ≤ bound
    · exact equal (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2)
    · have outside : bound < tag.1 := by omega
      rw [firstSupport tag outside, secondSupport tag outside]

theorem level_recursive_finite_word_child_support (roots : List R) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    (ownEscape : R → Bool) (bound : Nat) (degrees : ∀ root, dimensions root + 1 ≤ bound)
    (tag : Nat × Bool) (outside : bound < tag.1) :
    levelRecursiveArithmeticChildren roots isChild (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) ownEscape tag = 0 := by
  apply level_recursive_arithmetic_child_support roots isChild _ _ ownEscape bound _ _ tag outside
  · intro root
    have finite := (word root).1.1.isLt
    have upper := degrees root
    change (word root).1.1.val + 1 ≤ bound
    omega
  · intro root query beyond
    apply level_finite_refined_histogram_outside
    have upper := degrees root
    omega

end ReducibleFlow.Formal

