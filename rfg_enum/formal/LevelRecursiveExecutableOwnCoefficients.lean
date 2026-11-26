module
public import LevelRecursiveFiniteOwnChecks
public import ComputablePopulationMatrices
public import ComputableSubtypeListing

@[expose] public section

/-! A genuine executable own-bit loop and its exact original numeric
family cardinality, preserving every forced bit and complete key query. -/
namespace ReducibleFlow.Formal

universe u
variable {R : Type u}

abbrev LevelRecursiveFiniteSelectedOwn (roots : List R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) :=
  {ownEscape : R → Bool // levelRecursiveFiniteOwnCheck roots assemblyKey isChild dimensions childBudgets word ownEscape target = true}

def levelRecursiveFiniteOwnListing [DecidableEq R] (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) :
    FiniteListing (LevelRecursiveFiniteSelectedOwn roots.elements assemblyKey isChild dimensions childBudgets word target) :=
  computableSubtypeListing (computablePiListing roots (fun _ => boolListing) (fun _ => false))
    (fun ownEscape => levelRecursiveFiniteOwnCheck roots.elements assemblyKey isChild dimensions childBudgets word ownEscape target = true)

def levelRecursiveFiniteOwnCount [DecidableEq R] (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Nat :=
  ((computablePiListing roots (fun _ => boolListing) (fun _ => false)).elements.filter
    (fun ownEscape => levelRecursiveFiniteOwnCheck roots.elements assemblyKey isChild dimensions childBudgets word ownEscape target)).length

theorem level_recursive_finite_own_listing_length [DecidableEq R] (roots : FiniteListing R)
    (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool) (dimensions childBudgets : R → Nat)
    (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) :
    (levelRecursiveFiniteOwnListing roots assemblyKey isChild dimensions childBudgets word target).elements.length =
      levelRecursiveFiniteOwnCount roots assemblyKey isChild dimensions childBudgets word target := by
  have values := computable_subtype_listing_values
    (computablePiListing roots (fun _ => boolListing) (fun _ => false))
    (fun ownEscape => levelRecursiveFiniteOwnCheck roots.elements assemblyKey isChild dimensions childBudgets word ownEscape target = true)
  have same : (fun ownEscape => decide
      (levelRecursiveFiniteOwnCheck roots.elements assemblyKey isChild dimensions childBudgets word ownEscape target = true)) =
      (fun ownEscape => levelRecursiveFiniteOwnCheck roots.elements assemblyKey isChild dimensions childBudgets word ownEscape target) := by
    funext ownEscape
    apply Bool.eq_iff_iff.mpr
    simp
  rw [same] at values
  have lengths := congrArg List.length values
  simpa only [levelRecursiveFiniteOwnListing, levelRecursiveFiniteOwnCount, List.length_map] using lengths

def levelRecursiveFiniteOwnLabels (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) (degrees : ∀ root, dimensions root + 1 ≤ bound) :
    LabelIso (LevelRecursiveNumericSelectedOwn roots.elements assemblyKey isChild (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root))
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))
      (LevelRecursiveFiniteSelectedOwn roots.elements assemblyKey isChild dimensions childBudgets word target) where
  forward := fun own => ⟨own.val,
    (level_recursive_finite_own_check roots assemblyKey isChild dimensions childBudgets word own.val target degrees).mpr own.property⟩
  backward := fun own => ⟨own.val,
    (level_recursive_finite_own_check roots assemblyKey isChild dimensions childBudgets word own.val target degrees).mp own.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem level_recursive_finite_own_count [DecidableEq R] (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) (degrees : ∀ root, dimensions root + 1 ≤ bound) :
    levelRecursiveFiniteOwnCount roots assemblyKey isChild dimensions childBudgets word target =
      finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing roots assemblyKey isChild (fun root => levelFiniteRefinedEntry (word root))
        (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root))
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)⟩ := by
  let labels := levelRecursiveFiniteOwnLabels roots assemblyKey isChild dimensions childBudgets word target degrees
  have counted := cardinality_bijection
    ⟨levelRecursiveNumericSelectedOwnListing roots assemblyKey isChild (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root))
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)⟩
    ⟨levelRecursiveFiniteOwnListing roots assemblyKey isChild dimensions childBudgets word target⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have sized := cardinality_from_listing ⟨levelRecursiveFiniteOwnListing roots assemblyKey isChild dimensions childBudgets word target⟩
    (levelRecursiveFiniteOwnListing roots assemblyKey isChild dimensions childBudgets word target)
  exact (level_recursive_finite_own_listing_length roots assemblyKey isChild dimensions childBudgets word target).symm.trans
    (sized.symm.trans counted.symm)

end ReducibleFlow.Formal

