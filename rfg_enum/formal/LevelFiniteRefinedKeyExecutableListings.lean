module
public import LevelRecursiveSignatureReturnInputs

@[expose] public section

/-! Complete executable key and dependent key-word loops, independent
of graphs. Every numeric key occurs once, including invalid zero fibers. -/
namespace ReducibleFlow.Formal

universe u
variable {R : Type u}

def levelFiniteRefinedKeyExecutableListing (dimension childBudget : Nat) :
    FiniteListing (LevelFiniteRefinedKey dimension childBudget) :=
  productListing (levelBoundedDegreeShotListing dimension)
    (productListing
      (computablePiListing (levelBoundedDegreeShotListing dimension)
        (fun _ => finListing (childBudget + 1)) (fun _ => ⟨0, Nat.zero_lt_succ childBudget⟩))
      (finListing (dimension + 1)))

theorem level_finite_refined_key_executable_weighted_sum (dimension childBudget : Nat)
    (weight : LevelFiniteRefinedKey dimension childBudget → Nat) :
    ((levelFiniteRefinedKeyExecutableListing dimension childBudget).elements.map weight).sum =
      ((levelFiniteRefinedKeyListing dimension childBudget).elements.map weight).sum :=
  weighted_sum_relabel (levelFiniteRefinedKeyExecutableListing dimension childBudget) (levelFiniteRefinedKeyListing dimension childBudget)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ weight weight (fun _ => rfl)

def levelFiniteRefinedKeyExecutableWordListing [DecidableEq R] (roots : FiniteListing R) (dimensions childBudgets : R → Nat) :
    FiniteListing (∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root)) :=
  computablePiListing roots (fun root => levelFiniteRefinedKeyExecutableListing (dimensions root) (childBudgets root))
    (fun root => levelFiniteRefinedKeyZero (dimensions root) (childBudgets root))

theorem level_finite_refined_key_executable_word_weighted_sum [DecidableEq R]
    (roots : FiniteListing R) (dimensions childBudgets : R → Nat)
    (weight : (∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root)) → Nat) :
    ((levelFiniteRefinedKeyExecutableWordListing roots dimensions childBudgets).elements.map weight).sum =
      ((generalPiListing roots (fun root => levelFiniteRefinedKeyListing (dimensions root) (childBudgets root))).elements.map weight).sum :=
  weighted_sum_relabel (levelFiniteRefinedKeyExecutableWordListing roots dimensions childBudgets)
    (generalPiListing roots (fun root => levelFiniteRefinedKeyListing (dimensions root) (childBudgets root)))
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ weight weight (fun _ => rfl)

end ReducibleFlow.Formal

