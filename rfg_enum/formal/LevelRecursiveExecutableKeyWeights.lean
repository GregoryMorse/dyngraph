module
public import LevelRecursiveExecutableOwnCoefficients

@[expose] public section

/-! Substitute the PROVED executable own-bit coefficient into the
ORIGINAL recursive weights. Actual assembly and recursive counts remain. -/
namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {V : Type w} {h : V}

def levelRecursiveFiniteOwnWeight [DecidableEq R] (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) (freeChoices : Nat) : Nat :=
  levelRecursiveFiniteOwnCount roots assemblyKey isChild dimensions childBudgets word target * 2 ^ freeChoices

open Classical

theorem level_recursive_actual_finite_own_weight (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (assembly : LevelPartialRecursiveAssembly partition seeds ret)
    (word : LevelPartialRecursiveKeyWord listing partition children) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelPartialRecursiveFiniteKeyWeight listing partition seeds children ret assembly word
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
    levelRecursiveFiniteOwnWeight (levelPartialRootListing listing partition)
      (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
      (fun root => (levelPartialFiberListing listing partition root).elements.length - 1)
      (fun root => selectionSize (levelPartialFiberListing listing partition root).elements
        (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)) word target
      (selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
        levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0)) := by
  apply congrArg (fun count => count * 2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
    levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0))
  exact (level_recursive_finite_own_count (levelPartialRootListing listing partition)
    (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val)) _ _ word target
    (level_recursive_local_key_degree_bound listing partition)).symm

theorem level_recursive_weighted_executable_own_sum (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (assembly : LevelPartialRecursiveAssembly partition seeds ret)
    {childBudget : Nat} (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    ((levelPartialRecursiveContentsListing listing partition seeds ret).elements.map (fun contents =>
      levelPartialRecursiveArithmeticWeight listing partition seeds children ret assembly contents
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))).sum =
    ((levelPartialRecursiveKeyWordListing listing partition children).elements.map (fun word =>
      finiteCardinality ⟨levelPartialRecursiveKeyFiberListing listing partition seeds children ret word⟩ *
      levelRecursiveFiniteOwnWeight (levelPartialRootListing listing partition)
        (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
        (fun root => (levelPartialFiberListing listing partition root).elements.length - 1)
        (fun root => selectionSize (levelPartialFiberListing listing partition root).elements
          (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)) word target
        (selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
          levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
            assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0)))).sum := by
  have grouped := level_recursive_weighted_key_sum listing partition seeds children ret assembly
    (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  exact congrArg (fun weight => finiteCardinality ⟨levelPartialRecursiveKeyFiberListing listing partition seeds children ret word⟩ * weight)
    (level_recursive_actual_finite_own_weight listing partition seeds children ret assembly word target)

end ReducibleFlow.Formal

