module
public import LevelRecursiveFiniteHistogramSupport

@[expose] public section

/-! Actual partition fibers give the common parent bound and strict
recursive size decrease. No numeric size premise is added to original inputs. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
open Classical

theorem level_recursive_fiber_size_positive (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (root : LevelPartialRoot partition) : 0 < (levelPartialFiberListing listing partition root).elements.length :=
  List.length_pos_of_mem ((levelPartialFiberListing listing partition root).complete (levelPartialFiberRoot partition root))

theorem level_recursive_fiber_size_bound (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (root : LevelPartialRoot partition) :
    (levelPartialFiberListing listing partition root).elements.length ≤ listing.elements.length - 1 := by
  classical
  rw [levelPartialFiberListing, selection_size_listing]
  apply level_selection_excludes_point_bound listing h _
  intro vertex assigned
  exact level_partial_fiber_nonentry partition root ⟨vertex, assigned⟩

theorem level_recursive_local_key_degree_bound (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (root : LevelPartialRoot partition) :
    (levelPartialFiberListing listing partition root).elements.length - 1 + 1 ≤ listing.elements.length - 1 := by
  have positive := level_recursive_fiber_size_positive listing partition root
  have upper := level_recursive_fiber_size_bound listing partition root
  omega

theorem level_recursive_local_key_strict_decrease (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (root : LevelPartialRoot partition) :
    (levelPartialFiberListing listing partition root).elements.length - 1 < listing.elements.length - 1 := by
  have upper := level_recursive_local_key_degree_bound listing partition root
  omega

theorem level_recursive_actual_word_child_support (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (children : V → Prop) (word : LevelPartialRecursiveKeyWord listing partition children)
    (ownEscape : LevelPartialRoot partition → Bool) (tag : Nat × Bool)
    (outside : listing.elements.length - 1 < tag.1) :
    levelRecursiveArithmeticChildren (levelPartialRootListing listing partition).elements (fun root => decide (children root.val))
      (fun root => levelFiniteRefinedEntry (word root)) (fun root => levelFiniteRefinedHistogram (word root)) ownEscape tag = 0 := by
  classical
  exact level_recursive_finite_word_child_support _ _ _ _ word ownEscape (listing.elements.length - 1)
    (level_recursive_local_key_degree_bound listing partition) tag outside

theorem level_recursive_actual_word_finite_comparison (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (children : V → Prop) (word : LevelPartialRecursiveKeyWord listing partition children)
    (ownEscape : LevelPartialRoot partition → Bool) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    (∀ tag, levelRecursiveArithmeticChildren (levelPartialRootListing listing partition).elements (fun root => decide (children root.val))
      (fun root => levelFiniteRefinedEntry (word root)) (fun root => levelFiniteRefinedHistogram (word root)) ownEscape tag =
        levelFiniteRefinedHistogram target tag) ↔
    ∀ tag : LevelBoundedDegreeShot (listing.elements.length - 1),
      levelRecursiveArithmeticChildren (levelPartialRootListing listing partition).elements (fun root => decide (children root.val))
        (fun root => levelFiniteRefinedEntry (word root)) (fun root => levelFiniteRefinedHistogram (word root)) ownEscape (tag.1.val, tag.2) =
          levelFiniteRefinedHistogram target (tag.1.val, tag.2) := by
  classical
  exact level_supported_histogram_finite_comparison (listing.elements.length - 1) _ _
    (level_recursive_actual_word_child_support listing partition children word ownEscape)
    (level_finite_refined_histogram_outside target)

end ReducibleFlow.Formal

