module
public import LevelRecursiveFiniteKeyCounts

@[expose] public section

/-! Actual recursive coefficient getters in EVERY complete key-word
fiber equal the finite key lifts, retaining all original child tags and q. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

def levelPartialRecursiveKeyContents (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (word : LevelPartialRecursiveKeyWord listing partition children)
    (fibers : LevelPartialRecursiveKeyFiber listing partition seeds children ret word) : LevelPartialRecursiveContents partition seeds ret :=
  fun root => (fibers root).val

theorem level_recursive_finite_entry_coefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (word : LevelPartialRecursiveKeyWord listing partition children)
    (fibers : LevelPartialRecursiveKeyFiber listing partition seeds children ret word) (root : LevelPartialRoot partition) :
    levelPartialRecursiveEntryCoefficient listing partition seeds ret
      (levelPartialRecursiveKeyContents listing partition seeds children ret word fibers) root = levelFiniteRefinedEntry (word root) :=
  (level_actual_finite_refined_entry (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
    (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root)
    (fibers root).val.val (fibers root).val.property.loopless).symm.trans
      (congrArg levelFiniteRefinedEntry (fibers root).property)

theorem level_recursive_finite_child_coefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (word : LevelPartialRecursiveKeyWord listing partition children)
    (fibers : LevelPartialRecursiveKeyFiber listing partition seeds children ret word) (root : LevelPartialRoot partition) (tag : Nat × Bool) :
    levelPartialRecursiveChildCoefficient listing partition seeds children ret
      (levelPartialRecursiveKeyContents listing partition seeds children ret word fibers) root tag = levelFiniteRefinedHistogram (word root) tag :=
  (level_actual_finite_refined_histogram (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
    (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root)
    (fibers root).val.val (fibers root).val.property.loopless tag).symm.trans
      (congrArg (fun value => levelFiniteRefinedHistogram value tag) (fibers root).property)

theorem level_recursive_finite_return_coefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (word : LevelPartialRecursiveKeyWord listing partition children)
    (fibers : LevelPartialRecursiveKeyFiber listing partition seeds children ret word) (root : LevelPartialRoot partition) :
    levelPartialRecursiveReturnCoefficient listing partition seeds ret
      (levelPartialRecursiveKeyContents listing partition seeds children ret word fibers) root = levelFiniteRefinedReturn (word root) :=
  (level_actual_finite_refined_return (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
    (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root)
    (fibers root).val.val (fibers root).val.property.loopless).symm.trans
      (congrArg levelFiniteRefinedReturn (fibers root).property)

end ReducibleFlow.Formal

