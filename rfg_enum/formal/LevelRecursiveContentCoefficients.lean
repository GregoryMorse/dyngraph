module
public import LevelRecursiveArithmeticKeyMap

@[expose] public section

/-! Actual recursive input coefficients on original owner fibers, with
canonical roots excluded from child labels and literal full local q. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

noncomputable def levelPartialRecursiveEntryCoefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (contents : LevelPartialRecursiveContents partition seeds ret)
    (root : LevelPartialRoot partition) : Nat × Bool :=
  (bipartiteOutDegree (levelPartialFiberListing listing partition root) (contents root).val (levelPartialFiberRoot partition root),
    levelActualReturnShot (contents root).val (levelPartialContentReturn partition ret root) (levelPartialFiberRoot partition root))

noncomputable def levelPartialRecursiveChildCoefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (contents : LevelPartialRecursiveContents partition seeds ret)
    (root : LevelPartialRoot partition) (tag : Nat × Bool) : Nat :=
  levelActualChildKeyHistogram (levelPartialFiberListing listing partition root) (contents root).val
    (levelPartialContentReturn partition ret root) (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) tag

noncomputable def levelPartialRecursiveReturnCoefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (contents : LevelPartialRecursiveContents partition seeds ret)
    (root : LevelPartialRoot partition) : Nat :=
  levelActualReturnInDegree (levelPartialFiberListing listing partition root) (contents root).val (levelPartialContentReturn partition ret root)

theorem level_partial_recursive_entry_coefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V)
    (assembly : LevelAssemblyData (LevelPartialRoot partition) (LevelPartialFree partition))
    (contents : LevelPartialRecursiveContents partition seeds ret)
    (own : LevelPartialRoot partition → Bool) (free : LevelPartialFree partition → Bool) (root : LevelPartialRoot partition) :
    levelPartialRecursiveEntryCoefficient listing partition seeds ret contents root =
      (levelConeContentDegree listing partition (levelPartialRecursiveGraftData partition seeds ret assembly contents own free) root,
        levelConeContentReturnShot partition (levelPartialRecursiveGraftData partition seeds ret assembly contents own free) ret root) :=
  level_partial_content_root_key listing partition (levelPartialRecursiveGraftData partition seeds ret assembly contents own free) ret root

theorem level_partial_recursive_child_coefficient (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (assembly : LevelAssemblyData (LevelPartialRoot partition) (LevelPartialFree partition))
    (contents : LevelPartialRecursiveContents partition seeds ret)
    (own : LevelPartialRoot partition → Bool) (free : LevelPartialFree partition → Bool)
    (root : LevelPartialRoot partition) (tag : Nat × Bool) :
    levelConeInteriorChildKeyHistogram listing partition (levelPartialRecursiveGraftData partition seeds ret assembly contents own free)
      ret children root tag = levelPartialRecursiveChildCoefficient listing partition seeds children ret contents root tag := by
  change selectionSize (levelPartialFiberListing listing partition root).elements
      (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root ∧
        (levelActualNonReturnDegree (levelPartialFiberListing listing partition root) (contents root).val
          (levelPartialContentReturn partition ret root) vertex,
          levelActualReturnShot (contents root).val (levelPartialContentReturn partition ret root) vertex) = tag) =
    selectionSize (levelPartialFiberListing listing partition root).elements
      (fun vertex => (children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) ∧
        (levelActualNonReturnDegree (levelPartialFiberListing listing partition root) (contents root).val
          (levelPartialContentReturn partition ret root) vertex,
          levelActualReturnShot (contents root).val (levelPartialContentReturn partition ret root) vertex) = tag)
  apply congrArg (fun predicate => selectionSize (levelPartialFiberListing listing partition root).elements predicate)
  funext vertex
  exact propext and_assoc.symm

end ReducibleFlow.Formal

