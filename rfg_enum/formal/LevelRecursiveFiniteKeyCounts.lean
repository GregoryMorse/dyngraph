module
public import LevelRecursiveFiniteKeyFamilies

@[expose] public section

/-! BOTH original content/key-word inverse maps and the complete sum
of products of actual recursive graph coefficient counts, at every size. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_partial_recursive_finite_key_roundtrip (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (contents : LevelPartialRecursiveContents partition seeds ret) :
    (levelPartialRecursiveFiniteKeyLabels listing partition seeds children ret).backward
      ((levelPartialRecursiveFiniteKeyLabels listing partition seeds children ret).forward contents) = contents :=
  (levelPartialRecursiveFiniteKeyLabels listing partition seeds children ret).left_inverse contents

theorem level_partial_recursive_indexed_key_roundtrip (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (indexed : Sigma (LevelPartialRecursiveKeyFiber listing partition seeds children ret)) :
    (levelPartialRecursiveFiniteKeyLabels listing partition seeds children ret).forward
      ((levelPartialRecursiveFiniteKeyLabels listing partition seeds children ret).backward indexed) = indexed :=
  (levelPartialRecursiveFiniteKeyLabels listing partition seeds children ret).right_inverse indexed

theorem level_partial_recursive_key_fiber_product (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (word : LevelPartialRecursiveKeyWord listing partition children) :
    finiteCardinality ⟨levelPartialRecursiveKeyFiberListing listing partition seeds children ret word⟩ =
      ((levelPartialRootListing listing partition).elements.map (fun root =>
        finiteCardinality ⟨levelMarkedFiniteKeyFiberListing (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
          (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
          (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
          (levelPartialContentReturn partition ret root) (word root)⟩)).prod :=
  cardinality_pi_general (levelPartialRootListing listing partition)
    (fun root => ⟨levelMarkedFiniteKeyFiberListing (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
      (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
      (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
      (levelPartialContentReturn partition ret root) (word root)⟩)
    ⟨levelPartialRecursiveKeyFiberListing listing partition seeds children ret word⟩

theorem level_partial_recursive_key_product_sum (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) :
    finiteCardinality ⟨levelPartialRecursiveContentsListing listing partition seeds ret⟩ =
    ((levelPartialRecursiveKeyWordListing listing partition children).elements.map (fun word =>
      ((levelPartialRootListing listing partition).elements.map (fun root =>
        finiteCardinality ⟨levelMarkedFiniteKeyFiberListing (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
          (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
          (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
          (levelPartialContentReturn partition ret root) (word root)⟩)).prod)).sum := by
  let labels := levelPartialRecursiveFiniteKeyLabels listing partition seeds children ret
  have indexed := cardinality_bijection ⟨levelPartialRecursiveContentsListing listing partition seeds ret⟩
    ⟨levelPartialRecursiveIndexedContentsListing listing partition seeds children ret⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have grouped := cardinality_sigma (levelPartialRecursiveKeyWordListing listing partition children)
    (fun word => ⟨levelPartialRecursiveKeyFiberListing listing partition seeds children ret word⟩)
    ⟨levelPartialRecursiveIndexedContentsListing listing partition seeds children ret⟩
  simp only [level_partial_recursive_key_fiber_product listing partition seeds children ret] at grouped
  exact indexed.trans grouped

end ReducibleFlow.Formal

