module
public import LevelMarkedFiniteKeyReindexing
public import DependentPiLabelTransport

@[expose] public section

/-! Complete dependent finite-key support for EVERY original recursive
content carrier. Empty graph fibers are retained without certificates. -/
namespace ReducibleFlow.Formal

universe u w z

def dependentPiSigmaSplitLabels {R : Type u} (keys : R → Type w) (fibers : ∀ root, keys root → Type z) :
    LabelIso (∀ root, Sigma (fibers root)) (Sigma (fun word : ∀ root, keys root => ∀ root, fibers root (word root))) where
  forward := fun values => ⟨fun root => (values root).fst, fun root => (values root).snd⟩
  backward := fun indexed root => ⟨indexed.fst root, indexed.snd root⟩
  left_inverse := fun _ => funext (fun _ => rfl)
  right_inverse := fun _ => rfl

variable {V : Type u} {h : V}

abbrev LevelPartialRecursiveFiniteKey (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (children : V → Prop) (root : LevelPartialRoot partition) :=
  LevelFiniteRefinedKey ((levelPartialFiberListing listing partition root).elements.length - 1)
    (selectionSize (levelPartialFiberListing listing partition root).elements
      (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root))

abbrev LevelPartialRecursiveKeyWord (listing : FiniteListing V) (partition : LevelPartialPartition V h) (children : V → Prop) :=
  ∀ root, LevelPartialRecursiveFiniteKey listing partition children root

abbrev LevelPartialRecursiveKeyFiber (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (word : LevelPartialRecursiveKeyWord listing partition children) :=
  ∀ root, LevelMarkedFiniteKeyFiber (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
    (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
    (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root) (word root)

noncomputable def levelPartialRecursiveKeyWordListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (children : V → Prop) : FiniteListing (LevelPartialRecursiveKeyWord listing partition children) :=
  generalPiListing (levelPartialRootListing listing partition) (fun root =>
    levelFiniteRefinedKeyListing ((levelPartialFiberListing listing partition root).elements.length - 1)
      (selectionSize (levelPartialFiberListing listing partition root).elements
        (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)))

noncomputable def levelPartialRecursiveKeyFiberListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (word : LevelPartialRecursiveKeyWord listing partition children) :
    FiniteListing (LevelPartialRecursiveKeyFiber listing partition seeds children ret word) :=
  generalPiListing (levelPartialRootListing listing partition) (fun root =>
    levelMarkedFiniteKeyFiberListing (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
      (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
      (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root) (word root))

noncomputable def levelPartialRecursiveIndexedContentsListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) :
    FiniteListing (Sigma (LevelPartialRecursiveKeyFiber listing partition seeds children ret)) :=
  sigmaListing (levelPartialRecursiveKeyWordListing listing partition children)
    (levelPartialRecursiveKeyFiberListing listing partition seeds children ret)

noncomputable def levelPartialRecursiveFiniteKeyLabels (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) :
    LabelIso (LevelPartialRecursiveContents partition seeds ret)
      (Sigma (LevelPartialRecursiveKeyFiber listing partition seeds children ret)) :=
  (dependentPiFiberwiseLabels (fun root => LevelPartialRecursiveGraph partition seeds ret root)
    (fun root => Sigma (LevelMarkedFiniteKeyFiber (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
      (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
      (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root)))
    (fun root => levelMarkedFiniteKeyLabels (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
      (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
      (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root))).trans
    (dependentPiSigmaSplitLabels (LevelPartialRecursiveFiniteKey listing partition children)
      (fun root => LevelMarkedFiniteKeyFiber (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
        (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
        (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root)))

end ReducibleFlow.Formal

