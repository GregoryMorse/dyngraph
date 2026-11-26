module
public import LevelPartialRecursiveComponentInverses

@[expose] public section

/-! Actual finite independent component families, allowing EMPTY
recursive fibers. Listings witness finiteness, not a native evaluator. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

noncomputable def levelPartialRecursiveGraphListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (root : LevelPartialRoot partition) :
    FiniteListing (LevelPartialRecursiveGraph partition seeds ret root) :=
  levelMarkedFlatGraphListing (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
    (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root) (levelPartialContentReturn partition ret root)

noncomputable def levelPartialRecursiveContentsListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) : FiniteListing (LevelPartialRecursiveContents partition seeds ret) :=
  generalPiListing (levelPartialRootListing listing partition) (levelPartialRecursiveGraphListing listing partition seeds ret)

noncomputable def levelPartialRecursiveAssemblyListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) : FiniteListing (LevelPartialRecursiveAssembly partition seeds ret) :=
  subtypeListing (levelAssemblyDataListing (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)) _

noncomputable def levelPartialRecursiveOwnBitsListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (contents : LevelPartialRecursiveContents partition seeds ret) :
    FiniteListing (LevelPartialRecursiveOwnBits partition seeds ret contents) :=
  subtypeListing (functionListing (levelPartialRootListing listing partition) boolListing false) _

noncomputable def levelPartialRecursiveBitsListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (assembly : LevelPartialRecursiveAssembly partition seeds ret)
    (contents : LevelPartialRecursiveContents partition seeds ret) :
    FiniteListing (LevelPartialRecursiveOwnBits partition seeds ret contents ×
      LevelFreeEscapeBits (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        assembly.val (levelPartialAssemblyReturn partition ret)) :=
  productListing (levelPartialRecursiveOwnBitsListing listing partition seeds ret contents)
    (levelFreeEscapeBitsListing (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret))

noncomputable def levelPartialRecursiveComponentsListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) : FiniteListing (LevelPartialRecursiveComponents listing partition seeds ret) :=
  sigmaListing (levelPartialRecursiveAssemblyListing listing partition seeds ret) (fun assembly =>
    sigmaListing (levelPartialRecursiveContentsListing listing partition seeds ret)
      (levelPartialRecursiveBitsListing listing partition seeds ret assembly))

noncomputable def levelPartialRecursiveSelectedListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (selected : (V → V → Prop) → Prop) :
    FiniteListing {components : LevelPartialRecursiveComponents listing partition seeds ret //
      selected (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret components))} :=
  subtypeListing (levelPartialRecursiveComponentsListing listing partition seeds ret) _

theorem level_partial_recursive_contents_product (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) :
    finiteCardinality ⟨levelPartialRecursiveContentsListing listing partition seeds ret⟩ =
      ((levelPartialRootListing listing partition).elements.map (fun root =>
        finiteCardinality ⟨levelPartialRecursiveGraphListing listing partition seeds ret root⟩)).prod :=
  cardinality_pi_general (levelPartialRootListing listing partition)
    (fun root => ⟨levelPartialRecursiveGraphListing listing partition seeds ret root⟩)
    ⟨levelPartialRecursiveContentsListing listing partition seeds ret⟩

end ReducibleFlow.Formal

