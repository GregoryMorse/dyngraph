module
public import LevelPartialRecursiveSelectedLabels

@[expose] public section

/-! Complete independent assembly/content sums with the literal graph
filter retained on every own/free escape choice. Empty fibers are included. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

abbrev LevelPartialRecursiveSelectedBits (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (selected : (V → V → Prop) → Prop)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret) :=
  {bits : LevelPartialRecursiveOwnBits partition seeds ret contents ×
    LevelFreeEscapeBits (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret) //
    selected (levelPartialGraftRelation partition
      (levelPartialRecursiveGraftData partition seeds ret assembly.val contents bits.1.val bits.2.val))}

noncomputable def levelPartialRecursiveSelectedBitsListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (selected : (V → V → Prop) → Prop)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret) :
    FiniteListing (LevelPartialRecursiveSelectedBits listing partition seeds ret selected assembly contents) :=
  subtypeListing (levelPartialRecursiveBitsListing listing partition seeds ret assembly contents) _

noncomputable def levelPartialRecursiveSelectedNestedListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (selected : (V → V → Prop) → Prop) :
    FiniteListing (Sigma (fun assembly : LevelPartialRecursiveAssembly partition seeds ret =>
      Sigma (fun contents : LevelPartialRecursiveContents partition seeds ret =>
        LevelPartialRecursiveSelectedBits listing partition seeds ret selected assembly contents))) :=
  sigmaListing (levelPartialRecursiveAssemblyListing listing partition seeds ret) (fun assembly =>
    sigmaListing (levelPartialRecursiveContentsListing listing partition seeds ret)
      (levelPartialRecursiveSelectedBitsListing listing partition seeds ret selected assembly))

def levelPartialRecursiveSelectedNestedLabels (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (selected : (V → V → Prop) → Prop) :
    LabelIso {components : LevelPartialRecursiveComponents listing partition seeds ret //
      selected (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret components))}
      (Sigma (fun assembly : LevelPartialRecursiveAssembly partition seeds ret =>
        Sigma (fun contents : LevelPartialRecursiveContents partition seeds ret =>
          LevelPartialRecursiveSelectedBits listing partition seeds ret selected assembly contents))) where
  forward := fun components => ⟨components.val.fst, components.val.snd.fst, ⟨components.val.snd.snd, components.property⟩⟩
  backward := fun nested => ⟨⟨nested.fst, nested.snd.fst, nested.snd.snd.val⟩, nested.snd.snd.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => rfl

theorem level_partial_recursive_selected_sum (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (selected : (V → V → Prop) → Prop) :
    finiteCardinality ⟨levelPartialRecursiveSelectedListing listing partition seeds ret selected⟩ =
      ((levelPartialRecursiveAssemblyListing listing partition seeds ret).elements.map (fun assembly =>
        ((levelPartialRecursiveContentsListing listing partition seeds ret).elements.map (fun contents =>
          finiteCardinality ⟨levelPartialRecursiveSelectedBitsListing listing partition seeds ret selected assembly contents⟩)).sum)).sum := by
  let labels := levelPartialRecursiveSelectedNestedLabels listing partition seeds ret selected
  have transported := cardinality_bijection ⟨levelPartialRecursiveSelectedListing listing partition seeds ret selected⟩
    ⟨levelPartialRecursiveSelectedNestedListing listing partition seeds ret selected⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have grouped := cardinality_sigma (levelPartialRecursiveAssemblyListing listing partition seeds ret)
    (fun assembly => ⟨sigmaListing (levelPartialRecursiveContentsListing listing partition seeds ret)
      (levelPartialRecursiveSelectedBitsListing listing partition seeds ret selected assembly)⟩)
    ⟨levelPartialRecursiveSelectedNestedListing listing partition seeds ret selected⟩
  have each (assembly : LevelPartialRecursiveAssembly partition seeds ret) :
      finiteCardinality ⟨sigmaListing (levelPartialRecursiveContentsListing listing partition seeds ret)
        (levelPartialRecursiveSelectedBitsListing listing partition seeds ret selected assembly)⟩ =
      ((levelPartialRecursiveContentsListing listing partition seeds ret).elements.map (fun contents =>
        finiteCardinality ⟨levelPartialRecursiveSelectedBitsListing listing partition seeds ret selected assembly contents⟩)).sum :=
    cardinality_sigma (levelPartialRecursiveContentsListing listing partition seeds ret)
      (fun contents => ⟨levelPartialRecursiveSelectedBitsListing listing partition seeds ret selected assembly contents⟩)
      ⟨sigmaListing (levelPartialRecursiveContentsListing listing partition seeds ret)
        (levelPartialRecursiveSelectedBitsListing listing partition seeds ret selected assembly)⟩
  simp only [each] at grouped
  exact transported.trans grouped

end ReducibleFlow.Formal

