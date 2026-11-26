module
public import LevelNativeRootReturnNamedTables

@[expose] public section

/-! Arbitrary supplied child indexing has its ACTUAL canonical coordinate
permutation, built from BOTH original/canonical child-subtype maps. -/
namespace ReducibleFlow.Formal

def levelCanonicalChildVertexLabels (parentSize mu chi : Nat) (parentReturn : Bool) :
    LabelIso (Fin chi) {vertex : LevelNumericInputVertex parentSize mu chi parentReturn // LevelNumericInputChild vertex} :=
  levelNumericInputColorFiberLabels parentSize mu chi parentReturn (.inr (some true))

universe u
variable {V : Type u}

noncomputable def levelMarkedCanonicalChildImageLabels (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret) :
    LabelIso {vertex : V // children vertex}
      {vertex : LevelNumericInputVertex (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome // LevelNumericInputChild vertex} where
  forward := fun child => ⟨(levelMarkedCanonicalInputLabels listing colors).val.forward child.val,
    (level_marked_canonical_input_children listing colors child.val).mpr child.property⟩
  backward := fun child => ⟨(levelMarkedCanonicalInputLabels listing colors).val.backward child.val, by
    apply (level_marked_canonical_input_children listing colors
      ((levelMarkedCanonicalInputLabels listing colors).val.backward child.val)).mp
    rw [(levelMarkedCanonicalInputLabels listing colors).val.right_inverse]
    exact child.property⟩
  left_inverse := fun child => Subtype.ext ((levelMarkedCanonicalInputLabels listing colors).val.left_inverse child.val)
  right_inverse := fun child => Subtype.ext ((levelMarkedCanonicalInputLabels listing colors).val.right_inverse child.val)

noncomputable def levelNamedCanonicalChildIndexLabels (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    LabelIso (Fin (selectionSize listing.elements children)) (Fin (selectionSize listing.elements children)) :=
  indexing.trans ((levelMarkedCanonicalChildImageLabels listing colors).trans
    (levelCanonicalChildVertexLabels (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome).symm)

theorem level_marked_canonical_child_index_image (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (child : Fin (selectionSize listing.elements children)) :
    (levelMarkedCanonicalInputLabels listing colors).val.forward (indexing.forward child).val =
      levelNumericChildVertex (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome
        ((levelNamedCanonicalChildIndexLabels listing colors indexing).forward child) := by
  have decoded := (levelCanonicalChildVertexLabels (listing.elements.length - 1) (selectionSize listing.elements marks)
    (selectionSize listing.elements children) ret.isSome).right_inverse
      ((levelMarkedCanonicalChildImageLabels listing colors).forward (indexing.forward child))
  exact (congrArg Subtype.val decoded).symm

end ReducibleFlow.Formal

