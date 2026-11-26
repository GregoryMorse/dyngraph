module
public import LevelNamedCanonicalChildIndices

@[expose] public section

/-! Correct the ACTUAL canonical child coordinates so every supplied child
i maps to canonical child i. Entry, both seed colors and return are retained. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelNamedCanonicalInputLabels (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    LabelIso V (LevelNumericInputVertex (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome) :=
  (levelMarkedCanonicalInputLabels listing colors).val.trans
    (levelCanonicalChildPermutation (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome (levelNamedCanonicalChildIndexLabels listing colors indexing).symm)

theorem level_named_canonical_input_child (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (child : Fin (selectionSize listing.elements children)) :
    (levelNamedCanonicalInputLabels listing colors indexing).forward (indexing.forward child).val =
      levelNumericChildVertex (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome child := by
  change (levelCanonicalChildPermutation (listing.elements.length - 1) (selectionSize listing.elements marks)
    (selectionSize listing.elements children) ret.isSome (levelNamedCanonicalChildIndexLabels listing colors indexing).symm).forward
      ((levelMarkedCanonicalInputLabels listing colors).val.forward (indexing.forward child).val) = _
  rw [level_marked_canonical_child_index_image, level_canonical_child_permutation_child]
  exact congrArg (levelNumericChildVertex (listing.elements.length - 1) (selectionSize listing.elements marks)
    (selectionSize listing.elements children) ret.isSome)
      ((levelNamedCanonicalChildIndexLabels listing colors indexing).left_inverse child)

theorem level_named_canonical_input_entry (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    (levelNamedCanonicalInputLabels listing colors indexing).forward h =
      levelNumericInputEntry (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome := by
  change (levelCanonicalChildPermutation (listing.elements.length - 1) (selectionSize listing.elements marks)
    (selectionSize listing.elements children) ret.isSome (levelNamedCanonicalChildIndexLabels listing colors indexing).symm).forward
      ((levelMarkedCanonicalInputLabels listing colors).val.forward h) = _
  rw [level_marked_canonical_input_entry, level_canonical_child_permutation_entry]

theorem level_named_canonical_input_marks (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) (vertex : V) :
    LevelNumericInputMark ((levelNamedCanonicalInputLabels listing colors indexing).forward vertex) ↔ marks vertex :=
  level_marked_canonical_input_marks listing colors vertex

theorem level_named_canonical_input_children (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) (vertex : V) :
    LevelNumericInputChild ((levelNamedCanonicalInputLabels listing colors indexing).forward vertex) ↔ children vertex :=
  level_marked_canonical_input_children listing colors vertex

theorem level_named_canonical_input_return (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    ret.map (levelNamedCanonicalInputLabels listing colors indexing).forward =
      levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome := by
  let correction := levelCanonicalChildPermutation (listing.elements.length - 1) (selectionSize listing.elements marks)
    (selectionSize listing.elements children) ret.isSome (levelNamedCanonicalChildIndexLabels listing colors indexing).symm
  have composed : ret.map (levelNamedCanonicalInputLabels listing colors indexing).forward =
      (ret.map (levelMarkedCanonicalInputLabels listing colors).val.forward).map correction.forward := by
    cases ret <;> rfl
  rw [composed, level_marked_canonical_input_return, level_canonical_child_permutation_return]

end ReducibleFlow.Formal

