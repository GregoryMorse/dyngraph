module
public import LevelNamedCanonicalGraphLabels

@[expose] public section

/-! BOTH entire arbitrary labeled named-getter/canonical source-family
maps. No named-child correctness or representation identity is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def LevelNamedChildInputSelection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (ret : Option V) (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children))
    (returnIn : Nat) {h : V} {seeds : V → Prop} (graph : LevelMarkedFlatGraph V h seeds ret) : Prop :=
  (∀ child, (bipartiteOutDegree listing graph.val (indexing.forward child).val,
    levelActualReturnShot graph.val ret (indexing.forward child).val) = ((word child).1.val, (word child).2)) ∧
    levelActualReturnInDegree listing graph.val ret = returnIn

theorem level_named_canonical_graph_selection (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat)
    (graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret) :
    LevelCanonicalNamedChildSelection (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome word returnIn
      ((levelNamedCanonicalGraphLabels listing colors indexing).forward graph) ↔
        LevelNamedChildInputSelection listing indexing ret word returnIn graph := by
  simp only [LevelCanonicalNamedChildSelection, LevelNamedChildInputSelection,
    level_named_canonical_graph_child_getters, level_named_canonical_graph_return_getter]

noncomputable def levelNamedInputSelectedFamilyLabels (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    LabelIso
      {graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret //
        LevelNamedChildInputSelection listing indexing ret word returnIn graph}
      {graph : LevelCanonicalChildWordGraph (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome //
          LevelCanonicalNamedChildSelection (listing.elements.length - 1) (selectionSize listing.elements marks)
            (selectionSize listing.elements children) ret.isSome word returnIn graph} := by
  let graphs := levelNamedCanonicalGraphLabels listing colors indexing
  exact {
    forward := fun graph => ⟨graphs.forward graph.val,
      (level_named_canonical_graph_selection listing colors indexing word returnIn graph.val).mpr graph.property⟩
    backward := fun graph => ⟨graphs.backward graph.val,
      (level_named_canonical_graph_selection listing colors indexing word returnIn (graphs.backward graph.val)).mp
        ((graphs.right_inverse graph.val).symm ▸ graph.property)⟩
    left_inverse := fun graph => Subtype.ext (graphs.left_inverse graph.val)
    right_inverse := fun graph => Subtype.ext (graphs.right_inverse graph.val) }

theorem level_named_input_native_coefficient_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNamedChildInputSelection listing indexing ret word returnIn)⟩ =
        levelRefinedNativeNamedChildCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome word returnIn := by
  let labels := levelNamedInputSelectedFamilyLabels listing colors indexing word returnIn
  have counted := cardinality_bijection
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNamedChildInputSelection listing indexing ret word returnIn)⟩
    ⟨subtypeListing
      (levelMarkedFlatGraphListing
        (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome)
        (levelNumericInputEntry (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome))
      (LevelCanonicalNamedChildSelection (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome word returnIn)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_native_named_child_source_count (listing.elements.length - 1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
    (level_marked_input_numeric_guard listing colors) word returnIn)

end ReducibleFlow.Formal

