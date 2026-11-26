module
public import LevelNumericMarkedCoefficientModel

@[expose] public section

/-! ORIGINAL bounded graph coefficient fibers equal the canonical
numeric coefficient, via BOTH full getter-selection inverse maps. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelMarkedFiniteKeySelectionLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    LabelIso (LevelMarkedFiniteKeyFiber listing h seeds children ret key)
      {graph : LevelMarkedFlatGraph V h seeds ret // levelActualRefinedKeySelection listing h children ret
        (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key) graph.val} :=
  restrictedLabelIso ⟨id, id, fun _ => rfl, fun _ => rfl⟩ _ _
    (fun graph => level_marked_finite_key_selection listing h seeds children ret key graph)

theorem level_marked_finite_key_coefficient_count (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨levelMarkedFiniteKeyFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret key⟩ =
      levelNumericMarkedCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome
        (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key) := by
  let selected := levelMarkedFiniteKeySelectionLabels listing h (fun vertex => marks vertex ∨ children vertex) children ret key
  have counted := cardinality_bijection
    ⟨levelMarkedFiniteKeyFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret key⟩
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret) (fun graph =>
      levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key) graph.val)⟩
    selected.forward selected.backward selected.left_inverse selected.right_inverse
  exact counted.trans (level_marked_input_coefficient_count listing colors
    (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key))

end ReducibleFlow.Formal

