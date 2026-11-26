module
public import LevelRefinedNativeCorrectness

@[expose] public section

/-! Genuine native G counts EVERY original refined source family and
finite-key fiber on arbitrary proper finite input frames. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_marked_input_native_coefficient_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (fun graph => levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry target)
        (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph.val)⟩ =
      levelRefinedNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target :=
  (level_marked_input_coefficient_count listing colors (levelFiniteRefinedEntry target)
    (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)).trans
    (level_refined_native_coefficient_correct (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome target).symm

theorem level_marked_finite_key_native_coefficient_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨levelMarkedFiniteKeyFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret target⟩ =
      levelRefinedNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target :=
  (level_marked_finite_key_coefficient_count listing colors target).trans
    (level_refined_native_coefficient_correct (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome target).symm

end ReducibleFlow.Formal

