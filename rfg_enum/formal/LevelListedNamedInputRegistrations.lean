module
public import LevelNamedRootReturnTableTotals

@[expose] public section

/-! Every finite child listing supplies its named-input registration.
The entire original families are counted without a supplied label certificate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelListedChildIndexLabels (listing : FiniteListing V) (children : V → Prop) :
    LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex} :=
  (finLabelIso (selection_size_listing listing children).symm).trans (listingLabelIso (subtypeListing listing children)).symm

theorem level_listed_named_input_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNamedChildInputSelection listing (levelListedChildIndexLabels listing children) ret word returnIn)⟩ =
        levelRefinedNativeNamedChildCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome word returnIn :=
  level_named_input_native_coefficient_count listing colors (levelListedChildIndexLabels listing children) word returnIn

theorem level_listed_root_input_native_count (listing : FiniteListing V) {h : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1)) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none)
      (LevelRootNamedChildInputSelection listing (levelListedChildIndexLabels listing children) degrees)⟩ =
        levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
          (selectionSize listing.elements marks) degrees :=
  level_root_named_input_native_count listing colors (levelListedChildIndexLabels listing children) degrees

theorem level_listed_return_input_native_count (listing : FiniteListing V) {h r : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r))
      (LevelNamedChildInputSelection listing (levelListedChildIndexLabels listing children) (some r) word returnIn)⟩ =
        levelReturnNativeTableCoefficient (listing.elements.length - 1) (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word returnIn :=
  level_return_named_input_native_count listing colors (levelListedChildIndexLabels listing children) word returnIn

theorem level_listed_root_sparse_total_count (listing : FiniteListing V) {h : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) none⟩ =
      ((levelRootNativeSparseTable listing.elements.length (selectionSize listing.elements children)
        (selectionSize listing.elements marks)).map Prod.snd).sum :=
  level_root_named_input_sparse_total_count listing colors (levelListedChildIndexLabels listing children)

theorem level_listed_return_sparse_total_count (listing : FiniteListing V) {h r : V} {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r)) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r)⟩ =
      ((levelReturnNativeSparseTable (listing.elements.length - 1) (selectionSize listing.elements children)
        (selectionSize listing.elements marks)).map Prod.snd).sum :=
  level_return_named_input_sparse_total_count listing colors (levelListedChildIndexLabels listing children)

end ReducibleFlow.Formal

