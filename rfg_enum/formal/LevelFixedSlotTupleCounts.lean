module
public import LevelSequentialSlotTupleInverses

@[expose] public section

/-! The allocation product counts the actual disjoint rooted tuple
family, through both inverse maps with sequential selections. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

noncomputable def levelFixedSlotTupleListing (listing : FiniteListing V)
    (markPool childPool fillerPool : V → Prop)
    (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool)
    (signatures : List LevelSlotSignature) :
    FiniteListing (LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures) :=
  listingFromCover
    ((levelSequentialSlotSelectionsListing listing h marks children ret markPool childPool fillerPool pools signatures).elements.map
      (levelSequentialSlotToTuple listing h marks children ret markPool childPool fillerPool signatures))
    (fun tuple => List.mem_map.mpr
      ⟨levelFixedSlotTupleToSequential listing h marks children ret markPool childPool fillerPool signatures tuple,
        (levelSequentialSlotSelectionsListing listing h marks children ret markPool childPool fillerPool pools signatures).complete _,
        level_sequential_slot_tuple_roundtrip listing markPool childPool fillerPool signatures tuple⟩)

theorem level_fixed_slot_tuple_product_count (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (markPool childPool fillerPool : V → Prop)
    (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool)
    (signatures : List LevelSlotSignature) :
    finiteCardinality ⟨levelFixedSlotTupleListing listing markPool childPool fillerPool pools signatures⟩ =
    levelSequentialSlotLabelFactor (selectionSize listing.elements markPool)
      (selectionSize listing.elements childPool) (selectionSize listing.elements fillerPool) ret.isSome signatures := by
  have transported := cardinality_bijection
    ⟨levelFixedSlotTupleListing listing markPool childPool fillerPool pools signatures⟩
    ⟨levelSequentialSlotSelectionsListing listing h marks children ret markPool childPool fillerPool pools signatures⟩
    (levelFixedSlotTupleToSequential listing h marks children ret markPool childPool fillerPool signatures)
    (levelSequentialSlotToTuple listing h marks children ret markPool childPool fillerPool signatures)
    (level_sequential_slot_tuple_roundtrip listing markPool childPool fillerPool signatures)
    (level_sequential_slot_selection_roundtrip listing markPool childPool fillerPool signatures)
  exact transported.trans (level_sequential_slot_product_count listing colors markPool childPool fillerPool pools signatures)

end ReducibleFlow.Formal

