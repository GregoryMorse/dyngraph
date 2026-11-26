module
public import LevelFixedSlotArrayTupleMaps

@[expose] public section

/-! The genuine indexed fixed-signature family has the same executable
ordered allocation product as its complete tuple representation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

noncomputable def levelFixedSlotArrayListing (listing : FiniteListing V)
    (markPool childPool fillerPool : V → Prop)
    (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool)
    (signatures : List LevelSlotSignature) :
    FiniteListing (LevelFixedSlotArray listing h marks children ret markPool childPool fillerPool signatures) :=
  listingFromCover
    ((levelFixedSlotTupleListing listing markPool childPool fillerPool pools signatures).elements.map
      (levelFixedSlotTupleToArray listing h marks children ret markPool childPool fillerPool signatures))
    (fun array => List.mem_map.mpr
      ⟨levelFixedSlotArrayToTuple listing h marks children ret markPool childPool fillerPool signatures array,
        (levelFixedSlotTupleListing listing markPool childPool fillerPool pools signatures).complete _,
        level_fixed_slot_tuple_array_roundtrip listing h marks children ret markPool childPool fillerPool signatures array⟩)

theorem level_fixed_slot_array_product_count (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (markPool childPool fillerPool : V → Prop)
    (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool) (signatures : List LevelSlotSignature) :
    finiteCardinality ⟨levelFixedSlotArrayListing listing markPool childPool fillerPool pools signatures⟩ =
    levelSequentialSlotLabelFactor (selectionSize listing.elements markPool) (selectionSize listing.elements childPool)
      (selectionSize listing.elements fillerPool) ret.isSome signatures := by
  have transported := cardinality_bijection
    ⟨levelFixedSlotArrayListing listing markPool childPool fillerPool pools signatures⟩
    ⟨levelFixedSlotTupleListing listing markPool childPool fillerPool pools signatures⟩
    (levelFixedSlotArrayToTuple listing h marks children ret markPool childPool fillerPool signatures)
    (levelFixedSlotTupleToArray listing h marks children ret markPool childPool fillerPool signatures)
    (level_fixed_slot_tuple_array_roundtrip listing h marks children ret markPool childPool fillerPool signatures)
    (level_fixed_slot_array_tuple_roundtrip listing h marks children ret markPool childPool fillerPool signatures)
  exact transported.trans (level_fixed_slot_tuple_product_count listing colors markPool childPool fillerPool pools signatures)

end ReducibleFlow.Formal

