module
public import LevelCompleteIndexedAllocations

@[expose] public section

/-! Complete graph-free allocation listings on the original labels.
These witness finiteness of the independent allocation base. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

noncomputable def levelOrderedPointedSlotDataListing (listing : FiniteListing V) (h : V) (c : Nat) :
    FiniteListing (LevelOrderedPointedSlotData V h c) :=
  subtypeListing (productListing
    (functionListing (finListing c) (predicateListing listing.elements listing.complete) (fun _ => False))
    (functionListing (finListing c) listing h)) _

noncomputable def levelOrderedColoredPointedSlotsListing (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) (c : Nat) :
    FiniteListing (LevelOrderedColoredPointedSlots V h marks children ret c) :=
  subtypeListing (levelOrderedPointedSlotDataListing listing h c) _

noncomputable def levelColoredSlotArrayListing (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) :
    FiniteListing (LevelColoredSlotArray h marks children ret c) :=
  listingFromCover
    ((levelOrderedColoredPointedSlotsListing listing h marks children ret c).elements.map (levelOrderedColoredSlotsSplit colors))
    (fun allocation => List.mem_map.mpr
      ⟨levelOrderedColoredSlotsJoin colors allocation,
        (levelOrderedColoredPointedSlotsListing listing h marks children ret c).complete _,
        level_ordered_colored_slots_split_join colors allocation⟩)

end ReducibleFlow.Formal

