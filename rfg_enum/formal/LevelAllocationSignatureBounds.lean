module
public import LevelMarkedAllocationDecorationCounts

@[expose] public section

/-! Every actual complete allocation signature has a positive full size
bounded by the original non-entry labels and feasible color counts. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_allocation_signature_bounds (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) :
    0 < (levelSlotActualSignature listing (allocation.val i)).size ∧
    (levelSlotActualSignature listing (allocation.val i)).size ≤ listing.elements.length - 1 ∧
    (levelSlotActualSignature listing (allocation.val i)).markCount +
      (levelSlotActualSignature listing (allocation.val i)).childCount +
      bitValue (levelSlotActualSignature listing (allocation.val i)).absorbed ≤
      (levelSlotActualSignature listing (allocation.val i)).size := by
  refine ⟨level_ordered_slot_full_size_positive colors listing allocation.val i,
    level_ordered_slot_full_size_bound colors listing allocation.val allocation.property.1 i, ?_⟩
  have size := level_colored_slot_join_label_size colors listing (allocation.val i)
  change selectionSize listing.elements (allocation.val i).markLabels +
    selectionSize listing.elements (allocation.val i).childLabels + bitValue (allocation.val i).absorbed ≤
      selectionSize listing.elements (levelColoredSlotJoinedLabels (allocation.val i))
  omega

end ReducibleFlow.Formal

