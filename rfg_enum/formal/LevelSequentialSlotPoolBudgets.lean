module
public import LevelSequentialSlotFamilies

@[expose] public section

/-! Every actual head choice removes its fixed color sizes from the
literal pools. The successor budgets are independent of its labels/root. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_sequential_slot_head_pool_budgets (listing : FiniteListing V)
    (markPool childPool fillerPool : V → Prop) (signature : LevelSlotSignature)
    (head : LevelSlotFullSizeStratum listing h marks children ret markPool childPool fillerPool
      signature.size signature.markCount signature.childCount signature.absorbed signature.rootColor) :
    selectionSize listing.elements (fun v => markPool v ∧ ¬ head.val.val.markLabels v) =
      selectionSize listing.elements markPool - signature.markCount ∧
    selectionSize listing.elements (fun v => childPool v ∧ ¬ head.val.val.childLabels v) =
      selectionSize listing.elements childPool - signature.childCount ∧
    selectionSize listing.elements (fun v => fillerPool v ∧ ¬ head.val.val.fillerLabels v) =
      selectionSize listing.elements fillerPool - levelSlotSignatureFiller signature :=
  ⟨level_slot_remaining_color_budget listing markPool signature.markCount
      ⟨head.val.val.markLabels, head.val.property.marked, head.val.property.markSize⟩,
   level_slot_remaining_color_budget listing childPool signature.childCount
      ⟨head.val.val.childLabels, head.val.property.child, head.val.property.childSize⟩,
   level_slot_remaining_color_budget listing fillerPool (levelSlotSignatureFiller signature)
      ⟨head.val.val.fillerLabels, head.val.property.filler, head.val.property.fillerSize⟩⟩

end ReducibleFlow.Formal

