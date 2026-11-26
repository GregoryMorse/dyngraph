module
public import LevelSlotMasterLabelFactor

@[expose] public section

/-! The full-size coefficient on literal sequential color pools uses
exactly the original budgets minus the already allocated fiber counts. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_partial_prefix_master_label_factor (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (nodup : prior.Nodup)
    (colors : LevelSlotColorSpec h marks children ret) (s m x : Nat) (absorbed : Bool) (color : LevelSlotRootColor) :
    finiteCardinality ⟨levelSlotFullSizeStratumListing listing
      (LevelPartialRemainingColor partition prior marks) (LevelPartialRemainingColor partition prior children)
      (LevelPartialRemainingColor partition prior (LevelOrdinaryFiller h marks children ret))
      s m x absorbed color (level_partial_remaining_slot_pool_spec partition prior marks children ret)⟩ =
    levelSlotMasterLabelFactor
      (selectionSize listing.elements marks -
        (prior.map (fun c => selectionSize (levelPartialFiberListing listing partition c).elements (fun a => marks a.val))).sum)
      (selectionSize listing.elements children -
        (prior.map (fun c => selectionSize (levelPartialFiberListing listing partition c).elements (fun a => children a.val))).sum)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) -
        (prior.map (fun c => selectionSize (levelPartialFiberListing listing partition c).elements
          (fun a => LevelOrdinaryFiller h marks children ret a.val))).sum)
      s m x absorbed ret.isSome color := by
  rw [level_slot_full_size_stratum_count listing
    (LevelPartialRemainingColor partition prior marks) (LevelPartialRemainingColor partition prior children)
    (LevelPartialRemainingColor partition prior (LevelOrdinaryFiller h marks children ret))
    s m x absorbed color colors (level_partial_remaining_slot_pool_spec partition prior marks children ret)]
  rw [level_partial_remaining_color_budget listing partition prior nodup marks,
    level_partial_remaining_color_budget listing partition prior nodup children,
    level_partial_remaining_color_budget listing partition prior nodup (LevelOrdinaryFiller h marks children ret)]

end ReducibleFlow.Formal

