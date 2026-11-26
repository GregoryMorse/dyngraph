module
public import LevelColoredSlotInverseMaps

@[expose] public section

/-! Exact color and return cardinalities of the literal pointed block,
and the original s-m-x-r ordinary filler count. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

open Classical

theorem level_pointed_slot_local_color_count (listing : FiniteListing V) (block : LevelPointedSlotBlock V h ret)
    (color : V → Prop) :
    selectionSize (subtypeListing listing block.val.1).elements (fun a => color a.val) =
      selectionSize listing.elements (fun v => block.val.1 v ∧ color v) := by
  have count := contained_selection_size listing (S := block.val.1) (P := fun v => block.val.1 v ∧ color v)
    (fun _ hit => hit.1)
  have predicates : subsetRestriction block.val.1 (fun v => block.val.1 v ∧ color v) =
      (fun a : {v : V // block.val.1 v} => color a.val) := by
    funext a
    exact propext ⟨And.right, fun colored => ⟨a.property, colored⟩⟩
  rw [predicates] at count
  exact count

theorem level_pointed_slot_return_label_count (listing : FiniteListing V) (block : LevelPointedSlotBlock V h ret) :
    selectionSize listing.elements (fun v => block.val.1 v ∧ ret = some v) =
      bitValue (levelSlotAbsorbedReturnFlag block.val.1 ret) := by
  rw [selection_size_unique_bit_indicator listing (fun v => block.val.1 v ∧ ret = some v)
    (fun a b first second => Option.some.inj (first.2.symm.trans second.2))]
  apply congrArg bitValue
  apply Bool.eq_iff_iff.mpr
  rw [level_slot_absorbed_return_flag_iff]
  simp [and_comm]

variable (colors : LevelSlotColorSpec h marks children ret)

include colors in
theorem level_pointed_slot_label_size (listing : FiniteListing V) (block : LevelPointedSlotBlock V h ret) :
    selectionSize listing.elements block.val.1 =
    selectionSize listing.elements (levelPointedSlotSplit (marks := marks) (children := children) block).markLabels +
    selectionSize listing.elements (levelPointedSlotSplit (marks := marks) (children := children) block).childLabels +
    bitValue (levelPointedSlotSplit (marks := marks) (children := children) block).absorbed +
    selectionSize listing.elements (levelPointedSlotSplit (marks := marks) (children := children) block).fillerLabels := by
  let carrier := subtypeListing listing block.val.1
  have size := level_disjoint_colored_label_size carrier.elements (fun a => marks a.val) (fun a => children a.val)
    (fun a => ret = some a.val) (fun a => colors.disjoint a.val)
    (fun a returned => (colors.properReturn a.val returned).2)
  have fillers : (fun a : {v : V // block.val.1 v} => ¬ marks a.val ∧ ¬ children a.val ∧ ¬ ret = some a.val) =
      (fun a => LevelOrdinaryFiller h marks children ret a.val) := by
    funext a
    simp [LevelOrdinaryFiller, block.property.entryExcluded a.val a.property]
  rw [fillers] at size
  dsimp only [carrier] at size
  rw [selection_size_listing, level_pointed_slot_local_color_count listing block marks,
    level_pointed_slot_local_color_count listing block children,
    level_pointed_slot_local_color_count listing block (fun v => ret = some v),
    level_pointed_slot_local_color_count listing block (LevelOrdinaryFiller h marks children ret),
    level_pointed_slot_return_label_count] at size
  exact size

include colors in
theorem level_pointed_slot_filler_label_size (listing : FiniteListing V) (block : LevelPointedSlotBlock V h ret) :
    selectionSize listing.elements block.val.1 -
    selectionSize listing.elements (levelPointedSlotSplit (marks := marks) (children := children) block).markLabels -
    selectionSize listing.elements (levelPointedSlotSplit (marks := marks) (children := children) block).childLabels -
    bitValue (levelPointedSlotSplit (marks := marks) (children := children) block).absorbed =
    selectionSize listing.elements (levelPointedSlotSplit (marks := marks) (children := children) block).fillerLabels := by
  have size := level_pointed_slot_label_size colors listing block
  omega

include colors in
theorem level_colored_slot_join_label_size (listing : FiniteListing V) (data : LevelColoredSlotData h marks children ret) :
    selectionSize listing.elements (levelColoredSlotJoinedLabels data) =
    selectionSize listing.elements data.markLabels + selectionSize listing.elements data.childLabels +
      bitValue data.absorbed + selectionSize listing.elements data.fillerLabels := by
  have size := level_pointed_slot_label_size colors listing (levelColoredSlotJoin colors data)
  rw [level_pointed_slot_split_join colors data] at size
  exact size

end ReducibleFlow.Formal

