module
public import LevelFixedSlotTupleCounts

@[expose] public section

/-! Numerical signatures read from actual original colored slot data,
with root color derived from its literal selected label membership. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

open Classical

noncomputable def levelSlotActualRootColor (data : LevelColoredSlotData h marks children ret) : LevelSlotRootColor :=
  if data.markLabels data.root then .mark else if data.childLabels data.root then .child else .filler

theorem level_slot_actual_root_color_selected (data : LevelColoredSlotData h marks children ret) :
    levelSlotRootPredicate (levelSlotActualRootColor data) data.markLabels data.childLabels data.fillerLabels data.root := by
  by_cases marked : data.markLabels data.root
  · simpa only [levelSlotActualRootColor, ite_eq_left marked, levelSlotRootPredicate] using marked
  · by_cases child : data.childLabels data.root
    · simpa only [levelSlotActualRootColor, ite_eq_right marked, ite_eq_left child, levelSlotRootPredicate] using child
    · simp only [levelSlotActualRootColor, ite_eq_right marked, ite_eq_right child, levelSlotRootPredicate]
      rcases data.rootSelected with first | second | third
      · exact False.elim (marked first)
      · exact False.elim (child second)
      · exact third

noncomputable def levelSlotActualSignature (listing : FiniteListing V)
    (data : LevelColoredSlotData h marks children ret) : LevelSlotSignature where
  size := selectionSize listing.elements (levelColoredSlotJoinedLabels data)
  markCount := selectionSize listing.elements data.markLabels
  childCount := selectionSize listing.elements data.childLabels
  absorbed := data.absorbed
  rootColor := levelSlotActualRootColor data

theorem level_slot_actual_signature_filler (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (data : LevelColoredSlotData h marks children ret) :
    levelSlotSignatureFiller (levelSlotActualSignature listing data) = selectionSize listing.elements data.fillerLabels := by
  have size := level_colored_slot_join_label_size colors listing data
  change selectionSize listing.elements (levelColoredSlotJoinedLabels data) -
    selectionSize listing.elements data.markLabels - selectionSize listing.elements data.childLabels -
    bitValue data.absorbed = selectionSize listing.elements data.fillerLabels
  omega

theorem level_slot_actual_signature_spec (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (data : LevelColoredSlotData h marks children ret) :
    LevelSlotSignatureSpec listing marks children (LevelOrdinaryFiller h marks children ret)
      (levelSlotActualSignature listing data) data := by
  refine ⟨{
    marked := data.markContained
    child := data.childContained
    filler := data.fillerContained
    markSize := rfl
    childSize := rfl
    fillerSize := (level_slot_actual_signature_filler listing colors data).symm
    returnFlag := rfl
    rootColor := level_slot_actual_root_color_selected data
  }, rfl⟩

end ReducibleFlow.Formal

