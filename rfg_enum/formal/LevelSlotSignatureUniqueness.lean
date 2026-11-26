module
public import LevelMarkedCompleteFixedSlots

@[expose] public section

/-! Exact signature uniqueness follows from the original color/root
membership, full size and fixed numerical fields of each slot. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_slot_signature_ext {first second : LevelSlotSignature}
    (size : first.size = second.size) (marked : first.markCount = second.markCount)
    (child : first.childCount = second.childCount) (absorbed : first.absorbed = second.absorbed)
    (color : first.rootColor = second.rootColor) : first = second := by
  cases first
  cases second
  cases size
  cases marked
  cases child
  cases absorbed
  cases color
  rfl

theorem level_slot_root_color_unique (colors : LevelSlotColorSpec h marks children ret)
    (data : LevelColoredSlotData h marks children ret) (color : LevelSlotRootColor)
    (selected : levelSlotRootPredicate color data.markLabels data.childLabels data.fillerLabels data.root) :
    levelSlotActualRootColor data = color := by
  classical
  cases color with
  | mark =>
      change data.markLabels data.root at selected
      simp only [levelSlotActualRootColor, ite_eq_left selected]
  | child =>
      change data.childLabels data.root at selected
      have notMarked : ¬ data.markLabels data.root := fun marked =>
        colors.disjoint data.root (data.markContained data.root marked) (data.childContained data.root selected)
      simp only [levelSlotActualRootColor, ite_eq_right notMarked, ite_eq_left selected]
  | filler =>
      change data.fillerLabels data.root at selected
      have ordinary := data.fillerContained data.root selected
      have notMarked : ¬ data.markLabels data.root := fun marked => ordinary.2.1 (data.markContained data.root marked)
      have notChild : ¬ data.childLabels data.root := fun child => ordinary.2.2.1 (data.childContained data.root child)
      simp only [levelSlotActualRootColor, ite_eq_right notMarked, ite_eq_right notChild]

theorem level_slot_signature_spec_unique (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (markPool childPool fillerPool : V → Prop) (signature : LevelSlotSignature)
    (data : LevelColoredSlotData h marks children ret)
    (valid : LevelSlotSignatureSpec listing markPool childPool fillerPool signature data) :
    levelSlotActualSignature listing data = signature :=
  level_slot_signature_ext valid.2 valid.1.markSize valid.1.childSize valid.1.returnFlag
    (level_slot_root_color_unique colors data signature.rootColor valid.1.rootColor)

theorem level_fixed_slot_array_actual_signatures (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (array : LevelFixedSlotArray listing h marks children ret markPool childPool fillerPool signatures) :
    List.ofFn (fun i => levelSlotActualSignature listing (array.val i)) = signatures := by
  have every : (fun i => levelSlotActualSignature listing (array.val i)) = (fun i : Fin signatures.length => signatures[i.val]) :=
    funext fun i => level_slot_signature_spec_unique listing colors markPool childPool fillerPool signatures[i.val]
      (array.val i) (array.property.1 i)
  rw [every]
  exact List.ofFn_getElem

theorem level_complete_fixed_slot_actual_signatures (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : List LevelSlotSignature) (array : LevelCompleteFixedSlotArray listing h marks children ret signatures) :
    List.ofFn (fun i => levelSlotActualSignature listing (array.val.val i)) = signatures :=
  level_fixed_slot_array_actual_signatures listing colors marks children (LevelOrdinaryFiller h marks children ret)
    signatures (levelCompleteFixedSlotExtract listing h marks children ret signatures array).val

end ReducibleFlow.Formal

