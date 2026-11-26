module
public import LevelSlotNumericLabelMaps

@[expose] public section

/-! A genuine executable one-slot label coefficient and its all-order
cardinality bridge, including the impossible absorbed-return case. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

open Classical

variable (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
  (m x z : Nat) (absorbed : Bool) (color : LevelSlotRootColor)

theorem level_slot_numeric_return_admissible
    (data : LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool m x z absorbed color) :
    absorbed = true → ret.isSome = true :=
  fun flag => data.val.returnPresent (data.property.returnFlag.trans flag)

noncomputable def levelSlotNumericStratumListing (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool) :
    FiniteListing (LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool m x z absorbed color) :=
  if admissible : absorbed = true → ret.isSome = true then
    listingFromCover
      ((levelSlotRootedSelectionsListing listing markPool childPool fillerPool m x z color).elements.map
        (levelSlotNumericJoin listing markPool childPool fillerPool m x z absorbed color pools admissible))
      (fun data => List.mem_map.mpr
        ⟨levelSlotNumericExtract listing markPool childPool fillerPool m x z absorbed color data,
          (levelSlotRootedSelectionsListing listing markPool childPool fillerPool m x z color).complete _,
          level_slot_numeric_join_extract listing markPool childPool fillerPool m x z absorbed color pools admissible data⟩)
  else {
    elements := []
    nodup := List.nodup_nil
    complete := fun data => False.elim
      (admissible (level_slot_numeric_return_admissible listing markPool childPool fillerPool m x z absorbed color data))
  }

def levelSlotLabelFactor (mu chi phi m x z : Nat) (absorbed present : Bool) (color : LevelSlotRootColor) : Nat :=
  if (!absorbed || present) = true then
    Binomial mu m * Binomial chi x * Binomial phi z * levelSlotRootChoiceCount color m x z
  else 0

theorem level_slot_return_guard (absorbed present : Bool) :
    (!absorbed || present) = true ↔ (absorbed = true → present = true) := by
  cases absorbed <;> cases present <;> simp

theorem level_slot_numeric_stratum_count (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool) :
    finiteCardinality ⟨levelSlotNumericStratumListing listing markPool childPool fillerPool m x z absorbed color pools⟩ =
    levelSlotLabelFactor (selectionSize listing.elements markPool) (selectionSize listing.elements childPool)
      (selectionSize listing.elements fillerPool) m x z absorbed ret.isSome color := by
  by_cases admissible : absorbed = true → ret.isSome = true
  · have guard := (level_slot_return_guard absorbed ret.isSome).mpr admissible
    rw [levelSlotLabelFactor, ite_eq_left guard]
    have moved := cardinality_bijection
      ⟨levelSlotNumericStratumListing listing markPool childPool fillerPool m x z absorbed color pools⟩
      ⟨levelSlotRootedSelectionsListing listing markPool childPool fillerPool m x z color⟩
      (levelSlotNumericExtract listing markPool childPool fillerPool m x z absorbed color)
      (levelSlotNumericJoin listing markPool childPool fillerPool m x z absorbed color pools admissible)
      (level_slot_numeric_join_extract listing markPool childPool fillerPool m x z absorbed color pools admissible)
      (level_slot_numeric_extract_join listing markPool childPool fillerPool m x z absorbed color pools admissible)
    exact moved.trans (level_slot_rooted_selections_count listing markPool childPool fillerPool m x z color)
  · have guard : ¬ (!absorbed || ret.isSome) = true := fun flag =>
      admissible ((level_slot_return_guard absorbed ret.isSome).mp flag)
    rw [levelSlotLabelFactor, ite_eq_right guard]
    exact cardinality_empty _ (fun data =>
      admissible (level_slot_numeric_return_admissible listing markPool childPool fillerPool m x z absorbed color data))

theorem level_slot_numeric_stratum_size (colors : LevelSlotColorSpec h marks children ret)
    (data : LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool m x z absorbed color) :
    selectionSize listing.elements (levelColoredSlotJoinedLabels data.val) = m + x + bitValue absorbed + z := by
  have size := level_colored_slot_join_label_size colors listing data.val
  rw [data.property.markSize, data.property.childSize, data.property.fillerSize, data.property.returnFlag] at size
  exact size

end ReducibleFlow.Formal

