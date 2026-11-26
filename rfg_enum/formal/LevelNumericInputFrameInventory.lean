module
public import LevelNumericMarkedCoefficientMasterFrames

@[expose] public section

/-! Genuine canonical input frames have the exact original numeric
parent/mark/child/return inventory. No graph inhabitant is required. -/
namespace ReducibleFlow.Formal

theorem levelNumericInputColorSpec (parentSize mu chi : Nat) (parentReturn : Bool) :
    LevelSlotColorSpec (levelNumericInputEntry parentSize mu chi parentReturn)
      (@LevelNumericInputMark parentSize mu chi parentReturn) (@LevelNumericInputChild parentSize mu chi parentReturn)
      (levelNumericInputReturn parentSize mu chi parentReturn) where
  markNonroot := by
    intro vertex marked same
    subst vertex
    cases marked
  childNonroot := by
    intro vertex child same
    subst vertex
    cases child
  disjoint := by
    intro vertex marked child
    change vertex.fst = .inr (some false) at marked
    change vertex.fst = .inr (some true) at child
    cases marked.symm.trans child
  properReturn := by
    intro vertex returned
    have color := (level_numeric_input_return_color parentSize mu chi parentReturn vertex).mp returned
    refine ⟨?_, ?_, ?_⟩
    · intro same
      have entryColor := congrArg Sigma.fst same
      change vertex.fst = .inl false at entryColor
      cases color.symm.trans entryColor
    · intro marked
      change vertex.fst = .inr (some false) at marked
      cases color.symm.trans marked
    · intro child
      change vertex.fst = .inr (some true) at child
      cases color.symm.trans child

theorem level_numeric_input_parent_size (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) :
    (levelNumericInputListing parentSize mu chi parentReturn).elements.length - 1 = parentSize := by
  change (listSigma levelNumericInputColorListing.elements
    (fun color => (finListing (levelNumericInputPopulation parentSize mu chi parentReturn color)).elements)).length - 1 = parentSize
  rw [listSigma_length]
  simp only [fin_listing_length, levelNumericInputColorListing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    levelNumericInputPopulation, Nat.add_zero]
  omega

theorem level_numeric_input_mark_count (parentSize mu chi : Nat) (parentReturn : Bool) :
    selectionSize (levelNumericInputListing parentSize mu chi parentReturn).elements LevelNumericInputMark = mu := by
  have counted := level_numeric_input_color_fiber_size parentSize mu chi parentReturn (.inr (some false))
  change (subtypeListing (levelNumericInputListing parentSize mu chi parentReturn)
    (fun vertex => vertex.fst = .inr (some false))).elements.length = mu at counted
  rw [selection_size_listing] at counted
  exact counted

theorem level_numeric_input_child_count (parentSize mu chi : Nat) (parentReturn : Bool) :
    selectionSize (levelNumericInputListing parentSize mu chi parentReturn).elements LevelNumericInputChild = chi := by
  have counted := level_numeric_input_color_fiber_size parentSize mu chi parentReturn (.inr (some true))
  change (subtypeListing (levelNumericInputListing parentSize mu chi parentReturn)
    (fun vertex => vertex.fst = .inr (some true))).elements.length = chi at counted
  rw [selection_size_listing] at counted
  exact counted

end ReducibleFlow.Formal

