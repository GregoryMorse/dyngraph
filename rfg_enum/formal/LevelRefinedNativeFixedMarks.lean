module
public import LevelRefinedNativeTables

@[expose] public section

/-! Genuine all-order FL_p execution and the exact original fixed-mark
flat-strong family count on every finite proper marked input. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeFixedMarkCount (vertices marks : Nat) : Nat :=
  if vertices = 0 then 0 else levelRefinedNativeTotal (vertices - 1) marks 0 false

theorem level_refined_native_fixed_mark_empty (marks : Nat) :
    levelRefinedNativeFixedMarkCount 0 marks = 0 := by
  rw [levelRefinedNativeFixedMarkCount, ite_eq_left rfl]

theorem level_refined_native_fixed_mark_positive (vertices marks : Nat) (nonempty : vertices ≠ 0) :
    levelRefinedNativeFixedMarkCount vertices marks = levelRefinedNativeTotal (vertices - 1) marks 0 false := by
  rw [levelRefinedNativeFixedMarkCount, ite_eq_right nonempty]

theorem level_refined_native_fixed_mark_outside (vertices marks : Nat) (outside : vertices - 1 < marks) :
    levelRefinedNativeFixedMarkCount vertices marks = 0 := by
  unfold levelRefinedNativeFixedMarkCount
  by_cases empty : vertices = 0
  · exact ite_eq_left empty
  · rw [ite_eq_right empty]
    exact level_refined_native_total_invalid (vertices - 1) marks 0 false (by simp only [bitValue]; omega)

universe u
variable {V : Type u}

theorem level_marked_input_native_fixed_mark_count (listing : FiniteListing V) (h : V) (marks : V → Prop)
    (proper : ∀ vertex, marks vertex → vertex ≠ h) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h marks none⟩ =
      levelRefinedNativeFixedMarkCount listing.elements.length (selectionSize listing.elements marks) := by
  have colors : LevelSlotColorSpec h marks (fun _ => False) none :=
    ⟨proper, fun _ impossible => False.elim impossible, fun _ _ impossible => False.elim impossible,
      fun _ impossible => by cases impossible⟩
  have counted := level_marked_input_native_total_count listing colors
  have seeds : (fun vertex => marks vertex ∨ False) = marks := funext (fun vertex => or_false (marks vertex))
  rw [seeds] at counted
  have noChildren : selectionSize listing.elements (fun _ : V => False) = 0 := by
    apply (selection_size_zero_iff_absent listing (fun _ => False)).mpr
    intro _ impossible
    exact impossible
  rw [noChildren] at counted
  rw [level_refined_native_fixed_mark_positive _ _ (by
    have positive := finite_listing_positive listing h
    omega)]
  exact counted

end ReducibleFlow.Formal

