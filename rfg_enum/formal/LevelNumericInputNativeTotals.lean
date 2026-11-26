module
public import LevelRefinedNativeFixedMarks

@[expose] public section

/-! Complete native totals count the FULL ORIGINAL canonical input
family for every valid numeric budget, including the singleton boundary. -/
namespace ReducibleFlow.Formal

theorem level_numeric_input_native_total_count (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) :
    finiteCardinality ⟨levelMarkedFlatGraphListing (levelNumericInputListing parentSize mu chi parentReturn)
      (levelNumericInputEntry parentSize mu chi parentReturn)
      (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
      (levelNumericInputReturn parentSize mu chi parentReturn)⟩ =
      levelRefinedNativeTotal parentSize mu chi parentReturn := by
  have counted := level_marked_input_native_total_count (levelNumericInputListing parentSize mu chi parentReturn)
    (levelNumericInputColorSpec parentSize mu chi parentReturn)
  rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard,
    level_numeric_input_mark_count, level_numeric_input_child_count, level_numeric_input_return_flag] at counted
  exact counted

end ReducibleFlow.Formal

