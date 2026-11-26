module
public import LevelNativeFullChildReturnSource

@[expose] public section

/-! Complete ORIGINAL full-child/return source marginals on proved numeric
frames, specialized to the canonical palette without dependent proxy keys. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_marked_native_full_child_return_frame_count (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) (colors : LevelSlotColorSpec h marks children ret)
    (parentSize mu chi : Nat) (parentReturn : Bool)
    (size : listing.elements.length - 1 = parentSize)
    (marked : selectionSize listing.elements marks = mu) (child : selectionSize listing.elements children = chi)
    (returned : ret.isSome = parentReturn) (wanted : LevelBoundedDegreeShot parentSize → Nat) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelMarkedFullChildReturnSelection listing children ret (levelLiftFiniteChildHistogram parentSize wanted) returnIn)⟩ =
        levelRefinedNativeFullChildReturnMarginal parentSize mu chi parentReturn wanted returnIn := by
  cases size
  cases marked
  cases child
  cases returned
  exact level_marked_native_full_child_return_marginal_count listing colors wanted returnIn

theorem level_numeric_native_full_child_return_count (parentSize mu chi : Nat) (parentReturn : Bool)
    (wanted : LevelBoundedDegreeShot parentSize → Nat) (returnIn : Nat)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) :
    finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing parentSize mu chi parentReturn)
        (levelNumericInputEntry parentSize mu chi parentReturn)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn parentSize mu chi parentReturn))
      (LevelMarkedFullChildReturnSelection (levelNumericInputListing parentSize mu chi parentReturn) LevelNumericInputChild
        (levelNumericInputReturn parentSize mu chi parentReturn) (levelLiftFiniteChildHistogram parentSize wanted) returnIn)⟩ =
          levelRefinedNativeFullChildReturnMarginal parentSize mu chi parentReturn wanted returnIn :=
  level_marked_native_full_child_return_frame_count (levelNumericInputListing parentSize mu chi parentReturn)
    (levelNumericInputEntry parentSize mu chi parentReturn)
    (@LevelNumericInputMark parentSize mu chi parentReturn) (@LevelNumericInputChild parentSize mu chi parentReturn)
    (levelNumericInputReturn parentSize mu chi parentReturn) (levelNumericInputColorSpec parentSize mu chi parentReturn)
    parentSize mu chi parentReturn (level_numeric_input_parent_size parentSize mu chi parentReturn guard)
    (level_numeric_input_mark_count parentSize mu chi parentReturn) (level_numeric_input_child_count parentSize mu chi parentReturn)
    (level_numeric_input_return_flag parentSize mu chi parentReturn) wanted returnIn

end ReducibleFlow.Formal

