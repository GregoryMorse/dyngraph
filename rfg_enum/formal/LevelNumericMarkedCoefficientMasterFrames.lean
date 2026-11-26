module
public import LevelRefinedNativeRecursion

@[expose] public section

/-! The ORIGINAL graph coefficient master equation on any genuine input
frame with proved numeric sizes. No recursive evaluator correctness is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_numeric_marked_coefficient_master_frame (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) (colors : LevelSlotColorSpec h marks children ret)
    (parentSize mu chi : Nat) (parentReturn : Bool)
    (size : listing.elements.length - 1 = parentSize)
    (marked : selectionSize listing.elements marks = mu) (child : selectionSize listing.elements children = chi)
    (returned : ret.isSome = parentReturn) (target : LevelFiniteRefinedKey parentSize chi) :
    levelNumericMarkedCoefficient parentSize mu chi parentReturn
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
    levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn target
      (fun _ word => levelSlotCanonicalRecursiveCoefficients (fun i => (word.val i).val)) := by
  cases size
  cases marked
  cases child
  cases returned
  have canonical := level_marked_input_coefficient_count listing colors
    (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)
  have outer := level_refined_source_complete_native_outer_coefficient listing h marks children ret colors target
  exact canonical.symm.trans outer

end ReducibleFlow.Formal

