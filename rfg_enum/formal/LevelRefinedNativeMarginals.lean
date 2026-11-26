module
public import LevelMarkedNativeMarginalFamilies

@[expose] public section

/-! Genuine complete native G key sums count ENTIRE original selected
source families. Selection is executable and every full key is included once. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeMarginal (parentSize mu chi : Nat) (parentReturn : Bool)
    (selected : LevelFiniteRefinedKey parentSize chi → Bool) : Nat :=
  ((levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map
    (fun key => if selected key then levelRefinedNativeCoefficient parentSize mu chi parentReturn key else 0)).sum

theorem level_refined_native_marginal_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (selected : LevelFiniteRefinedKey parentSize chi → Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeMarginal parentSize mu chi parentReturn selected = 0 := by
  unfold levelRefinedNativeMarginal
  apply Eq.trans _ (sum_map_zero_weights (levelFiniteRefinedKeyExecutableListing parentSize chi).elements)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [level_refined_native_coefficient_invalid parentSize mu chi parentReturn key invalid]
  cases selected key <;> rfl

universe u
variable {V : Type u}

theorem level_marked_native_marginal_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (selected : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children) → Bool) :
    finiteCardinality ⟨levelMarkedSelectedKeyGraphListing listing h (fun vertex => marks vertex ∨ children vertex) children ret selected⟩ =
      levelRefinedNativeMarginal (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome selected := by
  have grouped := level_marked_selected_key_fiber_count listing h (fun vertex => marks vertex ∨ children vertex) children ret selected
  apply grouped.trans
  apply Eq.trans _ (weighted_subtype_sum
    (levelFiniteRefinedKeyExecutableListing (listing.elements.length - 1) (selectionSize listing.elements children))
    (fun key => selected key = true)
    (levelRefinedNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome))
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_marked_finite_key_native_coefficient_count listing colors key.val

end ReducibleFlow.Formal

