module
public import LevelMarkedGraphCompleteConeSum

@[expose] public section

/-! Genuine all-cone/signature/key/own/assembly-DP outer execution.
Its source bridge instantiates exact canonical graph-count coefficients;
well-founded recursive coefficient evaluation remains a further bridge. -/
namespace ReducibleFlow.Formal

def levelSlotRecursiveCompleteOuterCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ c : Fin (parentSize + 1), ∀ word : LevelSlotSignatureWord parentSize c.val,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  ((finListing (parentSize + 1)).elements.map (fun c =>
    levelSlotRecursiveConeStratumCoefficient parentSize mu chi (parentSize - mu - chi - bitValue parentReturn)
      parentReturn c.val target (coefficients c))).sum

universe u
variable {V : Type u}

theorem level_refined_source_complete_native_outer_coefficient (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) (colors : LevelSlotColorSpec h marks children ret)
    {childBudget : Nat} (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ =
    levelSlotRecursiveCompleteOuterCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome target
      (fun _ word => levelSlotCanonicalRecursiveCoefficients (fun i => (word.val i).val)) := by
  have grouped := level_marked_graph_complete_cone_sum listing h (fun vertex => marks vertex ∨ children vertex) ret
    (levelMarkedRefinedGraphSelection listing h marks children ret
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  have counted := level_refined_source_native_signature_convolution_quotient listing h marks children ret c.val colors target
  rw [level_marked_input_filler_budget listing colors] at counted
  exact counted.symm

end ReducibleFlow.Formal

