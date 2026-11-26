module
public import LevelRefinedSignatureWeights

@[expose] public section

/-! Genuine original refined source counts use the executable complete
label factors times proved constant original decoration weights. Only
the aggregate ordered sum is divided by c!, including empty strata. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (colors : LevelSlotColorSpec h marks children ret)
  (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)

local notation "selected" => levelMarkedRefinedGraphSelection listing h marks children ret entryKey childHistogram returnIn

theorem level_refined_source_signature_factors_scaled :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c selected⟩ * Factorial c =
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRefinedSignatureWeight listing colors (fun i => (word.val i).val) entryKey childHistogram returnIn)).sum := by
  have each (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :
      ((levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val)).elements.map (fun allocation =>
        finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)).sum =
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRefinedSignatureWeight listing colors (fun i => (word.val i).val) entryKey childHistogram returnIn := by
    have factor := level_refined_signature_weight_factor listing colors (fun i => (word.val i).val) entryKey childHistogram returnIn
    simpa only [levelSlotSignatureWordList] using factor
  have grouped := level_marked_graph_signature_sum_scaled listing h marks children ret c selected colors
  simp only [each] at grouped
  exact grouped

theorem level_refined_source_signature_factors_quotient :
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRefinedSignatureWeight listing colors (fun i => (word.val i).val) entryKey childHistogram returnIn)).sum / Factorial c =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c selected⟩ := by
  rw [← level_refined_source_signature_factors_scaled listing h marks children ret c colors entryKey childHistogram returnIn]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

