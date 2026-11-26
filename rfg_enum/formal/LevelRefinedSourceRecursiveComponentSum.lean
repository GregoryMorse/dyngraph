module
public import LevelRecursiveSignatureSourceWeights

@[expose] public section

/-! The entire ORIGINAL refined source count has a complete finite
signature sum of executable label factors times actual independent
assembly/content/escape sums. Only the aggregate is divided by c!. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (colors : LevelSlotColorSpec h marks children ret)
  (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)

local notation "selected" => levelMarkedRefinedGraphSelection listing h marks children ret entryKey childHistogram returnIn

theorem level_refined_source_recursive_component_sum_scaled :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c selected⟩ * Factorial c =
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRecursiveSignatureAssemblyContentWeight listing colors (fun i => (word.val i).val) entryKey childHistogram returnIn)).sum := by
  have grouped := level_refined_source_signature_factors_scaled listing h marks children ret c colors entryKey childHistogram returnIn
  simp only [level_refined_signature_recursive_assembly_content listing colors] at grouped
  exact grouped

theorem level_refined_source_recursive_component_sum_quotient :
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRecursiveSignatureAssemblyContentWeight listing colors (fun i => (word.val i).val) entryKey childHistogram returnIn)).sum / Factorial c =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c selected⟩ := by
  rw [← level_refined_source_recursive_component_sum_scaled listing h marks children ret c colors entryKey childHistogram returnIn]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

