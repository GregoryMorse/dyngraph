module
public import LevelRecursiveFiniteKeyConvolution

@[expose] public section

/-! The complete finite coefficient-key convolution counts the ORIGINAL
refined source stratum. The coefficient fibers and own-choice cardinalities
are mathematical counts; this identity does not assume a native evaluator. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (colors : LevelSlotColorSpec h marks children ret)
  (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)

theorem level_refined_source_finite_key_convolution_scaled :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret entryKey childHistogram returnIn)⟩ * Factorial c =
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRecursiveFiniteKeyConvolutionWeight listing colors (fun i => (word.val i).val) entryKey childHistogram returnIn)).sum := by
  have grouped := level_refined_source_arithmetic_weights_scaled listing h marks children ret c colors entryKey childHistogram returnIn
  simp only [level_recursive_signature_finite_key_convolution listing colors] at grouped
  exact grouped

theorem level_refined_source_finite_key_convolution_quotient :
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRecursiveFiniteKeyConvolutionWeight listing colors (fun i => (word.val i).val) entryKey childHistogram returnIn)).sum / Factorial c =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret entryKey childHistogram returnIn)⟩ := by
  rw [← level_refined_source_finite_key_convolution_scaled listing h marks children ret c colors entryKey childHistogram returnIn]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

