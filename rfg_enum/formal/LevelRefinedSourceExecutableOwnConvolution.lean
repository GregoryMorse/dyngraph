module
public import LevelRecursiveExecutableOwnConvolution

@[expose] public section

/-! ORIGINAL source-count and aggregate quotient identities with the
proved executable own-bit loop. The native assembly/master bridges remain. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (colors : LevelSlotColorSpec h marks children ret) {childBudget : Nat}
  (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget)

theorem level_refined_source_executable_own_convolution_scaled :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ * Factorial c =
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRecursiveExecutableOwnConvolutionWeight listing colors (fun i => (word.val i).val) target)).sum := by
  have grouped := level_refined_source_finite_key_convolution_scaled listing h marks children ret c colors
    (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)
  simp only [level_recursive_finite_key_executable_own_convolution listing colors] at grouped
  exact grouped

theorem level_refined_source_executable_own_convolution_quotient :
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelRecursiveExecutableOwnConvolutionWeight listing colors (fun i => (word.val i).val) target)).sum / Factorial c =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ := by
  rw [← level_refined_source_executable_own_convolution_scaled listing h marks children ret c colors target]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

