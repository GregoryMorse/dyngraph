module
public import LevelRecursiveAllocationIndependentConvolution

@[expose] public section

/-! Original source counts on pure scalar convolution inputs. There is
no allocation-head selection; canonical recursive coefficients remain counts. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (colors : LevelSlotColorSpec h marks children ret) {childBudget : Nat}
  (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget)

include colors

theorem level_refined_source_allocation_independent_convolution_scaled :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ * Factorial c =
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelSlotCanonicalRecursiveConvolution (listing.elements.length - 1) ret.isSome (fun i => (word.val i).val) target)).sum := by
  have grouped := level_refined_source_assembly_dp_convolution_scaled listing h marks children ret c colors target
  simp only [levelSlotSignatureWordList, level_recursive_weighted_allocation_independent_convolution listing colors] at grouped
  exact grouped

theorem level_refined_source_allocation_independent_convolution_quotient :
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelSlotCanonicalRecursiveConvolution (listing.elements.length - 1) ret.isSome (fun i => (word.val i).val) target)).sum / Factorial c =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ := by
  rw [← level_refined_source_allocation_independent_convolution_scaled listing h marks children ret c colors target]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

