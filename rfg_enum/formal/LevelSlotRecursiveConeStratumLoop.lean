module
public import LevelSlotSignatureExecutableWords

@[expose] public section

/-! A genuine complete numeric signature/convolution loop for each
cone stratum, retaining aggregate c! division and supplied coefficients. -/
namespace ReducibleFlow.Formal

def levelSlotRecursiveConeStratumSum (parentSize mu chi ordinaryCount : Nat) (parentReturn : Bool) (c : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize c,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  ((levelSlotSignatureWordExecutableListing parentSize c).elements.map (fun word =>
    levelCompleteSlotLabelFactor mu chi ordinaryCount parentReturn (levelSlotSignatureWordList word) *
    levelSlotRecursiveCoefficientConvolution (fun i => (word.val i).val)
      (levelSlotRecursiveFreeCount parentSize (fun i => (word.val i).val))
      (levelSlotRecursiveResidualReturn parentReturn (fun i => (word.val i).val)) target (coefficients word))).sum

def levelSlotRecursiveConeStratumCoefficient (parentSize mu chi ordinaryCount : Nat) (parentReturn : Bool) (c : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize c,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  levelSlotRecursiveConeStratumSum parentSize mu chi ordinaryCount parentReturn c target coefficients / Factorial c

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (colors : LevelSlotColorSpec h marks children ret) {childBudget : Nat}
  (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget)
include colors

theorem level_refined_source_native_signature_convolution_scaled :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ * Factorial c =
    levelSlotRecursiveConeStratumSum (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret))
      ret.isSome c target (fun word => levelSlotCanonicalRecursiveCoefficients (fun i => (word.val i).val)) := by
  have original := level_refined_source_allocation_independent_convolution_scaled listing h marks children ret c colors target
  have executable := level_slot_signature_word_executable_weighted_sum (listing.elements.length - 1) c
    (fun word => levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
      levelSlotCanonicalRecursiveConvolution (listing.elements.length - 1) ret.isSome (fun i => (word.val i).val) target)
  exact original.trans executable.symm

theorem level_refined_source_native_signature_convolution_quotient :
    levelSlotRecursiveConeStratumCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret))
      ret.isSome c target (fun word => levelSlotCanonicalRecursiveCoefficients (fun i => (word.val i).val)) =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun vertex => marks vertex ∨ children vertex) ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ := by
  unfold levelSlotRecursiveConeStratumCoefficient
  rw [← level_refined_source_native_signature_convolution_scaled listing h marks children ret c colors target]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

