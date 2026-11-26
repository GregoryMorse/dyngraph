module
public import LevelSlotRecursiveCoefficientConvolution

@[expose] public section

/-! Exact scalar normalization eliminates proof-only allocation-head
selection in EVERY guarded weighted source term, including empty strata. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_recursive_weighted_allocation_independent_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) *
      levelRecursiveAssemblyDPCoefficientConvolutionWeight listing colors signatures target =
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) *
      levelSlotCanonicalRecursiveConvolution (listing.elements.length - 1) ret.isSome signatures target := by
  unfold levelRecursiveAssemblyDPCoefficientConvolutionWeight
  cases choices : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil =>
      have counted := level_signature_allocation_stratum_count listing colors c signatures
      have sized := cardinality_from_listing ⟨levelSignatureAllocationStratumListing listing colors c signatures⟩
        (levelSignatureAllocationStratumListing listing colors c signatures)
      rw [choices] at sized
      have zero : levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
          (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) = 0 :=
        counted.symm.trans sized
      simp only [zero, Nat.zero_mul]
  | cons allocation rest =>
      apply congrArg (fun value =>
        levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
          (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) * value)
      change levelSlotRecursiveCoefficientConvolution signatures
        (levelRecursiveAllocationFreeCount listing colors allocation.val)
        (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome target
        (levelSlotCanonicalRecursiveCoefficients signatures) =
        levelSlotRecursiveCoefficientConvolution signatures (levelSlotRecursiveFreeCount (listing.elements.length - 1) signatures)
          (levelSlotRecursiveResidualReturn ret.isSome signatures) target (levelSlotCanonicalRecursiveCoefficients signatures)
      rw [level_recursive_signature_residual_return_flag listing colors signatures allocation,
        level_recursive_signature_free_count listing colors signatures allocation]

end ReducibleFlow.Formal

