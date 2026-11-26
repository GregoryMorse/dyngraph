module
public import LevelRecursiveSignatureReturnBudget

@[expose] public section

/-! Genuine numeric convolution loops with supplied recursive coefficients.
Canonical graph-count coefficients instantiate this interface only in proofs. -/
namespace ReducibleFlow.Formal

variable {c : Nat}

def levelSlotRecursiveCoefficientProduct (signatures : Fin c → LevelSlotSignature)
    (coefficients : ∀ i, LevelSlotRecursiveKey (signatures i) → Nat)
    (word : ∀ i, LevelSlotRecursiveKey (signatures i)) : Nat :=
  ((finListing c).elements.map (fun i => coefficients i (word i))).prod

def levelSlotRecursiveCoefficientConvolution (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returnPresent : Bool) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget)
    (coefficients : ∀ i, LevelSlotRecursiveKey (signatures i) → Nat) : Nat :=
  ((levelAssemblyFinitePlainKeyListing c freeCount).elements.map (fun key =>
    levelSlotRecursiveAssemblyCoefficient signatures freeCount returnPresent (levelAssemblyFinitePlainKeyValue key) *
    ((levelSlotRecursiveKeyWordListing signatures).elements.map (fun word =>
      levelSlotRecursiveCoefficientProduct signatures coefficients word *
        levelSlotRecursiveOwnCount signatures (levelAssemblyFinitePlainKeyValue key) word target)).sum)).sum

noncomputable def levelSlotCanonicalRecursiveCoefficients (signatures : Fin c → LevelSlotSignature) :
    ∀ i, LevelSlotRecursiveKey (signatures i) → Nat :=
  fun i key => levelNumericMarkedCoefficient ((signatures i).size - 1)
    (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed
    (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key)

theorem level_slot_recursive_canonical_coefficient_product (signatures : Fin c → LevelSlotSignature)
    (word : ∀ i, LevelSlotRecursiveKey (signatures i)) :
    levelSlotRecursiveCoefficientProduct signatures (levelSlotCanonicalRecursiveCoefficients signatures) word =
      levelSlotNumericCoefficientProduct signatures word := rfl

noncomputable def levelSlotCanonicalRecursiveConvolution (parentSize : Nat) (parentReturn : Bool)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey parentSize childBudget) : Nat :=
  levelSlotRecursiveCoefficientConvolution signatures (levelSlotRecursiveFreeCount parentSize signatures)
    (levelSlotRecursiveResidualReturn parentReturn signatures) target (levelSlotCanonicalRecursiveCoefficients signatures)

end ReducibleFlow.Formal

