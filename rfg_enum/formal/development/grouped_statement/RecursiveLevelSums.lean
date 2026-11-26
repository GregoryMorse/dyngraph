module
public import RecursiveLevelAssembly
public import RecursiveLevelLabels
public import LevelRefinedNativeCorrectness

/-! Numerical cone-signature convolution. Every finite key and own-escape
word is included. The only coefficient parameter is the explicit smaller-
size continuation; RecursiveLevelModels closes it by finite iteration. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

/-- Literal bounded numeric own-word conditions. Every forced own escape,
entry key, bounded histogram tag and full return count is retained. -/
def RecursiveOwnSelection {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (assemblyKey : Nat×Nat×Bool) (word : ∀ i, LevelSlotRecursiveKey (signatures i))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) (own : Fin c → Bool) : Prop :=
  (∀ i, (levelFiniteRefinedEntry (word i)).1-bitValue (levelFiniteRefinedEntry (word i)).2=0 → own i=true) ∧
  ((levelRecursiveArithmeticEntry assemblyKey=levelFiniteRefinedEntry target ∧
    ∀ tag : LevelBoundedDegreeShot bound,
      levelRecursiveArithmeticChildren (finListing c).elements (fun i => levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => levelFiniteRefinedEntry (word i)) (fun i => levelFiniteRefinedHistogram (word i)) own
        (tag.1.val,tag.2)=levelFiniteRefinedHistogram target (tag.1.val,tag.2)) ∧
    levelRecursiveArithmeticReturn (finListing c).elements assemblyKey
      (fun i => levelFiniteRefinedReturn (word i))=levelFiniteRefinedReturn target)

/-- Cardinality of compatible Boolean own-escape words; this is not a
physical graph population and does not consume a graph-count parameter. -/
def recursiveOwnMass {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (assemblyKey : Nat×Nat×Bool) (word : ∀ i, LevelSlotRecursiveKey (signatures i))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Nat :=
  Nat.card {own : Fin c → Bool // RecursiveOwnSelection signatures assemblyKey word target own}

theorem recursive_own_mass_native {c : Nat} (signatures : Fin c → LevelSlotSignature)
    assemblyKey (word : ∀ i, LevelSlotRecursiveKey (signatures i))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) :
    recursiveOwnMass signatures assemblyKey word target=
      levelSlotRecursiveOwnCount signatures assemblyKey word target := by
  have predicates : RecursiveOwnSelection signatures assemblyKey word target=
      (fun own => levelRecursiveFiniteOwnCheck (finListing c).elements assemblyKey
        (fun i => levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => (signatures i).size-1) (fun i => levelSlotRecursiveChildBudget (signatures i)) word own target=true) := by
    funext own
    apply propext
    simp only [RecursiveOwnSelection,levelRecursiveFiniteOwnCheck,Bool.and_eq_true,
      levelRecursiveFiniteOwnRuleCheck,levelRecursiveFiniteSelectionCheck,
      level_finite_listing_boolean_all,decide_eq_true_eq]
  rw [recursiveOwnMass,predicates]
  exact (listing_nat_card (levelRecursiveFiniteOwnListing (finListing c) assemblyKey
    (fun i => levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).size-1) (fun i => levelSlotRecursiveChildBudget (signatures i)) word target)).trans
      (level_recursive_finite_own_listing_length _ _ _ _ _ _ _)

/-- Complete key convolution: assembly coefficient, product of all recursive
child coefficients, and the exact compatible own-escape-word multiplicity. -/
def recursiveConvolution {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget)
    (coefficients : ∀ i, LevelSlotRecursiveKey (signatures i) → Nat) : Nat :=
  populationSum (fun key : LevelAssemblyFinitePlainKey c freeCount =>
    recursiveSlotAssembly signatures freeCount returned (levelAssemblyFinitePlainKeyValue key) *
      populationSum (fun word : ∀ i, LevelSlotRecursiveKey (signatures i) =>
        populationProduct (fun i : Fin c => coefficients i (word i)) *
          recursiveOwnMass signatures (levelAssemblyFinitePlainKeyValue key) word target))

theorem recursive_convolution_native {c : Nat} (signatures : Fin c → LevelSlotSignature)
    freeCount returned {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget)
    (coefficients : ∀ i, LevelSlotRecursiveKey (signatures i) → Nat) :
    recursiveConvolution signatures freeCount returned target coefficients=
      levelSlotRecursiveCoefficientConvolution signatures freeCount returned target coefficients := by
  unfold recursiveConvolution levelSlotRecursiveCoefficientConvolution
  rw [listing_sum (levelAssemblyFinitePlainKeyListing c freeCount)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [recursive_slot_assembly_native,listing_sum (levelSlotRecursiveKeyWordListing signatures)]
  apply congrArg (fun mass => levelSlotRecursiveAssemblyCoefficient signatures freeCount returned
    (levelAssemblyFinitePlainKeyValue key)*mass)
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  rw [listing_product (finListing c),recursive_own_mass_native]
  rfl

theorem recursive_signatures_finite (bound cones : Nat) : Finite (LevelSlotSignatureWord bound cones) := by
  let listing := levelSlotSignatureWordExecutableListing bound cones
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- The full ordered-signature stratum is divided by cones!, only after
summing all label factors and all compatible numeric key convolutions. -/
def recursiveStratum (parentSize marks children : Nat) (returned : Bool) (cones : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize cones,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  letI := recursive_signatures_finite parentSize cones
  populationSum (fun word : LevelSlotSignatureWord parentSize cones =>
    recursiveCompleteLabels marks children (parentSize-marks-children-bitValue returned)
      returned (levelSlotSignatureWordList word) *
    recursiveConvolution (fun i => (word.val i).val)
      (levelSlotRecursiveFreeCount parentSize (fun i => (word.val i).val))
      (levelSlotRecursiveResidualReturn returned (fun i => (word.val i).val)) target (coefficients word)) / cones.factorial

theorem recursive_stratum_native parentSize marks children returned cones
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize cones,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) :
    recursiveStratum parentSize marks children returned cones target coefficients=
      levelSlotRecursiveConeStratumCoefficient parentSize marks children
        (parentSize-marks-children-bitValue returned) returned cones target coefficients := by
  letI := recursive_signatures_finite parentSize cones
  unfold recursiveStratum levelSlotRecursiveConeStratumCoefficient levelSlotRecursiveConeStratumSum
  rw [native_factorial_eq,listing_sum (levelSlotSignatureWordExecutableListing parentSize cones)]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  rw [recursive_complete_labels_native,recursive_convolution_native]

/-- All possible cone counts from zero through the parent dimension. -/
def recursiveOuter (parentSize marks children : Nat) (returned : Bool)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ cones : Fin (parentSize+1), ∀ word : LevelSlotSignatureWord parentSize cones.val,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  populationSum (fun cones : Fin (parentSize+1) =>
    recursiveStratum parentSize marks children returned cones.val target (coefficients cones))

theorem recursive_outer_native parentSize marks children returned
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ cones : Fin (parentSize+1), ∀ word : LevelSlotSignatureWord parentSize cones.val,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) :
    recursiveOuter parentSize marks children returned target coefficients=
      levelSlotRecursiveCompleteOuterCoefficient parentSize marks children returned target coefficients := by
  unfold recursiveOuter levelSlotRecursiveCompleteOuterCoefficient
  rw [listing_sum (finListing (parentSize+1))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cones _
  exact recursive_stratum_native parentSize marks children returned cones.val target (coefficients cones)

end ReducibleFlow.Statement
