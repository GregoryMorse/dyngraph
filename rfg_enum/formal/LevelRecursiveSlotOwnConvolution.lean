module
public import LevelRecursiveSignatureOwnLabels

@[expose] public section

/-! The full convolution now executes its own-bit coefficient on numeric
slots. Assembly weights and recursive graph coefficients still require DP. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
open Classical

noncomputable def levelRecursiveSlotOwnCoefficientConvolutionWeight (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      let partition := (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      ((levelPartialRecursiveAssemblyListing listing partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun assembly =>
        ((levelSlotRecursiveKeyWordListing signatures).elements.map (fun word =>
          levelSlotNumericCoefficientProduct signatures word *
          (levelSlotRecursiveOwnCount signatures
            (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
              assembly.val (levelPartialAssemblyReturn partition ret)) word target *
            2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
              levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
                assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0)))).sum)).sum

theorem level_recursive_canonical_slot_own_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveCanonicalCoefficientConvolutionWeight listing colors signatures target =
      levelRecursiveSlotOwnCoefficientConvolutionWeight listing colors signatures target := by
  unfold levelRecursiveCanonicalCoefficientConvolutionWeight levelRecursiveSlotOwnCoefficientConvolutionWeight
  cases choices : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil => rfl
  | cons allocation rest =>
      apply congrArg List.sum
      apply List.map_congr_left
      intro assembly _
      apply congrArg List.sum
      apply List.map_congr_left
      intro word _
      apply congrArg (fun count => levelSlotNumericCoefficientProduct signatures word * (count *
        2 ^ selectionSize (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements
          (fun free => levelNonReturnDegree
            (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
            (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
            assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret) free ≠ 0)))
      exact level_recursive_signature_backward_own_count listing colors signatures allocation
        (levelAssemblyPlainKey (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
          (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
          assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret)) word target

theorem level_recursive_signature_slot_own_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveSignatureArithmeticWeight listing colors signatures
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
      levelRecursiveSlotOwnCoefficientConvolutionWeight listing colors signatures target :=
  (level_recursive_signature_canonical_coefficient_convolution listing colors signatures target).trans
    (level_recursive_canonical_slot_own_convolution listing colors signatures target)

end ReducibleFlow.Formal

