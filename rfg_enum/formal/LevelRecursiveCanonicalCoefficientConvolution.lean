module
public import LevelRecursiveNumericCoefficientProducts

@[expose] public section

/-! The ORIGINAL convolution uses canonical numeric recursive coefficient
inputs. Actual-root own/assembly weights still need their numeric DP bridges. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
open Classical

noncomputable def levelRecursiveCanonicalCoefficientConvolutionWeight (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      let partition := (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      ((levelPartialRecursiveAssemblyListing listing partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun assembly =>
        ((levelSlotRecursiveKeyWordListing signatures).elements.map (fun word =>
          let actual := (levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).backward word
          levelSlotNumericCoefficientProduct signatures word *
          levelRecursiveFiniteOwnWeight (levelPartialRootListing listing partition)
            (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
              assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
            (fun root => (levelPartialFiberListing listing partition root).elements.length - 1)
            (fun root => selectionSize (levelPartialFiberListing listing partition root).elements
              (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)) actual target
            (selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
              levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
                assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0)))).sum)).sum

theorem level_recursive_numeric_key_canonical_coefficient_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveNumericKeyConvolutionWeight listing colors signatures target =
      levelRecursiveCanonicalCoefficientConvolutionWeight listing colors signatures target := by
  unfold levelRecursiveNumericKeyConvolutionWeight levelRecursiveCanonicalCoefficientConvolutionWeight
  cases choices : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil => rfl
  | cons allocation rest =>
      apply congrArg List.sum
      apply List.map_congr_left
      intro assembly _
      apply congrArg List.sum
      apply List.map_congr_left
      intro word _
      exact congrArg (fun coefficient => coefficient *
        levelRecursiveFiniteOwnWeight (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
          (levelAssemblyPlainKey (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
            (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
            assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret))
          (fun root => decide (children root.val))
          (fun root => (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition root).elements.length - 1)
          (fun root => selectionSize
            (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition root).elements
            (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root))
          ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).backward word) target
          (selectionSize (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements
            (fun free => levelNonReturnDegree
              (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
              (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
              assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret) free ≠ 0)))
        (level_recursive_signature_backward_coefficient_product listing colors signatures allocation word)

theorem level_recursive_signature_canonical_coefficient_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveSignatureArithmeticWeight listing colors signatures
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
      levelRecursiveCanonicalCoefficientConvolutionWeight listing colors signatures target :=
  (level_recursive_signature_numeric_key_convolution listing colors signatures target).trans
    (level_recursive_numeric_key_canonical_coefficient_convolution listing colors signatures target)

end ReducibleFlow.Formal

