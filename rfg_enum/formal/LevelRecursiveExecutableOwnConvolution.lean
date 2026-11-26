module
public import LevelRecursiveExecutableKeyWeights

@[expose] public section

/-! The entire ORIGINAL signature convolution uses the proved executable
own-bit coefficients. Assembly/fiber sums are still mathematical counts. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
open Classical

noncomputable def levelRecursiveExecutableOwnConvolutionWeight (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      let partition := ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition
      ((levelPartialRecursiveAssemblyListing listing partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun assembly =>
        ((levelPartialRecursiveKeyWordListing listing partition children).elements.map (fun word =>
          ((levelPartialRootListing listing partition).elements.map (fun root =>
            finiteCardinality ⟨levelMarkedFiniteKeyFiberListing (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
              (fun vertex => (marks vertex.val ∨ children vertex.val) ∧ vertex ≠ levelPartialFiberRoot partition root)
              (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
              (levelPartialContentReturn partition ret root) (word root)⟩)).prod *
          levelRecursiveFiniteOwnWeight (levelPartialRootListing listing partition)
            (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
              assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
            (fun root => (levelPartialFiberListing listing partition root).elements.length - 1)
            (fun root => selectionSize (levelPartialFiberListing listing partition root).elements
              (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)) word target
            (selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
              levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
                assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0)))).sum)).sum

theorem level_recursive_finite_key_executable_own_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveFiniteKeyConvolutionWeight listing colors signatures
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
      levelRecursiveExecutableOwnConvolutionWeight listing colors signatures target := by
  unfold levelRecursiveFiniteKeyConvolutionWeight levelRecursiveExecutableOwnConvolutionWeight
  cases choices : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil => rfl
  | cons allocation rest =>
      apply congrArg List.sum
      apply List.map_congr_left
      intro assembly _
      apply congrArg List.sum
      apply List.map_congr_left
      intro word _
      exact congrArg (fun weight =>
        ((levelPartialRootListing listing ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition).elements.map (fun root =>
          finiteCardinality ⟨levelMarkedFiniteKeyFiberListing
            (levelPartialFiberListing listing ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition root)
            (levelPartialFiberRoot ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition root)
            (fun vertex => (marks vertex.val ∨ children vertex.val) ∧
              vertex ≠ levelPartialFiberRoot ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition root)
            (fun vertex => children vertex.val ∧
              vertex ≠ levelPartialFiberRoot ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition root)
            (levelPartialContentReturn ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition ret root) (word root)⟩)).prod * weight)
        (level_recursive_actual_finite_own_weight listing ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition
          (fun vertex => marks vertex ∨ children vertex) children ret assembly word target)

theorem level_recursive_signature_executable_own_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveSignatureArithmeticWeight listing colors signatures
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
      levelRecursiveExecutableOwnConvolutionWeight listing colors signatures target :=
  (level_recursive_signature_finite_key_convolution listing colors signatures
    (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)).trans
      (level_recursive_finite_key_executable_own_convolution listing colors signatures target)

end ReducibleFlow.Formal

