module
public import LevelRecursiveSignatureCoefficientModel

@[expose] public section

/-! The entire ORIGINAL product of recursive graph-fiber counts is the
product of canonical numeric coefficients on the genuine numeric key word. -/
namespace ReducibleFlow.Formal

noncomputable def levelSlotNumericCoefficientProduct {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (word : ∀ i, LevelSlotRecursiveKey (signatures i)) : Nat :=
  ((finListing c).elements.map (fun i => levelNumericMarkedCoefficient ((signatures i).size - 1)
    (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed
    (levelFiniteRefinedEntry (word i)) (levelFiniteRefinedHistogram (word i)) (levelFiniteRefinedReturn (word i)))).prod

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

theorem level_recursive_signature_forward_coefficient_product
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children) :
    ((levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements.map (fun root =>
      finiteCardinality ⟨levelMarkedFiniteKeyFiberListing
        (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition root)
        (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root)
        (fun vertex => (marks vertex.val ∨ children vertex.val) ∧ vertex ≠
          levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root)
        (fun vertex => children vertex.val ∧ vertex ≠
          levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root)
        (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret root) (word root)⟩)).prod =
      levelSlotNumericCoefficientProduct signatures ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word) := by
  apply Eq.symm
  unfold levelSlotNumericCoefficientProduct
  apply weighted_product_relabel (finListing c)
    (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val)
  intro i
  exact (level_recursive_signature_coefficient_count listing colors signatures allocation i
    (word (levelRecursiveAllocationRoot colors allocation.val i))).symm

theorem level_recursive_signature_backward_coefficient_product (word : ∀ i, LevelSlotRecursiveKey (signatures i)) :
    ((levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements.map (fun root =>
      finiteCardinality ⟨levelMarkedFiniteKeyFiberListing
        (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition root)
        (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root)
        (fun vertex => (marks vertex.val ∨ children vertex.val) ∧ vertex ≠
          levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root)
        (fun vertex => children vertex.val ∧ vertex ≠
          levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root)
        (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret root)
        ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).backward word root)⟩)).prod =
      levelSlotNumericCoefficientProduct signatures word := by
  let labels := levelRecursiveSignatureKeyWordLabels listing colors signatures allocation
  have counted := level_recursive_signature_forward_coefficient_product listing colors signatures allocation (labels.backward word)
  exact counted.trans (congrArg (levelSlotNumericCoefficientProduct signatures) (labels.right_inverse word))

end ReducibleFlow.Formal

