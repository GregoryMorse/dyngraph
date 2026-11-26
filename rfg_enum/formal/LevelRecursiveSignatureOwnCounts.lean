module
public import LevelRecursiveOwnReindexLabels

@[expose] public section

/-! Numeric Fin c inputs for the genuine executable own-bit loop.
Its complete source family is transported without a validity certificate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

def levelSlotRecursiveOwnCount (signatures : Fin c → LevelSlotSignature) (assemblyKey : Nat × Nat × Bool)
    (word : ∀ i, LevelSlotRecursiveKey (signatures i)) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget) : Nat :=
  levelRecursiveFiniteOwnCount (finListing c) assemblyKey (fun i => levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).size - 1) (fun i => levelSlotRecursiveChildBudget (signatures i)) word target

open Classical

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

theorem level_recursive_signature_numeric_own_count (assemblyKey : Nat × Nat × Bool)
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
      assemblyKey (fun root => decide (children root.val)) (fun root => levelFiniteRefinedEntry (word root))
      (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root))
      entryKey childHistogram returnIn⟩ =
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing (finListing c) assemblyKey
      (fun i => levelSlotRootChildFlag (signatures i).rootColor)
      (fun i => levelFiniteRefinedEntry ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
      (fun i => levelFiniteRefinedHistogram ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
      (fun i => levelFiniteRefinedReturn ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word i))
      entryKey childHistogram returnIn⟩ := by
  have reindexed := level_recursive_own_count_reindex (finListing c)
    (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val)
    assemblyKey (fun root => decide (children root.val)) (fun root => levelFiniteRefinedEntry (word root))
    (fun root => levelFiniteRefinedHistogram (word root)) (fun root => levelFiniteRefinedReturn (word root))
    entryKey childHistogram returnIn
  apply reindexed.trans
  apply level_recursive_own_count_inputs_congr
  · exact funext (level_recursive_signature_child_flag listing colors signatures allocation)
  · exact funext (fun i => (level_recursive_signature_word_entry listing colors signatures allocation word i).symm)
  · exact funext (fun i => funext (fun tag =>
      (level_recursive_signature_word_histogram listing colors signatures allocation word i tag).symm))
  · exact funext (fun i => (level_recursive_signature_word_return listing colors signatures allocation word i).symm)

include colors allocation in
theorem level_recursive_signature_own_degree_bound (i : Fin c) :
    (signatures i).size - 1 + 1 ≤ listing.elements.length - 1 := by
  have positive := level_recursive_signature_size_positive listing colors signatures allocation i
  have bound := level_recursive_signature_size_bound listing colors signatures allocation i
  omega

theorem level_recursive_signature_executable_own_count (assemblyKey : Nat × Nat × Bool)
    (word : LevelPartialRecursiveKeyWord listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition children)
    {childBudget : Nat} (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveFiniteOwnCount
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
      assemblyKey (fun root => decide (children root.val))
      (fun root => (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition root).elements.length - 1)
      (fun root => selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition root).elements
        (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root))
      word target =
    levelSlotRecursiveOwnCount signatures assemblyKey
      ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word) target := by
  have actual := level_recursive_finite_own_count
    (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
    assemblyKey (fun root => decide (children root.val)) _ _ word target
    (level_recursive_local_key_degree_bound listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
  have reindexed := level_recursive_signature_numeric_own_count listing colors signatures allocation assemblyKey word
    (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)
  have executable := level_recursive_finite_own_count (finListing c) assemblyKey
    (fun i => levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).size - 1) (fun i => levelSlotRecursiveChildBudget (signatures i))
    ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).forward word) target
    (level_recursive_signature_own_degree_bound listing colors signatures allocation)
  exact actual.trans (reindexed.trans executable.symm)

theorem level_recursive_signature_backward_own_count (assemblyKey : Nat × Nat × Bool)
    (word : ∀ i, LevelSlotRecursiveKey (signatures i))
    {childBudget : Nat} (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveFiniteOwnCount
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
      assemblyKey (fun root => decide (children root.val))
      (fun root => (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition root).elements.length - 1)
      (fun root => selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition root).elements
        (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition root))
      ((levelRecursiveSignatureKeyWordLabels listing colors signatures allocation).backward word) target =
    levelSlotRecursiveOwnCount signatures assemblyKey word target := by
  let labels := levelRecursiveSignatureKeyWordLabels listing colors signatures allocation
  exact (level_recursive_signature_executable_own_count listing colors signatures allocation assemblyKey (labels.backward word) target).trans
    (congrArg (fun selected => levelSlotRecursiveOwnCount signatures assemblyKey selected target) (labels.right_inverse word))

end ReducibleFlow.Formal

