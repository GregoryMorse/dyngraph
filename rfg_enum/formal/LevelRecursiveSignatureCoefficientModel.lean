module
public import LevelMarkedFiniteKeyCoefficientModel

@[expose] public section

/-! Every ORIGINAL recursive graph coefficient is the canonical numeric
coefficient at EXACT s-1, root-removed m/x and r inputs, with all full key getters. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

theorem level_recursive_signature_coefficient_count (i : Fin c)
    (key : LevelPartialRecursiveFiniteKey listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      children (levelRecursiveAllocationRoot colors allocation.val i)) :
    finiteCardinality ⟨levelMarkedFiniteKeyFiberListing
      (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
        (levelRecursiveAllocationRoot colors allocation.val i))
      (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))
      (fun vertex => (marks vertex.val ∨ children vertex.val) ∧ vertex ≠
        levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))
      (fun vertex => children vertex.val ∧ vertex ≠
        levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))
      (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret (levelRecursiveAllocationRoot colors allocation.val i)) key⟩ =
    levelNumericMarkedCoefficient ((signatures i).size - 1) (levelSlotRecursiveMarkBudget (signatures i))
      (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed
      (levelFiniteRefinedEntry ((levelRecursiveSignatureKeyLabels listing colors signatures allocation i).forward key))
      (levelFiniteRefinedHistogram ((levelRecursiveSignatureKeyLabels listing colors signatures allocation i).forward key))
      (levelFiniteRefinedReturn ((levelRecursiveSignatureKeyLabels listing colors signatures allocation i).forward key)) := by
  have core := level_marked_finite_key_coefficient_count
    (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))
    (level_recursive_allocation_input_colors colors allocation.val i) key
  have seeds :
      (fun vertex : LevelPartialFiber (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i) =>
        (marks vertex.val ∧ vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i)) ∨
        (children vertex.val ∧ vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i))) =
      (fun vertex => (marks vertex.val ∨ children vertex.val) ∧ vertex ≠
        levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)) := by
    funext vertex
    apply propext
    constructor
    · rintro (marked | child)
      · exact ⟨Or.inl marked.1, marked.2⟩
      · exact ⟨Or.inr child.1, child.2⟩
    · rintro ⟨marked | child, nonroot⟩
      · exact Or.inl ⟨marked, nonroot⟩
      · exact Or.inr ⟨child, nonroot⟩
  rw [seeds] at core
  apply core.trans
  have coordinates :
      ((levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i)).elements.length - 1,
        selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i)).elements (fun vertex => marks vertex.val ∧ vertex ≠
            levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)),
        selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i)).elements (fun vertex => children vertex.val ∧ vertex ≠
            levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)),
        (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret
          (levelRecursiveAllocationRoot colors allocation.val i)).isSome) =
      ((signatures i).size - 1, levelSlotRecursiveMarkBudget (signatures i), levelSlotRecursiveChildBudget (signatures i), (signatures i).absorbed) :=
    Prod.ext (congrArg (fun size => size - 1) (level_recursive_signature_fiber_size listing colors signatures allocation i))
      (Prod.ext (level_recursive_signature_actual_mark_budget listing colors signatures allocation i)
        (Prod.ext (level_recursive_signature_actual_child_budget listing colors signatures allocation i)
          (level_recursive_signature_return_flag listing colors signatures allocation i)))
  have histogram : levelFiniteRefinedHistogram ((levelRecursiveSignatureKeyLabels listing colors signatures allocation i).forward key) =
      levelFiniteRefinedHistogram key := funext (level_recursive_signature_key_histogram listing colors signatures allocation i key)
  rw [level_recursive_signature_key_entry listing colors signatures allocation i key, histogram,
    level_recursive_signature_key_return listing colors signatures allocation i key]
  exact congrArg (fun coordinates : Nat × Nat × Nat × Bool =>
    levelNumericMarkedCoefficient coordinates.1 coordinates.2.1 coordinates.2.2.1 coordinates.2.2.2
      (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key)) coordinates

end ReducibleFlow.Formal

