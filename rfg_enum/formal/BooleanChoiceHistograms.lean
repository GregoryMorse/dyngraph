module
public import LayerAssemblyEscapeWeights
public import FiberSelectionVectorTotals

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {V : Type u} {I : Type w} {O : Type q}

open Classical

theorem selection_size_boolean_choice (vertices : FiniteListing V) (chosen : V → Prop)
    (before after : Prop) :
    selectionSize vertices.elements (fun v => if chosen v then after else before) =
      (if before then vertices.elements.length - selectionSize vertices.elements chosen else 0) +
      (if after then selectionSize vertices.elements chosen else 0) := by
  by_cases old : before
  · by_cases fresh : after
    · have tests : (fun v => if chosen v then after else before) = (fun _ => True) := by
        funext v
        apply propext
        by_cases picked : chosen v <;> simp [picked, old, fresh]
      rw [tests, if_pos old, if_pos fresh]
      have full : selectionSize vertices.elements (fun _ => True) = vertices.elements.length := by
        simp [selectionSize]
      rw [full]
      have bound := selection_size_bound vertices.elements chosen
      omega
    · have tests : (fun v => if chosen v then after else before) = (fun v => ¬ chosen v) := by
        funext v
        apply propext
        by_cases picked : chosen v <;> simp [picked, old, fresh]
      rw [tests, if_pos old, if_neg fresh, Nat.add_zero]
      have complement := selection_size_complement vertices.elements chosen
      omega
  · by_cases fresh : after
    · have tests : (fun v => if chosen v then after else before) = chosen := by
        funext v
        apply propext
        by_cases picked : chosen v <;> simp [picked, old, fresh]
      rw [tests, if_neg old, if_pos fresh, Nat.zero_add]
    · have tests : (fun v => if chosen v then after else before) = (fun _ => False) := by
        funext v
        apply propext
        by_cases picked : chosen v <;> simp [picked, old, fresh]
      rw [tests, if_neg old, if_neg fresh]
      simp [selectionSize]

/-- A binary choice moves each label between two output tags. Its
histogram is determined by the number selected from each input fiber. -/
theorem tagged_boolean_choice_histogram (vertices : FiniteListing V) (classes : FiniteListing I)
    (tag : V → I) (chosen : V → Prop) (before after : I → O) (output : O) :
    selectionSize vertices.elements
      (fun v => (if chosen v then after (tag v) else before (tag v)) = output) =
      (classes.elements.map (fun i =>
        (if before i = output then (tagFiberListing vertices tag i).elements.length -
          (fiberSelectionVector vertices tag chosen i).val else 0) +
        (if after i = output then (fiberSelectionVector vertices tag chosen i).val else 0))).sum := by
  let test := fun v => (if chosen v then after (tag v) else before (tag v)) = output
  have totals := fiber_selection_vector_total vertices classes tag test
  refine totals.symm.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have tests : splitFiberPredicate tag test i =
      (fun v : TagFiber tag i => if chosen v.val then after i = output else before i = output) := by
    funext v
    apply propext
    change ((if chosen v.val then after (tag v.val) else before (tag v.val)) = output) ↔ _
    rw [v.property]
    by_cases picked : chosen v.val <;> simp [picked]
  change selectionSize (tagFiberListing vertices tag i).elements (splitFiberPredicate tag test i) = _
  rw [tests]
  exact selection_size_boolean_choice (tagFiberListing vertices tag i) (splitFiberPredicate tag chosen i)
    (before i = output) (after i = output)

end ReducibleFlow.Formal

