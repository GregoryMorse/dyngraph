module
public import ExecutableBlockSupport
public import ProtectedKernelRelabeling
public import AllUnitBlockKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def compactProtectedMassBlockFactor (h inputSize : Nat) (retained : List Nat) : Int :=
  AlternatingSign (inputSize - retained.length) *
    ((if inputSize = 0 then 1 else
      (2 ^ h - 1) * ((2 ^ h - 1) + (retained.map (fun w => 2 ^ w - 1)).sum) ^
        (inputSize - 1) * 2 ^ retained.sum : Nat) : Int)

def compactProtectedMassBlockKernel (h : Nat) (weights : List Nat) (t : Nat) : Int :=
  ((compactMassSubsetChoices weights).map (fun choice =>
    (choice.snd : Int) *
      (if h + (sortedMassList choice.fst).sum = t then
        compactProtectedMassBlockFactor h weights.length (sortedMassList choice.fst) else 0))).sum

theorem compact_protected_mass_block_factor_permutation (h inputSize : Nat)
    {first second : List Nat} (perm : first.Perm second) :
    compactProtectedMassBlockFactor h inputSize first = compactProtectedMassBlockFactor h inputSize second := by
  have total := permutation_sum_nat perm
  have capacities := permutation_sum_nat (perm.map (fun w => 2 ^ w - 1))
  unfold compactProtectedMassBlockFactor
  rw [perm.length_eq, total, capacities]

theorem compact_protected_mass_block_factor_sorted (h inputSize : Nat) (retained : List Nat) :
    compactProtectedMassBlockFactor h inputSize (sortedMassList retained) =
      compactProtectedMassBlockFactor h inputSize retained :=
  compact_protected_mass_block_factor_permutation h inputSize (sorted_mass_list_permutation retained)

theorem protected_signed_factor_retained_mass_list {V : Type} (vertices : FiniteListing V)
    (mass : V → Nat) (h : Nat) (allowed : V → Prop) :
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (protectedBlockTreeFactor vertices mass h allowed : Int) =
      compactProtectedMassBlockFactor h vertices.elements.length
        ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)) := by
  classical
  have selected : ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).length =
      selectionSize vertices.elements allowed := by
    rw [List.length_map, selection_size_listing]
  have capacities :
      (((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).map
        (fun w => 2 ^ w - 1)).sum =
      ((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum := by
    rw [List.map_map]
    rfl
  unfold compactProtectedMassBlockFactor
  rw [selected, capacities]
  by_cases empty : vertices.elements.length = 0
  · rw [if_pos empty, protected_block_tree_factor_empty vertices mass h allowed empty]
  · rw [if_neg empty, protected_block_tree_factor_nonempty vertices mass h allowed (by omega)]

/-- The executable protected-root Counter kernel evaluates the actual weighted-tree kernel. -/
theorem executable_protected_mass_block_kernel_exact (h : Nat) (weights : List Nat) (t : Nat) :
    listProtectedBlockMassKernel h weights t = compactProtectedMassBlockKernel h weights t := by
  classical
  let vertices := finListing weights.length
  let mass : Fin weights.length → Nat := fun i => weights[i.val]'i.isLt
  let value : List Nat → Int := fun retained =>
    if h + retained.sum = t then compactProtectedMassBlockFactor h weights.length retained else 0
  have enumerated := compact_mass_subset_choices_sum weights value
  refine Eq.trans ?_ enumerated
  unfold listProtectedBlockMassKernel protectedBlockMassKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  change (if h + ((subtypeListing vertices allowed).elements.map (fun i => mass i.val)).sum = t then
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (protectedBlockTreeFactor vertices mass h allowed : Int) else 0) =
      value (sortedMassList ((subtypeListing vertices allowed).elements.map (fun i => mass i.val)))
  unfold value
  rw [sorted_mass_list_total, compact_protected_mass_block_factor_sorted,
    protected_signed_factor_retained_mass_list vertices mass h allowed]
  have size : vertices.elements.length = weights.length := fin_listing_length _
  rw [size]

theorem compact_protected_mass_block_factor_no_ordinary (h : Nat) :
    compactProtectedMassBlockFactor h 0 [] = 1 := by
  simp [compactProtectedMassBlockFactor, AlternatingSign]

theorem compact_protected_mass_block_kernel_empty (h t : Nat) :
    compactProtectedMassBlockKernel h [] t = if t = h then 1 else 0 := by
  rw [← executable_protected_mass_block_kernel_exact]
  exact protected_block_mass_kernel_empty _ _ h t (fin_listing_length 0)

theorem compact_unit_protected_block_factor (h n t : Nat) (nonempty : 0 < n) :
    compactProtectedMassBlockFactor h n (List.replicate t 1) =
      AlternatingSign (n - t) *
        (((2 ^ h - 1) * ((2 ^ h - 1) + t) ^ (n - 1) * 2 ^ t : Nat) : Int) := by
  have different : n ≠ 0 := by omega
  simp only [compactProtectedMassBlockFactor, List.length_replicate, if_neg different,
    List.map_replicate, List.sum_replicate_nat, Nat.mul_one, Nat.pow_one,
    show (2 : Nat) - 1 = 1 from rfl]

theorem all_unit_protected_block_kernel {V : Type} (vertices : FiniteListing V)
    (nonempty : 0 < vertices.elements.length) (h t : Nat) :
    protectedBlockMassKernel vertices (fun _ => 1) h (h + t) =
      (Binomial vertices.elements.length t : Int) * AlternatingSign (vertices.elements.length - t) *
        (((2 ^ h - 1) * ((2 ^ h - 1) + t) ^ (vertices.elements.length - 1) * 2 ^ t : Nat) : Int) := by
  classical
  let factor := compactProtectedMassBlockFactor h vertices.elements.length (List.replicate t 1)
  have counts := finite_subset_size_count vertices t
  rw [cardinality_from_listing _ (subsetSizeListing vertices t)] at counts
  change (subtypeListing (predicateListing vertices.elements vertices.complete)
    (fun selected => selectionSize vertices.elements selected = t)).elements.length = _ at counts
  rw [subtypeListing_length] at counts
  have term : ∀ selected : V → Prop,
      (if h + ((subtypeListing vertices selected).elements.map (fun _ => (1 : Nat))).sum = h + t then
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements selected) *
          (protectedBlockTreeFactor vertices (fun _ => 1) h selected : Int) else 0) =
      if selectionSize vertices.elements selected = t then factor else 0 := by
    intro selected
    have total : ((subtypeListing vertices selected).elements.map (fun _ => (1 : Nat))).sum =
        selectionSize vertices.elements selected := unit_retained_mass vertices selected
    rw [total]
    simp only [Nat.add_left_cancel_iff]
    by_cases same : selectionSize vertices.elements selected = t
    · rw [if_pos same, if_pos same, protected_signed_factor_retained_mass_list vertices (fun _ => 1) h selected]
      change compactProtectedMassBlockFactor h vertices.elements.length
        ((subtypeListing vertices selected).elements.map (fun _ => 1)) = factor
      rw [constant_list_map_nat, selection_size_listing, same]
    · rw [if_neg same, if_neg same]
  unfold protectedBlockMassKernel
  have terms := congrArg List.sum (List.map_congr_left
    (l := (predicateListing vertices.elements vertices.complete).elements) (fun selected _ => term selected))
  refine terms.trans ?_
  rw [sum_map_indicator_filter_integer, counts]
  unfold factor
  rw [compact_unit_protected_block_factor _ _ _ nonempty, ← Int.mul_assoc]

end ReducibleFlow.Formal

