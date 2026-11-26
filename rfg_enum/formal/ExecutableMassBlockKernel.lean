module
public import MassCounterBridge

@[expose] public section

namespace ReducibleFlow.Formal

def compactMassBlockFactor (inputSize : Nat) (retained : List Nat) : Int :=
  AlternatingSign (inputSize - retained.length) *
    ((if inputSize = 1 then retained.length else
      (retained.map (fun w => 2 ^ w - 1)).sum ^ (inputSize - 2) *
        (retained.map (fun w => (2 ^ w - 1) * 2 ^ (retained.sum - w))).sum : Nat) : Int)

def compactMassBlockKernel (weights : List Nat) (t : Nat) : Int :=
  ((compactMassSubsetChoices weights).map (fun choice =>
    (choice.snd : Int) *
      (if (sortedMassList choice.fst).sum = t then
        compactMassBlockFactor weights.length (sortedMassList choice.fst) else 0))).sum

theorem compact_mass_block_factor_permutation (inputSize : Nat) {first second : List Nat}
    (perm : first.Perm second) : compactMassBlockFactor inputSize first = compactMassBlockFactor inputSize second := by
  have total := permutation_sum_nat perm
  have capacities := permutation_sum_nat (perm.map (fun w => 2 ^ w - 1))
  have roots := permutation_sum_nat (perm.map (fun w => (2 ^ w - 1) * 2 ^ (second.sum - w)))
  unfold compactMassBlockFactor
  rw [perm.length_eq, total, capacities, roots]

theorem compact_mass_block_factor_sorted (inputSize : Nat) (retained : List Nat) :
    compactMassBlockFactor inputSize (sortedMassList retained) = compactMassBlockFactor inputSize retained :=
  compact_mass_block_factor_permutation inputSize (sorted_mass_list_permutation retained)

theorem signed_block_factor_retained_mass_list {V : Type} (vertices : FiniteListing V)
    (mass : V → Nat) (allowed : V → Prop) :
    blockSignedMassFactor vertices mass allowed =
      compactMassBlockFactor vertices.elements.length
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
  have roots :
      (((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).map
        (fun w => (2 ^ w - 1) *
          2 ^ (((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum - w))).sum =
      ((subtypeListing vertices allowed).elements.map (fun v =>
        (2 ^ mass v.val - 1) * 2 ^ (retainedBlockTotalMass vertices mass allowed - mass v.val))).sum := by
    rw [List.map_map]
    rfl
  unfold blockSignedMassFactor compactMassBlockFactor blockUnsignedMassFactor
  rw [selected, capacities, roots]

/-- The executable Counter/Cartesian-product kernel evaluator is equal
to the block kernel derived from actual inverse-contraction families. -/
theorem executable_mass_block_kernel_exact (weights : List Nat) (t : Nat) :
    listBlockMassKernel weights t = compactMassBlockKernel weights t := by
  classical
  let vertices := finListing weights.length
  let mass : Fin weights.length → Nat := fun i => weights[i.val]'i.isLt
  let value : List Nat → Int := fun retained =>
    if retained.sum = t then compactMassBlockFactor weights.length retained else 0
  have enumerated := compact_mass_subset_choices_sum weights value
  refine Eq.trans ?_ enumerated
  unfold listBlockMassKernel blockMassKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  change (if retainedBlockTotalMass vertices mass allowed = t then
    blockSignedMassFactor vertices mass allowed else 0) =
      value (sortedMassList ((subtypeListing vertices allowed).elements.map (fun i => mass i.val)))
  unfold value
  rw [sorted_mass_list_total, compact_mass_block_factor_sorted,
    signed_block_factor_retained_mass_list vertices mass allowed]
  have size : vertices.elements.length = weights.length := by simp only [vertices, finListing, List.length_finRange]
  rw [size]
  rfl

theorem compact_mass_block_factor_empty (inputSize : Nat) : compactMassBlockFactor inputSize [] = 0 := by
  unfold compactMassBlockFactor
  simp only [List.length_nil, List.map_nil, List.sum_nil]
  split <;> simp only [Nat.mul_zero, Int.natCast_zero, Int.mul_zero]

theorem compact_mass_block_kernel_above_total (weights : List Nat) (t : Nat) (above : weights.sum < t) :
    compactMassBlockKernel weights t = 0 := by
  rw [← executable_mass_block_kernel_exact]
  apply block_mass_kernel_above_total
  rw [indexed_mass_values]
  exact above

end ReducibleFlow.Formal

