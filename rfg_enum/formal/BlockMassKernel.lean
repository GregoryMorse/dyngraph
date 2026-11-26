module
public import PartitionRetainedSystems

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def blockUnsignedMassFactor (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) : Nat :=
  if vertices.elements.length = 1 then selectionSize vertices.elements allowed else
    (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
      (vertices.elements.length - 2)) *
    (((subtypeListing vertices allowed).elements.map (fun r =>
      (2 ^ mass r.val - 1) * 2 ^ (retainedBlockTotalMass vertices mass allowed - mass r.val))).sum)

theorem partition_local_retained_mass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition) :
    retainedBlockTotalMass (partitionBlockListing vertices partition block) (fun v => mass v.val)
      (globalRetainedToBlocks partition allowed block) =
      partitionRetainedMass vertices partition mass allowed block :=
  weighted_sum_relabel
    (subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val))
    (subtypeListing vertices (fun v => allowed v ∧ Quotient.mk partition v = block))
    (nestedSubtypeLabels (fun v => Quotient.mk partition v = block) allowed)
    (fun v => mass v.val.val) (fun v => mass v.val) (fun _ => rfl)

theorem partition_local_retained_capacity (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition) :
    ((subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements.map
      (fun v => 2 ^ mass v.val.val - 1)).sum =
      partitionRetainedCapacity vertices partition mass allowed block :=
  weighted_sum_relabel
    (subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val))
    (subtypeListing vertices (fun v => allowed v ∧ Quotient.mk partition v = block))
    (nestedSubtypeLabels (fun v => Quotient.mk partition v = block) allowed)
    (fun v => 2 ^ mass v.val.val - 1) (fun v => 2 ^ mass v.val - 1) (fun _ => rfl)

theorem partition_unsigned_factor_local (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition) :
    partitionUnsignedBlockFactor vertices partition mass allowed block =
      blockUnsignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val)
        (globalRetainedToBlocks partition allowed block) := by
  change partitionUnsignedBlockFactor vertices partition mass allowed block =
    blockUnsignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val)
      (fun v => allowed v.val)
  unfold partitionUnsignedBlockFactor blockUnsignedMassFactor
  have capacity := partition_local_retained_capacity vertices partition mass allowed block
  have retained : retainedBlockTotalMass (partitionBlockListing vertices partition block)
      (fun v => mass v.val) (fun v => allowed v.val) =
      partitionRetainedMass vertices partition mass allowed block :=
    partition_local_retained_mass vertices partition mass allowed block
  rw [selection_size_listing, capacity, retained]

theorem block_unsigned_factor_large (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) (size : 2 ≤ vertices.elements.length) :
    blockUnsignedMassFactor vertices mass allowed =
      ((retainedRootTreeListing vertices allowed).elements.map
        (retainedRootTreeWeight vertices (fun v => 2 ^ mass v - 1)
          (fun root => 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root)))).sum := by
  unfold blockUnsignedMassFactor
  rw [if_neg (show vertices.elements.length ≠ 1 by omega)]
  exact (retained_root_tree_mass_sum vertices size mass allowed).symm

theorem singleton_retained_mass (vertices : FiniteListing V) (mass : V → Nat)
    (size : vertices.elements.length = 1) (allowed : V → Prop) (root : {v : V // allowed v}) :
    retainedBlockTotalMass vertices mass allowed = mass root.val := by
  let roots := subtypeListing vertices allowed
  let labels : LabelIso {v : V // allowed v} Unit :=
    ⟨fun _ => (), fun _ => root,
      fun v => Subtype.ext (one_vertex_listing_equal vertices size root.val v.val).symm,
      fun v => by cases v; rfl⟩
  have transported := weighted_sum_relabel roots unitListing labels (fun v => mass v.val)
    (fun _ => mass root.val) (fun v => congrArg mass (one_vertex_listing_equal vertices size root.val v.val))
  exact transported.trans (Nat.add_zero _)

theorem block_unsigned_factor_singleton (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) (size : vertices.elements.length = 1) :
    blockUnsignedMassFactor vertices mass allowed =
      ((retainedRootTreeListing vertices allowed).elements.map
        (retainedRootTreeWeight vertices (fun v => 2 ^ mass v - 1)
          (fun root => 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root)))).sum := by
  have rows : ∀ root : {v : V // allowed v},
      ((allowedParentTreeListing vertices root.val allowed).elements.map (fun tree =>
        retainedRootTreeWeight vertices (fun v => 2 ^ mass v - 1)
          (fun root => 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root))
          (⟨root, tree⟩ : RetainedRootTreeChoice V allowed))).sum = 1 := by
    intro root
    unfold retainedRootTreeWeight
    rw [singleton_retained_mass vertices mass size allowed root]
    change ((allowedParentTreeListing vertices root.val allowed).elements.map (fun tree =>
      treeParentWeight vertices (fun v => 2 ^ mass v - 1) tree.val *
        2 ^ (mass root.val - mass root.val))).sum = 1
    rw [Nat.sub_self, Nat.pow_zero]
    simp only [Nat.mul_one]
    exact singleton_allowed_tree_sum vertices size _ allowed
  rw [retainedRootTreeListing, weighted_sigma_sum (subtypeListing vertices allowed)
    (fun root => allowedParentTreeListing vertices root.val allowed)]
  rw [show ((subtypeListing vertices allowed).elements.map (fun root =>
      ((allowedParentTreeListing vertices root.val allowed).elements.map (fun tree =>
        retainedRootTreeWeight vertices (fun v => 2 ^ mass v - 1)
          (fun root => 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root))
          (⟨root, tree⟩ : RetainedRootTreeChoice V allowed))).sum)).sum =
      ((subtypeListing vertices allowed).elements.map (fun _ => 1)).sum
        from congrArg List.sum (List.map_congr_left (fun root _ => rows root)),
    sum_map_constant, Nat.mul_one, selection_size_listing]
  unfold blockUnsignedMassFactor
  rw [if_pos size]

noncomputable def blockSignedMassFactor (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) : Int :=
  AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
    (blockUnsignedMassFactor vertices mass allowed : Int)

/-- Retained subsets of the same total mass are combined, retaining
their individual signed tree factors. -/
noncomputable def blockMassKernel (vertices : FiniteListing V) (mass : V → Nat) (t : Nat) : Int :=
  ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
    if retainedBlockTotalMass vertices mass allowed = t then blockSignedMassFactor vertices mass allowed else 0)).sum

theorem block_unsigned_empty (vertices : FiniteListing V) (mass : V → Nat) :
    blockUnsignedMassFactor vertices mass (fun _ => False) = 0 := by
  have empty : (subtypeListing vertices (fun _ => False)).elements = [] := by
    cases same : (subtypeListing vertices (fun _ => False)).elements with
    | nil => rfl
    | cons v rest => exact False.elim v.property
  unfold blockUnsignedMassFactor
  rw [empty]
  by_cases single : vertices.elements.length = 1
  · rw [if_pos single]
    simp [selectionSize]
  · rw [if_neg single]
    simp only [List.map_nil, List.sum_nil, Nat.mul_zero]

theorem block_mass_kernel_nonempty (vertices : FiniteListing V) (mass : V → Nat) (t : Nat) :
    blockMassKernel vertices mass t =
      ((nonemptyPredicateListing vertices).elements.map (fun allowed =>
        if retainedBlockTotalMass vertices mass allowed.val = t then
          blockSignedMassFactor vertices mass allowed.val else 0)).sum := by
  have filtered := weighted_subtype_sum_integer (predicateListing vertices.elements vertices.complete)
    (fun allowed => ∃ v, allowed v)
    (fun allowed => if retainedBlockTotalMass vertices mass allowed = t then
      blockSignedMassFactor vertices mass allowed else 0)
  unfold blockMassKernel
  refine Eq.trans ?_ filtered.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  by_cases populated : ∃ v, allowed v
  · rw [if_pos populated]
  · have empty : allowed = fun _ => False := by
      funext v
      apply propext
      exact ⟨fun member => populated ⟨v, member⟩, False.elim⟩
    rw [if_neg populated, empty, blockSignedMassFactor, block_unsigned_empty, Int.natCast_zero, Int.mul_zero]
    by_cases same : retainedBlockTotalMass vertices mass (fun _ => False) = t <;> simp only [same, if_true, if_false]

theorem block_mass_kernel_large (vertices : FiniteListing V) (mass : V → Nat) (t : Nat)
    (size : 2 ≤ vertices.elements.length) :
    blockMassKernel vertices mass t =
      ((nonemptyPredicateListing vertices).elements.map (fun allowed =>
        if retainedBlockTotalMass vertices mass allowed.val = t then
          AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
            (((((subtypeListing vertices allowed.val).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
              (vertices.elements.length - 2)) *
            (((subtypeListing vertices allowed.val).elements.map (fun r =>
              (2 ^ mass r.val - 1) *
                2 ^ (retainedBlockTotalMass vertices mass allowed.val - mass r.val))).sum) : Nat) : Int)
        else 0)).sum := by
  rw [block_mass_kernel_nonempty]
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  unfold blockSignedMassFactor blockUnsignedMassFactor
  rw [if_neg (show vertices.elements.length ≠ 1 by omega)]

theorem block_mass_kernel_singleton (vertices : FiniteListing V) (mass : V → Nat) (t : Nat)
    (size : vertices.elements.length = 1) (root : V) :
    blockMassKernel vertices mass t = if t = mass root then 1 else 0 := by
  let full : {allowed : V → Prop // ∃ v, allowed v} := ⟨fun _ => True, root, True.intro⟩
  have unique : ∀ allowed : {allowed : V → Prop // ∃ v, allowed v}, allowed = full := by
    intro allowed
    apply Subtype.ext
    funext v
    apply propext
    constructor
    · intro _; exact True.intro
    · intro _
      obtain ⟨w, present⟩ := allowed.property
      exact one_vertex_listing_equal vertices size w v ▸ present
  let labels : LabelIso {allowed : V → Prop // ∃ v, allowed v} Unit :=
    ⟨fun _ => (), fun _ => full, fun allowed => (unique allowed).symm, fun x => by cases x; rfl⟩
  have retained := singleton_retained_mass vertices mass size (fun _ => True) ⟨root, True.intro⟩
  have selected : selectionSize vertices.elements (fun _ => True) = 1 := by
    unfold selectionSize
    simp only [decide_true]
    rw [(List.filter_eq_self (p := fun _ : V => true) (l := vertices.elements)).mpr
      (fun _ _ => rfl), size]
  have weight : ∀ allowed : {allowed : V → Prop // ∃ v, allowed v},
      (if retainedBlockTotalMass vertices mass allowed.val = t then
        blockSignedMassFactor vertices mass allowed.val else 0) = if t = mass root then 1 else 0 := by
    intro allowed
    rw [unique allowed]
    change (if retainedBlockTotalMass vertices mass (fun _ => True) = t then
      blockSignedMassFactor vertices mass (fun _ => True) else 0) = _
    rw [retained]
    unfold blockSignedMassFactor blockUnsignedMassFactor
    rw [if_pos size, selected, size, Nat.sub_self, alternating_sign_zero]
    simp only [Int.natCast_one, Int.mul_one]
    by_cases same : t = mass root
    · rw [if_pos same.symm, if_pos same]
    · rw [if_neg (Ne.symm same), if_neg same]
  have transported := weighted_sum_relabel_integer (nonemptyPredicateListing vertices) unitListing labels
    (fun allowed => if retainedBlockTotalMass vertices mass allowed.val = t then
      blockSignedMassFactor vertices mass allowed.val else 0)
    (fun _ => if t = mass root then 1 else 0) weight
  exact (block_mass_kernel_nonempty vertices mass t).trans (transported.trans (Int.add_zero _))

end ReducibleFlow.Formal

