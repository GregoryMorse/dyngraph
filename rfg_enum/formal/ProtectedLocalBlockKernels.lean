module
public import ProtectedAssignmentSieve
public import FixedRootBlockKernel
public import CanonicalMassRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem partition_fixed_root_factor_local (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (block : Quotient partition) (root : PartitionBlock partition block) :
    partitionRootFactor vertices partition mass allowed block root =
      fixedRootUnsignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val)
        (globalRetainedToBlocks partition allowed block) root := by
  unfold partitionRootFactor fixedRootUnsignedMassFactor
  by_cases single : (partitionBlockListing vertices partition block).elements.length = 1
  · simp only [if_pos single]
  · simp only [if_neg single]
    exact (congrArg (fun capacity => (2 ^ mass root.val - 1) *
      capacity ^ ((partitionBlockListing vertices partition block).elements.length - 2) *
        2 ^ (partitionRetainedMass vertices partition mass allowed block - mass root.val))
      (partition_local_retained_capacity vertices partition mass allowed block).symm).trans
        (congrArg (fun total => (2 ^ mass root.val - 1) *
          (((subtypeListing (partitionBlockListing vertices partition block) (fun v => allowed v.val)).elements.map
            (fun v => 2 ^ mass v.val.val - 1)).sum ^
              ((partitionBlockListing vertices partition block).elements.length - 2)) *
                2 ^ (total - mass root.val))
          (partition_local_retained_mass vertices partition mass allowed block).symm)

abbrev ProtectedLocalRoot (partition : Setoid V) (a b : V) (block : Quotient partition)
    (allowed : PartitionBlock partition block → Prop) :=
  {v : PartitionBlock partition block // allowed v ∧
    (block = Quotient.mk partition a → v.val = a) ∧
    (block = Quotient.mk partition b → v.val = b)}

noncomputable def protectedLocalRootListing (vertices : FiniteListing V) (partition : Setoid V)
    (a b : V) (block : Quotient partition) (allowed : PartitionBlock partition block → Prop) :
    FiniteListing (ProtectedLocalRoot partition a b block allowed) :=
  subtypeListing (partitionBlockListing vertices partition block) _

noncomputable def protectedLocalUnsignedFactor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (block : Quotient partition) (allowed : PartitionBlock partition block → Prop) : Nat :=
  ((protectedLocalRootListing vertices partition a b block allowed).elements.map (fun root =>
    fixedRootUnsignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed root.val)).sum

noncomputable def protectedLocalSignedFactor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (block : Quotient partition) (allowed : PartitionBlock partition block → Prop) : Int :=
  AlternatingSign ((partitionBlockListing vertices partition block).elements.length -
    selectionSize (partitionBlockListing vertices partition block).elements allowed) *
      (protectedLocalUnsignedFactor vertices partition mass a b block allowed : Int)

noncomputable def protectedLocalBlockKernel (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (block : Quotient partition) (t : Nat) : Int :=
  ((predicateListing (partitionBlockListing vertices partition block).elements
    (partitionBlockListing vertices partition block).complete).elements.map (fun allowed =>
      if retainedBlockTotalMass (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed = t then
        protectedLocalSignedFactor vertices partition mass a b block allowed else 0)).sum

theorem protected_partition_unsigned_factor_local (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) (block : Quotient partition) :
    protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b block =
      protectedLocalUnsignedFactor vertices partition mass a b block (globalRetainedToBlocks partition allowed block) := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  exact partition_fixed_root_factor_local vertices partition mass allowed block root.val

theorem fixed_root_factor_sum (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) :
    ((subtypeListing vertices allowed).elements.map (fun root =>
      fixedRootUnsignedMassFactor vertices mass allowed root.val)).sum = blockUnsignedMassFactor vertices mass allowed := by
  unfold fixedRootUnsignedMassFactor blockUnsignedMassFactor
  by_cases single : vertices.elements.length = 1
  · simp only [if_pos single]
    rw [← selection_size_listing]
    simpa only [Nat.mul_one] using sum_map_constant (subtypeListing vertices allowed).elements 1
  · simp only [if_neg single]
    have rearrange : ∀ root : {v : V // allowed v},
        (2 ^ mass root.val - 1) *
          (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
            (vertices.elements.length - 2)) * 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root.val) =
        (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
          (vertices.elements.length - 2)) *
            ((2 ^ mass root.val - 1) * 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root.val)) := by
      intro root
      rw [Nat.mul_assoc, Nat.mul_left_comm]
    rw [congrArg List.sum (List.map_congr_left (fun root _ => rearrange root))]
    exact sum_map_mul_left_nat _ _ _

def protectedLocalOrdinaryRootLabels (partition : Setoid V) (a b : V) (block : Quotient partition)
    (allowed : PartitionBlock partition block → Prop)
    (first : block ≠ Quotient.mk partition a) (second : block ≠ Quotient.mk partition b) :
    LabelIso (ProtectedLocalRoot partition a b block allowed) {v : PartitionBlock partition block // allowed v} where
  forward v := ⟨v.val, v.property.1⟩
  backward v := ⟨v.val, v.property, fun same => False.elim (first same), fun same => False.elim (second same)⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem protected_local_ordinary_factor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (block : Quotient partition) (allowed : PartitionBlock partition block → Prop)
    (first : block ≠ Quotient.mk partition a) (second : block ≠ Quotient.mk partition b) :
    protectedLocalUnsignedFactor vertices partition mass a b block allowed =
      blockUnsignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed := by
  have transported := weighted_sum_relabel (protectedLocalRootListing vertices partition a b block allowed)
    (subtypeListing (partitionBlockListing vertices partition block) allowed)
    (protectedLocalOrdinaryRootLabels partition a b block allowed first second)
    (fun root => fixedRootUnsignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed root.val)
    (fun root => fixedRootUnsignedMassFactor (partitionBlockListing vertices partition block) (fun v => mass v.val) allowed root.val)
    (fun _ => rfl)
  exact transported.trans (fixed_root_factor_sum _ _ allowed)

theorem protected_local_ordinary_kernel (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (block : Quotient partition) (t : Nat)
    (first : block ≠ Quotient.mk partition a) (second : block ≠ Quotient.mk partition b) :
    protectedLocalBlockKernel vertices partition mass a b block t =
      blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val) t := by
  unfold protectedLocalBlockKernel blockMassKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  unfold protectedLocalSignedFactor blockSignedMassFactor
  rw [protected_local_ordinary_factor vertices partition mass a b block allowed first second]

theorem protected_local_first_factor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (allowed : PartitionBlock partition (Quotient.mk partition a) → Prop)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedLocalUnsignedFactor vertices partition mass a b (Quotient.mk partition a) allowed =
      if allowed ⟨a, rfl⟩ then
        fixedRootUnsignedMassFactor (partitionBlockListing vertices partition (Quotient.mk partition a))
          (fun v => mass v.val) allowed ⟨a, rfl⟩ else 0 := by
  unfold protectedLocalUnsignedFactor
  by_cases retained : allowed ⟨a, rfl⟩
  · rw [if_pos retained]
    let point : ProtectedLocalRoot partition a b (Quotient.mk partition a) allowed :=
      ⟨⟨a, rfl⟩, retained, fun _ => rfl, fun same => False.elim (different same)⟩
    have unique : ∀ v : ProtectedLocalRoot partition a b (Quotient.mk partition a) allowed, v = point :=
      fun v => Subtype.ext (Subtype.ext (v.property.2.1 rfl))
    rw [finite_listing_unique _ point unique]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl
  · rw [if_neg retained]
    have empty : ∀ v : ProtectedLocalRoot partition a b (Quotient.mk partition a) allowed, False := by
      intro v
      have same : v.val = ⟨a, rfl⟩ := Subtype.ext (v.property.2.1 rfl)
      exact retained (same ▸ v.property.1)
    rw [finite_listing_empty _ empty]
    rfl

theorem protected_local_second_factor (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (allowed : PartitionBlock partition (Quotient.mk partition b) → Prop)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedLocalUnsignedFactor vertices partition mass a b (Quotient.mk partition b) allowed =
      if allowed ⟨b, rfl⟩ then
        fixedRootUnsignedMassFactor (partitionBlockListing vertices partition (Quotient.mk partition b))
          (fun v => mass v.val) allowed ⟨b, rfl⟩ else 0 := by
  unfold protectedLocalUnsignedFactor
  by_cases retained : allowed ⟨b, rfl⟩
  · rw [if_pos retained]
    let point : ProtectedLocalRoot partition a b (Quotient.mk partition b) allowed :=
      ⟨⟨b, rfl⟩, retained, fun same => False.elim (different same.symm), fun _ => rfl⟩
    have unique : ∀ v : ProtectedLocalRoot partition a b (Quotient.mk partition b) allowed, v = point :=
      fun v => Subtype.ext (Subtype.ext (v.property.2.2 rfl))
    rw [finite_listing_unique _ point unique]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl
  · rw [if_neg retained]
    have empty : ∀ v : ProtectedLocalRoot partition a b (Quotient.mk partition b) allowed, False := by
      intro v
      have same : v.val = ⟨b, rfl⟩ := Subtype.ext (v.property.2.2 rfl)
      exact retained (same ▸ v.property.1)
    rw [finite_listing_empty _ empty]
    rfl

theorem protected_local_first_kernel (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (t : Nat) (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedLocalBlockKernel vertices partition mass a b (Quotient.mk partition a) t =
      protectedBlockMassKernel
        (subtypeListing (partitionBlockListing vertices partition (Quotient.mk partition a)) (fun v => v ≠ ⟨a, rfl⟩))
        (fun v => mass v.val.val) (mass a) t := by
  refine Eq.trans ?_ (fixed_root_kernel_protected
    (partitionBlockListing vertices partition (Quotient.mk partition a)) (fun v => mass v.val) ⟨a, rfl⟩ t)
  unfold protectedLocalBlockKernel fixedRootMassKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  unfold protectedLocalSignedFactor fixedRootSignedMassFactor
  rw [protected_local_first_factor vertices partition mass a b allowed different]
  by_cases retained : allowed ⟨a, rfl⟩ <;> simp only [retained, if_true, if_false, Int.natCast_zero, Int.mul_zero]

theorem protected_local_second_kernel (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (t : Nat) (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedLocalBlockKernel vertices partition mass a b (Quotient.mk partition b) t =
      protectedBlockMassKernel
        (subtypeListing (partitionBlockListing vertices partition (Quotient.mk partition b)) (fun v => v ≠ ⟨b, rfl⟩))
        (fun v => mass v.val.val) (mass b) t := by
  refine Eq.trans ?_ (fixed_root_kernel_protected
    (partitionBlockListing vertices partition (Quotient.mk partition b)) (fun v => mass v.val) ⟨b, rfl⟩ t)
  unfold protectedLocalBlockKernel fixedRootMassKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  unfold protectedLocalSignedFactor fixedRootSignedMassFactor
  rw [protected_local_second_factor vertices partition mass a b allowed different]
  by_cases retained : allowed ⟨b, rfl⟩ <;> simp only [retained, if_true, if_false, Int.natCast_zero, Int.mul_zero]

end ReducibleFlow.Formal

