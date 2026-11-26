module
public import SingleProtectedMassAssembly
public import SeparatedAnchorPartitions
public import ProtectedAssemblySigns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def twoProtectedAssignedKernelProduct (vertices : FiniteListing V)
    (partition : Setoid V) (mass : V → Nat) (a b : V) (assigned : Quotient partition → Nat) : Int :=
  ((quotientListing vertices partition).elements.map (fun block =>
    if block = Quotient.mk partition a then
      fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition a))
        (fun v => mass v.val) ⟨a, rfl⟩ (assigned block)
    else if block = Quotient.mk partition b then
      fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition b))
        (fun v => mass v.val) ⟨b, rfl⟩ (assigned block)
    else blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val)
      (assigned block))).prod

theorem protected_partition_kernel_assigned (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedPartitionKernelCoefficient vertices partition mass a b vector =
      twoProtectedAssignedKernelProduct vertices partition mass a b (fun block => (vector block).val) := by
  unfold protectedPartitionKernelCoefficient twoProtectedAssignedKernelProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  by_cases first : block = Quotient.mk partition a
  · subst block
    rw [if_pos rfl, protected_local_first_kernel vertices partition mass a b _ different,
      fixed_root_kernel_protected]
  · rw [if_neg first]
    by_cases second : block = Quotient.mk partition b
    · subst block
      rw [if_pos rfl, protected_local_second_kernel vertices partition mass a b _ different,
        fixed_root_kernel_protected]
    · rw [if_neg second]
      exact protected_local_ordinary_kernel vertices partition mass a b block _ first second

theorem anchor_complement_quotient_injective {anchor : V}
    (data : UnrootedAnchorPartitionData V anchor) {first second : Quotient data.snd}
    (same : anchorComplementQuotient data first = anchorComplementQuotient data second) : first = second := by
  have tagged := congrArg (anchorQuotientForward data) same
  have left := anchor_quotient_forward_backward data (Sum.inr first)
  have right := anchor_quotient_forward_backward data (Sum.inr second)
  change anchorQuotientForward data (anchorComplementQuotient data first) = Sum.inr first at left
  change anchorQuotientForward data (anchorComplementQuotient data second) = Sum.inr second at right
  exact Sum.inr.inj (left.symm.trans (tagged.trans right))

theorem anchor_two_protected_kernel_product (vertices : FiniteListing V) (a b : V)
    (data : SeparatedAnchorPartitionData V a b) (mass : V → Nat)
    (t : Nat) (suffix : Quotient data.snd → Nat) :
    twoProtectedAssignedKernelProduct vertices (joinSeparatedAnchorPartition data).val mass a b
      (anchorAssignedMasses (forgetSeparatedAnchorData data) t suffix) =
      fixedRootMassKernel (subtypeListing vertices data.fst.val.val) (fun v => mass v.val)
        ⟨a, data.fst.val.property⟩ t *
      singleProtectedAssignedKernelProduct (subtypeListing vertices (fun v => ¬ data.fst.val.val v))
        data.snd (fun v => mass v.val) (separatedComplementMark data.fst) suffix := by
  let anchorData : UnrootedAnchorPartitionData V a := ⟨data.fst.val, data.snd⟩
  let source := quotientListing vertices (joinUnrootedAnchorPartition anchorData)
  let rest := quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd
  let first : Quotient (joinUnrootedAnchorPartition anchorData) → Int := fun block =>
    if block = Quotient.mk _ a then
      fixedRootMassKernel (partitionBlockListing vertices (joinUnrootedAnchorPartition anchorData) (Quotient.mk _ a))
        (fun v => mass v.val) ⟨a, rfl⟩ (anchorAssignedMasses anchorData t suffix block)
    else if block = Quotient.mk _ b then
      fixedRootMassKernel (partitionBlockListing vertices (joinUnrootedAnchorPartition anchorData) (Quotient.mk _ b))
        (fun v => mass v.val) ⟨b, rfl⟩ (anchorAssignedMasses anchorData t suffix block)
    else blockMassKernel (partitionBlockListing vertices (joinUnrootedAnchorPartition anchorData) block)
      (fun v => mass v.val) (anchorAssignedMasses anchorData t suffix block)
  let second : Sum Unit (Quotient data.snd) → Int := fun label => first (anchorQuotientBackward anchorData label)
  have products := weighted_product_relabel_integer source (sumListing unitListing rest)
    (anchorQuotientLabels anchorData) first second (fun block => by
      change first block = first (anchorQuotientBackward anchorData (anchorQuotientForward anchorData block))
      rw [anchor_quotient_backward_forward anchorData block])
  change (source.elements.map first).prod = _
  rw [products]
  simp only [sumListing, List.map_append, List.map_map, List.prod_append, unitListing,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.mul_one]
  change first (Quotient.mk _ a) *
    (rest.elements.map (fun block => first (anchorComplementQuotient anchorData block))).prod = _
  have root : first (Quotient.mk _ a) =
      fixedRootMassKernel (subtypeListing vertices data.fst.val.val) (fun v => mass v.val)
        ⟨a, data.fst.val.property⟩ t := by
    unfold first
    rw [if_pos rfl, anchor_assigned_mass_at_anchor anchorData t suffix]
    exact anchor_fixed_root_kernel vertices anchorData mass t
  rw [root]
  apply congrArg (fun value => fixedRootMassKernel (subtypeListing vertices data.fst.val.val)
    (fun v => mass v.val) ⟨a, data.fst.val.property⟩ t * value)
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  unfold first
  rw [if_neg (anchor_complement_quotient_not_anchor anchorData block),
    anchor_assigned_mass_at_complement anchorData t suffix block]
  by_cases same : block = Quotient.mk data.snd (separatedComplementMark data.fst)
  · subst block
    have mark : anchorComplementQuotient anchorData (Quotient.mk data.snd (separatedComplementMark data.fst)) =
        Quotient.mk (joinUnrootedAnchorPartition anchorData) b := rfl
    simp only [if_pos mark, if_true]
    exact (anchor_complement_fixed_root_kernel vertices anchorData mass
      (separatedComplementMark data.fst) (suffix (Quotient.mk data.snd (separatedComplementMark data.fst)))).symm
  · have absent : anchorComplementQuotient anchorData block ≠ Quotient.mk _ b := by
      intro related
      exact same (anchor_complement_quotient_injective anchorData related)
    rw [if_neg absent, if_neg same]
    exact (anchor_complement_block_kernel vertices anchorData mass block (suffix block)).symm

end ReducibleFlow.Formal

