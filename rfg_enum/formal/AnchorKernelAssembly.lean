module
public import AnchorQuotientLabels

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

theorem permutation_product_integer {first second : List Int} (perm : first.Perm second) :
    first.prod = second.prod := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [List.prod_cons, ih]
  | swap a b tail => simp only [List.prod_cons, Int.mul_left_comm]
  | trans _ _ first second => exact first.trans second

theorem weighted_product_relabel_integer (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Int) (second : W → Int)
    (weights : ∀ v, first v = second (iso.forward v)) :
    (source.elements.map first).prod = (target.elements.map second).prod := by
  have products := permutation_product_integer ((label_iso_listing_permutation source target iso).map second)
  rw [List.map_map] at products
  exact (congrArg List.prod (List.map_congr_left (fun v _ => weights v))).trans products

theorem sorted_mass_permutation_equal {first second : List Nat} (perm : first.Perm second) :
    sortedMassList first = sortedMassList second :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered first) (sorted_mass_list_ordered second)
    ((sorted_mass_list_permutation first).trans (perm.trans (sorted_mass_list_permutation second).symm))

theorem sorted_mass_cons_sorted (t : Nat) (weights : List Nat) :
    sortedMassList (t :: sortedMassList weights) = sortedMassList (t :: weights) :=
  sorted_mass_permutation_equal ((sorted_mass_list_permutation weights).cons t)

noncomputable def partitionAssignedKernelProduct (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (assigned : Quotient partition → Nat) : Int :=
  ((quotientListing vertices partition).elements.map (fun block =>
    blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val)
      (assigned block))).prod

noncomputable def partitionAssignedMassState (vertices : FiniteListing V) (partition : Setoid V)
    (assigned : Quotient partition → Nat) : List Nat :=
  sortedMassList ((quotientListing vertices partition).elements.map assigned)

noncomputable def anchorAssignedMasses {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (t : Nat) (suffix : Quotient data.snd → Nat) : Quotient (joinUnrootedAnchorPartition data) → Nat :=
  fun block => match anchorQuotientForward data block with
    | .inl _ => t
    | .inr rest => suffix rest

theorem anchor_assigned_mass_at_anchor {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (t : Nat) (suffix : Quotient data.snd → Nat) :
    anchorAssignedMasses data t suffix (Quotient.mk _ anchor) = t := by
  unfold anchorAssignedMasses
  have labels := anchor_quotient_forward_backward data (Sum.inl ())
  change anchorQuotientForward data (Quotient.mk _ anchor) = Sum.inl () at labels
  rw [labels]

theorem anchor_assigned_mass_at_complement {anchor : V} (data : UnrootedAnchorPartitionData V anchor)
    (t : Nat) (suffix : Quotient data.snd → Nat) (block : Quotient data.snd) :
    anchorAssignedMasses data t suffix (anchorComplementQuotient data block) = suffix block := by
  unfold anchorAssignedMasses
  have labels := anchor_quotient_forward_backward data (Sum.inr block)
  change anchorQuotientForward data (anchorComplementQuotient data block) = Sum.inr block at labels
  rw [labels]

/-- The coefficient carried by the anchor block factors exactly from
the independent coefficient on the complement partition. -/
theorem anchor_assigned_kernel_product {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (mass : V → Nat)
    (t : Nat) (suffix : Quotient data.snd → Nat) :
    partitionAssignedKernelProduct vertices (joinUnrootedAnchorPartition data) mass
        (anchorAssignedMasses data t suffix) =
      blockMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val) t *
        partitionAssignedKernelProduct (subtypeListing vertices (fun v => ¬ data.fst.val v))
          data.snd (fun v => mass v.val) suffix := by
  let source := quotientListing vertices (joinUnrootedAnchorPartition data)
  let rest := quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd
  let first : Quotient (joinUnrootedAnchorPartition data) → Int := fun block =>
    blockMassKernel (partitionBlockListing vertices (joinUnrootedAnchorPartition data) block)
      (fun v => mass v.val) (anchorAssignedMasses data t suffix block)
  let second : Sum Unit (Quotient data.snd) → Int := fun label => first (anchorQuotientBackward data label)
  have products := weighted_product_relabel_integer source (sumListing unitListing rest)
    (anchorQuotientLabels data) first second (fun block => by
      change first block = first (anchorQuotientBackward data (anchorQuotientForward data block))
      rw [anchor_quotient_backward_forward data block])
  change (source.elements.map first).prod = _
  rw [products]
  simp only [sumListing, List.map_append, List.map_map, List.prod_append, unitListing,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.mul_one]
  change first (Quotient.mk _ anchor) *
    (rest.elements.map (fun block => first (anchorComplementQuotient data block))).prod = _
  have root : first (Quotient.mk _ anchor) =
      blockMassKernel (subtypeListing vertices data.fst.val) (fun v => mass v.val) t := by
    unfold first
    rw [anchor_assigned_mass_at_anchor data t suffix]
    exact anchor_block_kernel vertices data mass t
  rw [root]
  apply congrArg (fun value => blockMassKernel (subtypeListing vertices data.fst.val)
    (fun v => mass v.val) t * value)
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  unfold first
  rw [anchor_assigned_mass_at_complement data t suffix block]
  exact (anchor_complement_block_kernel vertices data mass block (suffix block)).symm

theorem anchor_assigned_mass_state {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (t : Nat) (suffix : Quotient data.snd → Nat) :
    partitionAssignedMassState vertices (joinUnrootedAnchorPartition data)
        (anchorAssignedMasses data t suffix) =
      sortedMassList (t :: partitionAssignedMassState
        (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix) := by
  let source := quotientListing vertices (joinUnrootedAnchorPartition data)
  let rest := quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd
  let second : Sum Unit (Quotient data.snd) → Nat := fun label =>
    match label with | .inl _ => t | .inr block => suffix block
  have perm := (label_iso_listing_permutation source (sumListing unitListing rest)
    (anchorQuotientLabels data)).map second
  rw [List.map_map] at perm
  change (source.elements.map (anchorAssignedMasses data t suffix)).Perm _ at perm
  simp only [sumListing, List.map_map, unitListing, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at perm
  change (source.elements.map (anchorAssignedMasses data t suffix)).Perm
    (t :: rest.elements.map suffix) at perm
  exact (sorted_mass_permutation_equal perm).trans
    (sorted_mass_cons_sorted t (rest.elements.map suffix)).symm

end ReducibleFlow.Formal

