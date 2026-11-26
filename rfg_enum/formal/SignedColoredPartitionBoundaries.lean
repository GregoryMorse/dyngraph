module
public import SignedColoredPartitionRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem signed_colored_partition_empty (vertices : FiniteListing V) (empty : ∀ _ : V, False)
    (ordinary correction : Nat → Int) (ku km : Nat) :
    signedColoredPartitionSum vertices ordinary correction ku km =
      if ku = 0 ∧ km = 0 then 1 else 0 := by
  let partition : Setoid V := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  have unique : ∀ other : Setoid V, other = partition := by
    intro other
    apply partition_ext
    intro v _
    exact False.elim (empty v)
  have partitions := finite_listing_unique (unrootedPartitionListing vertices) partition unique
  have noBlocks := empty_setoid_quotient empty partition
  have blocks := finite_listing_empty (quotientListing vertices partition) noBlocks
  have uniqueColors : ∀ other : Quotient partition → Prop, other = (fun _ => False) := by
    intro other
    funext block
    exact False.elim (noBlocks block)
  have colors := finite_listing_unique
    (predicateListing (quotientListing vertices partition).elements (quotientListing vertices partition).complete)
    (fun _ => False) uniqueColors
  unfold signedColoredPartitionSum
  rw [partitions]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
  unfold signedColoredPartitionCoefficient
  rw [colors]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
  unfold signedColoredPartitionContribution signedColoredPartitionWeight
    coloredPartitionUnmarkedCount coloredPartitionMarkedCount
  rw [blocks]
  simp only [selectionSize, List.filter_nil, List.length_nil, List.map_nil, List.prod_nil]
  by_cases hit : ku = 0 ∧ km = 0
  · rw [if_pos hit, if_pos ⟨hit.1.symm, hit.2.symm⟩]
  · rw [if_neg hit, if_neg (fun found => hit ⟨found.1.symm, found.2.symm⟩)]

theorem signed_colored_partition_number_zero (ordinary correction : Nat → Int) (ku km : Nat) :
    SignedColoredPartitionNumber ordinary correction 0 ku km =
      if ku = 0 ∧ km = 0 then 1 else 0 :=
  signed_colored_partition_empty (finListing 0) (fun v => Fin.elim0 v) ordinary correction ku km

theorem signed_colored_partition_contribution_above_bound (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (large : vertices.elements.length < ku + km)
    (partition : Setoid V) (marked : Quotient partition → Prop) :
    signedColoredPartitionContribution vertices ordinary correction ku km partition marked = 0 := by
  unfold signedColoredPartitionContribution
  rw [if_neg]
  intro hit
  have count := colored_partition_counts_total vertices partition marked
  have bound := partition_block_count_bound vertices partition
  omega

theorem signed_colored_partition_sum_above_bound (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (large : vertices.elements.length < ku + km) :
    signedColoredPartitionSum vertices ordinary correction ku km = 0 := by
  unfold signedColoredPartitionSum
  have coefficients (partition : Setoid V) :
      signedColoredPartitionCoefficient vertices ordinary correction ku km partition = 0 := by
    unfold signedColoredPartitionCoefficient
    exact (congrArg List.sum (List.map_congr_left (fun marked _ =>
      signed_colored_partition_contribution_above_bound vertices ordinary correction ku km large partition marked))).trans
      (sum_map_zero_integer _)
  exact (congrArg List.sum (List.map_congr_left (fun partition _ => coefficients partition))).trans
    (sum_map_zero_integer _)

theorem signed_colored_partition_number_above_bound (ordinary correction : Nat → Int)
    (n ku km : Nat) (large : n < ku + km) :
    SignedColoredPartitionNumber ordinary correction n ku km = 0 :=
  signed_colored_partition_sum_above_bound (finListing n) ordinary correction ku km
    ((fin_listing_length n).symm ▸ large)

theorem signed_colored_partition_contribution_no_blocks (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (anchor : V)
    (partition : Setoid V) (marked : Quotient partition → Prop) :
    signedColoredPartitionContribution vertices ordinary correction 0 0 partition marked = 0 := by
  unfold signedColoredPartitionContribution
  rw [if_neg]
  intro hit
  have count := colored_partition_counts_total vertices partition marked
  have positive := partition_block_count_positive vertices partition anchor
  omega

theorem signed_colored_partition_nonempty_no_blocks (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (anchor : V) :
    signedColoredPartitionSum vertices ordinary correction 0 0 = 0 := by
  rw [signed_colored_partition_anchor_recurrence vertices anchor]
  simp only [Nat.lt_irrefl, if_false, Int.add_zero]
  exact sum_map_zero_integer _

theorem signed_colored_partition_number_nonempty_no_blocks (ordinary correction : Nat → Int)
    (n : Nat) (positive : 0 < n) : SignedColoredPartitionNumber ordinary correction n 0 0 = 0 :=
  signed_colored_partition_nonempty_no_blocks (finListing n) ordinary correction ⟨0, positive⟩

end ReducibleFlow.Formal

