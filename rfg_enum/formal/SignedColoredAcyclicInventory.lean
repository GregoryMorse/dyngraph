module
public import MarkedSourceHeaderSieve
public import ElectionColoredBlockInventory

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

noncomputable def coloredPartitionHeaderNumber (vertices : FiniteListing V) (partition : Setoid V)
    (marked : Quotient partition → Prop) : Nat :=
  finiteCardinality ⟨markedSourceHeaderGraphListing vertices (quotientListing vertices partition)
    (Quotient.mk partition) marked⟩

noncomputable def signedColoredAcyclicPartitionCoefficient (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (partition : Setoid V) : Int :=
  ((predicateListing (quotientListing vertices partition).elements
    (quotientListing vertices partition).complete).elements.map (fun marked =>
      signedColoredPartitionContribution vertices ordinary correction ku km partition marked *
        (coloredPartitionHeaderNumber vertices partition marked : Int))).sum

noncomputable def signedColoredAcyclicInventorySum (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) : Int :=
  ((unrootedPartitionListing vertices).elements.map
    (signedColoredAcyclicPartitionCoefficient vertices ordinary correction ku km)).sum

noncomputable def SignedColoredAcyclicInventoryNumber (ordinary correction : Nat → Int)
    (n ku km : Nat) : Int :=
  signedColoredAcyclicInventorySum (finListing n) ordinary correction ku km

theorem colored_partition_header_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (partition : Setoid V) (marked : Quotient partition → Prop) :
    coloredPartitionHeaderNumber source partition marked =
      coloredPartitionHeaderNumber target (relabelSetoid labels partition)
        (transportRetainedPredicate (unrootedQuotientLabels labels partition) marked) := by
  apply marked_source_header_graph_count_relabel source target
    (quotientListing source partition) (quotientListing target (relabelSetoid labels partition))
    labels (unrootedQuotientLabels labels partition)
  · intro tail
    rfl
  · intro head
    unfold transportRetainedPredicate
    rw [(unrootedQuotientLabels labels partition).left_inverse]

theorem signed_colored_acyclic_partition_coefficient_relabel (source : FiniteListing V)
    (target : FiniteListing W) (labels : LabelIso V W) (ordinary correction : Nat → Int)
    (ku km : Nat) (partition : Setoid V) :
    signedColoredAcyclicPartitionCoefficient source ordinary correction ku km partition =
      signedColoredAcyclicPartitionCoefficient target ordinary correction ku km (relabelSetoid labels partition) := by
  apply weighted_sum_relabel_integer _ _ (retainedPredicateLabels (unrootedQuotientLabels labels partition))
  intro marked
  rw [signed_colored_partition_contribution_relabel source target labels ordinary correction ku km partition marked,
    colored_partition_header_number_relabel source target labels partition marked]
  rfl

theorem signed_colored_acyclic_inventory_sum_relabel (source : FiniteListing V)
    (target : FiniteListing W) (labels : LabelIso V W) (ordinary correction : Nat → Int) (ku km : Nat) :
    signedColoredAcyclicInventorySum source ordinary correction ku km =
      signedColoredAcyclicInventorySum target ordinary correction ku km :=
  weighted_sum_relabel_integer _ _ (unrootedSetoidLabels labels) _ _
    (signed_colored_acyclic_partition_coefficient_relabel source target labels ordinary correction ku km)

theorem signed_colored_acyclic_inventory_by_size (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) :
    signedColoredAcyclicInventorySum vertices ordinary correction ku km =
      SignedColoredAcyclicInventoryNumber ordinary correction vertices.elements.length ku km :=
  signed_colored_acyclic_inventory_sum_relabel vertices (finListing vertices.elements.length)
    (listingLabelIso vertices) ordinary correction ku km

theorem signed_colored_acyclic_coefficient_above_bound (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (large : vertices.elements.length < ku + km)
    (partition : Setoid V) :
    signedColoredAcyclicPartitionCoefficient vertices ordinary correction ku km partition = 0 := by
  unfold signedColoredAcyclicPartitionCoefficient
  have term (marked : Quotient partition → Prop) :
      signedColoredPartitionContribution vertices ordinary correction ku km partition marked *
        (coloredPartitionHeaderNumber vertices partition marked : Int) = 0 := by
    rw [signed_colored_partition_contribution_above_bound vertices ordinary correction ku km large partition marked,
      Int.zero_mul]
  exact (congrArg List.sum (List.map_congr_left (fun marked _ => term marked))).trans (sum_map_zero_integer _)

theorem signed_colored_acyclic_inventory_above_bound (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (large : vertices.elements.length < ku + km) :
    signedColoredAcyclicInventorySum vertices ordinary correction ku km = 0 :=
  (congrArg List.sum (List.map_congr_left (fun partition _ =>
    signed_colored_acyclic_coefficient_above_bound vertices ordinary correction ku km large partition))).trans
      (sum_map_zero_integer _)

theorem signed_colored_acyclic_inventory_empty (vertices : FiniteListing V) (empty : ∀ _ : V, False)
    (ordinary correction : Nat → Int) (ku km : Nat) :
    signedColoredAcyclicInventorySum vertices ordinary correction ku km =
      if ku = 0 ∧ km = 0 then 1 else 0 := by
  have coefficients (partition : Setoid V) :
      signedColoredAcyclicPartitionCoefficient vertices ordinary correction ku km partition =
        signedColoredPartitionCoefficient vertices ordinary correction ku km partition := by
    unfold signedColoredAcyclicPartitionCoefficient signedColoredPartitionCoefficient
    apply congrArg List.sum
    apply List.map_congr_left
    intro marked _
    unfold coloredPartitionHeaderNumber
    rw [marked_source_header_empty_heads_count vertices (quotientListing vertices partition)
      (Quotient.mk partition) marked (empty_setoid_quotient empty partition), Int.natCast_one, Int.mul_one]
  have actual := congrArg List.sum (List.map_congr_left
    (l := (unrootedPartitionListing vertices).elements) (fun partition _ => coefficients partition))
  exact actual.trans (signed_colored_partition_empty vertices empty ordinary correction ku km)

theorem signed_colored_acyclic_inventory_nonempty_no_blocks (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (anchor : V) :
    signedColoredAcyclicInventorySum vertices ordinary correction 0 0 = 0 := by
  have coefficients (partition : Setoid V) :
      signedColoredAcyclicPartitionCoefficient vertices ordinary correction 0 0 partition = 0 := by
    unfold signedColoredAcyclicPartitionCoefficient
    have term (marked : Quotient partition → Prop) :
        signedColoredPartitionContribution vertices ordinary correction 0 0 partition marked *
          (coloredPartitionHeaderNumber vertices partition marked : Int) = 0 := by
      rw [signed_colored_partition_contribution_no_blocks vertices ordinary correction anchor partition marked,
        Int.zero_mul]
    exact (congrArg List.sum (List.map_congr_left (fun marked _ => term marked))).trans (sum_map_zero_integer _)
  exact (congrArg List.sum (List.map_congr_left
    (l := (unrootedPartitionListing vertices).elements) (fun partition _ => coefficients partition))).trans
      (sum_map_zero_integer _)

end ReducibleFlow.Formal

