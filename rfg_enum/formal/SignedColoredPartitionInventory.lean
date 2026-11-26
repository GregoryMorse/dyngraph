module
public import SetPartitionAssembly
public import AnchorKernelAssembly
public import FiniteMarkedSelection
public import TwoColorSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

noncomputable def coloredPartitionUnmarkedCount (vertices : FiniteListing V)
    (partition : Setoid V) (marked : Quotient partition → Prop) : Nat :=
  selectionSize (quotientListing vertices partition).elements (fun block => ¬ marked block)

noncomputable def coloredPartitionMarkedCount (vertices : FiniteListing V)
    (partition : Setoid V) (marked : Quotient partition → Prop) : Nat :=
  selectionSize (quotientListing vertices partition).elements marked

noncomputable def signedColoredPartitionWeight (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (partition : Setoid V)
    (marked : Quotient partition → Prop) : Int :=
  ((quotientListing vertices partition).elements.map (fun block =>
    if marked block then correction (partitionBlockListing vertices partition block).elements.length
    else ordinary (partitionBlockListing vertices partition block).elements.length)).prod

noncomputable def signedColoredPartitionContribution (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (partition : Setoid V)
    (marked : Quotient partition → Prop) : Int :=
  if coloredPartitionUnmarkedCount vertices partition marked = ku ∧
      coloredPartitionMarkedCount vertices partition marked = km then
    signedColoredPartitionWeight vertices ordinary correction partition marked else 0

noncomputable def signedColoredPartitionCoefficient (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (partition : Setoid V) : Int :=
  ((predicateListing (quotientListing vertices partition).elements
    (quotientListing vertices partition).complete).elements.map
      (signedColoredPartitionContribution vertices ordinary correction ku km partition)).sum

noncomputable def signedColoredPartitionSum (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) : Int :=
  ((unrootedPartitionListing vertices).elements.map
    (signedColoredPartitionCoefficient vertices ordinary correction ku km)).sum

noncomputable def SignedColoredPartitionNumber (ordinary correction : Nat → Int)
    (n ku km : Nat) : Int :=
  signedColoredPartitionSum (finListing n) ordinary correction ku km

theorem colored_partition_counts_total (vertices : FiniteListing V) (partition : Setoid V)
    (marked : Quotient partition → Prop) :
    coloredPartitionMarkedCount vertices partition marked +
      coloredPartitionUnmarkedCount vertices partition marked =
        (quotientListing vertices partition).elements.length := by
  have sizes := subset_and_complement_size (quotientListing vertices partition) marked
  simpa only [selection_size_listing, coloredPartitionMarkedCount,
    coloredPartitionUnmarkedCount] using sizes

theorem signed_colored_partition_weight_relabel (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (ordinary correction : Nat → Int)
    (partition : Setoid V) (marked : Quotient partition → Prop) :
    signedColoredPartitionWeight source ordinary correction partition marked =
      signedColoredPartitionWeight target ordinary correction (relabelSetoid iso partition)
        (transportRetainedPredicate (unrootedQuotientLabels iso partition) marked) := by
  apply weighted_product_relabel_integer _ _ (unrootedQuotientLabels iso partition)
  intro block
  have size := bijection_listing_length (partitionBlockListing source partition block)
    (partitionBlockListing target (relabelSetoid iso partition)
      ((unrootedQuotientLabels iso partition).forward block)) (unrootedBlockLabels iso partition block).forward
    (unrootedBlockLabels iso partition block).backward
    (unrootedBlockLabels iso partition block).left_inverse
    (unrootedBlockLabels iso partition block).right_inverse
  have flag : transportRetainedPredicate (unrootedQuotientLabels iso partition) marked
      ((unrootedQuotientLabels iso partition).forward block) ↔ marked block := by
    unfold transportRetainedPredicate
    rw [(unrootedQuotientLabels iso partition).left_inverse]
  by_cases selected : marked block
  · rw [if_pos selected, if_pos (flag.mpr selected), size]
  · rw [if_neg selected, if_neg (fun hit => selected (flag.mp hit)), size]

theorem colored_partition_marked_count_relabel (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W)
    (partition : Setoid V) (marked : Quotient partition → Prop) :
    coloredPartitionMarkedCount source partition marked =
      coloredPartitionMarkedCount target (relabelSetoid iso partition)
        (transportRetainedPredicate (unrootedQuotientLabels iso partition) marked) :=
  retained_selection_size_relabel _ _ (unrootedQuotientLabels iso partition) marked

theorem colored_partition_unmarked_count_relabel (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W)
    (partition : Setoid V) (marked : Quotient partition → Prop) :
    coloredPartitionUnmarkedCount source partition marked =
      coloredPartitionUnmarkedCount target (relabelSetoid iso partition)
        (transportRetainedPredicate (unrootedQuotientLabels iso partition) marked) :=
  retained_selection_size_relabel _ _ (unrootedQuotientLabels iso partition)
    (fun block => ¬ marked block)

theorem signed_colored_partition_contribution_relabel (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (ordinary correction : Nat → Int)
    (ku km : Nat) (partition : Setoid V) (marked : Quotient partition → Prop) :
    signedColoredPartitionContribution source ordinary correction ku km partition marked =
      signedColoredPartitionContribution target ordinary correction ku km (relabelSetoid iso partition)
        (transportRetainedPredicate (unrootedQuotientLabels iso partition) marked) := by
  unfold signedColoredPartitionContribution
  rw [colored_partition_unmarked_count_relabel source target iso partition marked,
    colored_partition_marked_count_relabel source target iso partition marked,
    signed_colored_partition_weight_relabel source target iso ordinary correction partition marked]

theorem signed_colored_partition_coefficient_relabel (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (ordinary correction : Nat → Int)
    (ku km : Nat) (partition : Setoid V) :
    signedColoredPartitionCoefficient source ordinary correction ku km partition =
      signedColoredPartitionCoefficient target ordinary correction ku km (relabelSetoid iso partition) :=
  weighted_sum_relabel_integer _ _ (retainedPredicateLabels (unrootedQuotientLabels iso partition)) _ _
    (signed_colored_partition_contribution_relabel source target iso ordinary correction ku km partition)

theorem signed_colored_partition_sum_relabel (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (ordinary correction : Nat → Int)
    (ku km : Nat) :
    signedColoredPartitionSum source ordinary correction ku km =
      signedColoredPartitionSum target ordinary correction ku km :=
  weighted_sum_relabel_integer _ _ (unrootedSetoidLabels iso) _ _
    (signed_colored_partition_coefficient_relabel source target iso ordinary correction ku km)

theorem signed_colored_partition_count_by_size (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) :
    signedColoredPartitionSum vertices ordinary correction ku km =
      SignedColoredPartitionNumber ordinary correction vertices.elements.length ku km :=
  signed_colored_partition_sum_relabel vertices (finListing vertices.elements.length)
    (listingLabelIso vertices) ordinary correction ku km

end ReducibleFlow.Formal

