module
public import SignedColoredAcyclicInventory

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def coloredPartitionSourceSign (vertices : FiniteListing V) (partition : Setoid V)
    (selected : Quotient partition → Prop) : Int :=
  if selectionSize (quotientListing vertices partition).elements selected = 0 then 0
  else AlternatingSign (selectionSize (quotientListing vertices partition).elements selected + 1)

noncomputable def signedColoredSourcePartitionTerm (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (partition : Setoid V)
    (selected : Quotient partition → Prop) : Int :=
  coloredPartitionSourceSign vertices partition selected *
    ((predicateListing (quotientListing vertices partition).elements
      (quotientListing vertices partition).complete).elements.map (fun marked =>
        signedColoredPartitionContribution vertices ordinary correction ku km partition marked *
          (coloredPartitionHeaderNumber vertices partition (unionSourceMarks marked selected) : Int))).sum

theorem signed_colored_header_marking_source_sieve (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (partition : Setoid V)
    (marked : Quotient partition → Prop) (nonempty : Nonempty (Quotient partition)) :
    signedColoredPartitionContribution vertices ordinary correction ku km partition marked *
        (coloredPartitionHeaderNumber vertices partition marked : Int) =
      ((predicateCandidates (quotientListing vertices partition).elements).map (fun selected =>
        coloredPartitionSourceSign vertices partition selected *
          (signedColoredPartitionContribution vertices ordinary correction ku km partition marked *
            (coloredPartitionHeaderNumber vertices partition (unionSourceMarks marked selected) : Int)))).sum := by
  have sieve := marked_source_header_count_sieve vertices (quotientListing vertices partition)
    (Quotient.mk partition) marked nonempty
  let coefficient := signedColoredPartitionContribution vertices ordinary correction ku km partition marked
  have weighted := congrArg (fun value : Int => coefficient * value) sieve
  have distributed := sum_map_mul_left_integer (predicateCandidates (quotientListing vertices partition).elements)
    coefficient (fun selected => coloredPartitionSourceSign vertices partition selected *
      (coloredPartitionHeaderNumber vertices partition (unionSourceMarks marked selected) : Int))
  refine weighted.trans (distributed.symm.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change coefficient * (coloredPartitionSourceSign vertices partition selected * _) =
    coloredPartitionSourceSign vertices partition selected * (coefficient * _)
  ac_rfl

theorem signed_colored_acyclic_partition_source_sieve (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (partition : Setoid V)
    (nonempty : Nonempty (Quotient partition)) :
    signedColoredAcyclicPartitionCoefficient vertices ordinary correction ku km partition =
      ((predicateCandidates (quotientListing vertices partition).elements).map
        (signedColoredSourcePartitionTerm vertices ordinary correction ku km partition)).sum := by
  unfold signedColoredAcyclicPartitionCoefficient
  have expanded := congrArg List.sum (List.map_congr_left
    (l := (predicateListing (quotientListing vertices partition).elements
      (quotientListing vertices partition).complete).elements)
    (fun marked _ => signed_colored_header_marking_source_sieve vertices ordinary correction ku km partition marked nonempty))
  refine expanded.trans ((sum_map_exchange_integer _ _ _).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact sum_map_mul_left_integer
    (predicateListing (quotientListing vertices partition).elements (quotientListing vertices partition).complete).elements
    (coloredPartitionSourceSign vertices partition selected)
    (fun marked => signedColoredPartitionContribution vertices ordinary correction ku km partition marked *
      (coloredPartitionHeaderNumber vertices partition (unionSourceMarks marked selected) : Int))

theorem signed_colored_acyclic_inventory_source_sieve (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (anchor : V) :
    signedColoredAcyclicInventorySum vertices ordinary correction ku km =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((predicateCandidates (quotientListing vertices partition).elements).map
          (signedColoredSourcePartitionTerm vertices ordinary correction ku km partition)).sum)).sum :=
  congrArg List.sum (List.map_congr_left (fun partition _ =>
    signed_colored_acyclic_partition_source_sieve vertices ordinary correction ku km partition ⟨Quotient.mk partition anchor⟩))

theorem signed_colored_source_empty_selection_zero (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (partition : Setoid V)
    (selected : Quotient partition → Prop)
    (empty : selectionSize (quotientListing vertices partition).elements selected = 0) :
    signedColoredSourcePartitionTerm vertices ordinary correction ku km partition selected = 0 := by
  unfold signedColoredSourcePartitionTerm coloredPartitionSourceSign
  rw [if_pos empty, Int.zero_mul]

end ReducibleFlow.Formal

