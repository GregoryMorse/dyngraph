module
public import SignedColoredPartitionAnchorSum

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem signed_colored_partition_anchor_recurrence (vertices : FiniteListing V) (anchor : V)
    (ordinary correction : Nat → Int) (ku km : Nat) :
    signedColoredPartitionSum vertices ordinary correction ku km =
      ((unrootedAnchorBlockListing vertices anchor).elements.map (fun block =>
        (if 0 < ku then ordinary (subtypeListing vertices block.val).elements.length *
          signedColoredPartitionSum (subtypeListing vertices (fun v => ¬ block.val v))
            ordinary correction (ku - 1) km else 0) +
        (if 0 < km then correction (subtypeListing vertices block.val).elements.length *
          signedColoredPartitionSum (subtypeListing vertices (fun v => ¬ block.val v))
            ordinary correction ku (km - 1) else 0))).sum := by
  unfold signedColoredPartitionSum
  rw [unrooted_partition_anchor_sum vertices anchor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  have changed := congrArg List.sum (List.map_congr_left
    (l := (unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val v))).elements)
    (fun partition _ => signed_colored_partition_anchor_coefficient vertices ordinary correction ⟨block, partition⟩ ku km))
  refine changed.trans ?_
  rw [sum_map_add_integer]
  by_cases uPositive : 0 < ku <;> by_cases mPositive : 0 < km <;>
    simp only [uPositive, mPositive, if_true, if_false,
      sum_map_mul_left_integer, sum_map_zero_integer]

theorem signed_colored_partition_unit_recurrence (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) :
    signedColoredPartitionSum (sumListing unitListing vertices) ordinary correction ku km =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        (if 0 < ku then ordinary (1 + (subtypeListing vertices selected).elements.length) *
          signedColoredPartitionSum (subtypeListing vertices (fun v => ¬ selected v))
            ordinary correction (ku - 1) km else 0) +
        (if 0 < km then correction (1 + (subtypeListing vertices selected).elements.length) *
          signedColoredPartitionSum (subtypeListing vertices (fun v => ¬ selected v))
            ordinary correction ku (km - 1) else 0))).sum := by
  rw [signed_colored_partition_anchor_recurrence _ (Sum.inl ())]
  have moved := weighted_sum_relabel_integer (predicateListing vertices.elements vertices.complete)
    (unrootedAnchorBlockListing (sumListing unitListing vertices) (Sum.inl ()))
    (sumAnchorBlockLabels V).symm
    (fun selected =>
      (if 0 < ku then ordinary (1 + (subtypeListing vertices selected).elements.length) *
        signedColoredPartitionSum (subtypeListing vertices (fun v => ¬ selected v))
          ordinary correction (ku - 1) km else 0) +
      (if 0 < km then correction (1 + (subtypeListing vertices selected).elements.length) *
        signedColoredPartitionSum (subtypeListing vertices (fun v => ¬ selected v))
          ordinary correction ku (km - 1) else 0))
    (fun block =>
      (if 0 < ku then ordinary (subtypeListing (sumListing unitListing vertices) block.val).elements.length *
        signedColoredPartitionSum (subtypeListing (sumListing unitListing vertices) (fun v => ¬ block.val v))
          ordinary correction (ku - 1) km else 0) +
      (if 0 < km then correction (subtypeListing (sumListing unitListing vertices) block.val).elements.length *
        signedColoredPartitionSum (subtypeListing (sumListing unitListing vertices) (fun v => ¬ block.val v))
          ordinary correction ku (km - 1) else 0)) (by
      intro selected
      change _ =
        (if 0 < ku then ordinary
          (subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val).elements.length *
          signedColoredPartitionSum
            (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumAnchorBlock selected).val v))
            ordinary correction (ku - 1) km else 0) +
        (if 0 < km then correction
          (subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val).elements.length *
          signedColoredPartitionSum
            (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumAnchorBlock selected).val v))
            ordinary correction ku (km - 1) else 0)
      rw [sum_anchor_selected_size,
        signed_colored_partition_sum_relabel (subtypeListing vertices (fun v => ¬ selected v))
          (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumAnchorBlock selected).val v))
          (sumAnchorComplementLabels selected).symm ordinary correction (ku - 1) km,
        signed_colored_partition_sum_relabel (subtypeListing vertices (fun v => ¬ selected v))
          (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumAnchorBlock selected).val v))
          (sumAnchorComplementLabels selected).symm ordinary correction ku (km - 1)])
  exact moved.symm

theorem signed_colored_partition_number_recurrence (ordinary correction : Nat → Int)
    (n ku km : Nat) :
    SignedColoredPartitionNumber ordinary correction (n + 1) ku km =
      IntPrefixSum (n + 1) (fun i => (Binomial n i : Int) *
        ((if 0 < ku then ordinary (i + 1) *
          SignedColoredPartitionNumber ordinary correction (n - i) (ku - 1) km else 0) +
        (if 0 < km then correction (i + 1) *
          SignedColoredPartitionNumber ordinary correction (n - i) ku (km - 1) else 0))) := by
  have initial := signed_colored_partition_count_by_size (sumListing unitListing (finListing n))
    ordinary correction ku km
  have size : (sumListing unitListing (finListing n)).elements.length = n + 1 := by
    simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
      List.length_nil, fin_listing_length]
    omega
  rw [size] at initial
  refine initial.symm.trans ((signed_colored_partition_unit_recurrence (finListing n) ordinary correction ku km).trans ?_)
  have term (selected : Fin n → Prop) :
      (if 0 < ku then ordinary (1 + (subtypeListing (finListing n) selected).elements.length) *
        signedColoredPartitionSum (subtypeListing (finListing n) (fun v => ¬ selected v))
          ordinary correction (ku - 1) km else 0) +
      (if 0 < km then correction (1 + (subtypeListing (finListing n) selected).elements.length) *
        signedColoredPartitionSum (subtypeListing (finListing n) (fun v => ¬ selected v))
          ordinary correction ku (km - 1) else 0) =
      (if 0 < ku then ordinary (selectionSize (finListing n).elements selected + 1) *
        SignedColoredPartitionNumber ordinary correction (n - selectionSize (finListing n).elements selected)
          (ku - 1) km else 0) +
      (if 0 < km then correction (selectionSize (finListing n).elements selected + 1) *
        SignedColoredPartitionNumber ordinary correction (n - selectionSize (finListing n).elements selected)
          ku (km - 1) else 0) := by
    have split := subset_and_complement_size (finListing n) selected
    have chosen := selection_size_listing (finListing n) selected
    have absent : (subtypeListing (finListing n) (fun v => ¬ selected v)).elements.length =
        n - selectionSize (finListing n).elements selected := by
      rw [fin_listing_length] at split
      omega
    rw [signed_colored_partition_count_by_size, signed_colored_partition_count_by_size,
      absent, chosen, Nat.add_comm 1]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (predicateListing (finListing n).elements (finListing n).complete).elements)
    (fun selected _ => term selected))
  refine changed.trans ?_
  have grouped := subset_listing_integer_size_sum (finListing n) (fun i =>
    (if 0 < ku then ordinary (i + 1) * SignedColoredPartitionNumber ordinary correction (n - i) (ku - 1) km else 0) +
    (if 0 < km then correction (i + 1) * SignedColoredPartitionNumber ordinary correction (n - i) ku (km - 1) else 0))
  rw [fin_listing_length] at grouped
  exact grouped

end ReducibleFlow.Formal

