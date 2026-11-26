module
public import SignedColoredSourceSupportSum

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

noncomputable def signedColoredSourceNumericRemainder (ordinary correction : Nat → Int)
    (t s ku km a b : Nat) : Int :=
  if a ≤ ku ∧ b ≤ km then
    SignedColoredAcyclicInventoryNumber ordinary correction t (ku - a) (km - b) *
      (2 ^ (s * (ku - a)) : Nat) else 0

noncomputable def signedColoredSourceNumericConvolution (ordinary correction : Nat → Int)
    (cap s t ku km : Nat) : Int :=
  IntPrefixSum cap (fun a => IntPrefixSum cap (fun b =>
    SignedColoredPartitionNumber ordinary correction s a b *
      (nonemptySourceSign (a + b) * signedColoredSourceNumericRemainder ordinary correction t s ku km a b)))

theorem signed_colored_source_remainder_by_size (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (s ku km a b : Nat) :
    signedColoredSourceRemainderCoefficient vertices ordinary correction s ku km a b =
      signedColoredSourceNumericRemainder ordinary correction vertices.elements.length s ku km a b := by
  unfold signedColoredSourceRemainderCoefficient signedColoredSourceNumericRemainder
  rw [signed_colored_acyclic_inventory_by_size]

theorem signed_colored_source_pair_convolution_by_size (first : FiniteListing V) (second : FiniteListing W)
    (ordinary correction : Nat → Int) (cap ku km : Nat) :
    signedColoredSourcePairConvolution first second ordinary correction cap ku km =
      signedColoredSourceNumericConvolution ordinary correction cap first.elements.length second.elements.length ku km := by
  unfold signedColoredSourcePairConvolution signedColoredSourceNumericConvolution
  apply int_prefix_sum_congr
  intro a _
  apply int_prefix_sum_congr
  intro b _
  rw [signed_colored_partition_count_by_size, signed_colored_source_remainder_by_size]

theorem signed_colored_selected_convolution_by_size (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (cap ku km : Nat) (selected : V → Prop) :
    signedColoredSourcePairConvolution (subtypeListing vertices selected)
      (subtypeListing vertices (fun v => ¬ selected v)) ordinary correction cap ku km =
      signedColoredSourceNumericConvolution ordinary correction cap (selectionSize vertices.elements selected)
        (vertices.elements.length - selectionSize vertices.elements selected) ku km := by
  have sizes := subset_and_complement_size vertices selected
  rw [selection_size_listing] at sizes
  have remaining : (subtypeListing vertices (fun v => ¬ selected v)).elements.length =
      vertices.elements.length - selectionSize vertices.elements selected := by omega
  rw [signed_colored_source_pair_convolution_by_size, selection_size_listing, remaining]

theorem signed_colored_source_support_size_sum (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (cap ku km : Nat) (anchor : V)
    (bounded : vertices.elements.length < cap) (firstBound : ku < cap) (secondBound : km < cap) :
    signedColoredAcyclicInventorySum vertices ordinary correction ku km =
      IntPrefixSum (vertices.elements.length + 1) (fun s => (Binomial vertices.elements.length s : Int) *
        signedColoredSourceNumericConvolution ordinary correction cap s (vertices.elements.length - s) ku km) := by
  rw [signed_colored_source_support_convolution_sum vertices ordinary correction cap ku km anchor bounded firstBound secondBound]
  have moved := congrArg List.sum (List.map_congr_left
    (l := (predicateListing vertices.elements vertices.complete).elements)
    (fun selected _ => signed_colored_selected_convolution_by_size vertices ordinary correction cap ku km selected))
  refine moved.trans ?_
  have predicates : (predicateListing vertices.elements vertices.complete).elements =
      predicateCandidates vertices.elements := uniqueList_eq_of_nodup (predicateCandidates_nodup vertices.nodup)
  rw [predicates]
  exact subset_integer_size_sum vertices (fun s =>
    signedColoredSourceNumericConvolution ordinary correction cap s (vertices.elements.length - s) ku km)

theorem signed_colored_source_numeric_size_sum (ordinary correction : Nat → Int)
    (n ku km : Nat) (positive : 0 < n) (firstBound : ku ≤ n) (secondBound : km ≤ n) :
    SignedColoredAcyclicInventoryNumber ordinary correction n ku km =
      IntPrefixSum (n + 1) (fun s => (Binomial n s : Int) *
        signedColoredSourceNumericConvolution ordinary correction (n + 1) s (n - s) ku km) := by
  have actual := signed_colored_source_support_size_sum (finListing n) ordinary correction (n + 1) ku km
    ⟨0, positive⟩ (by rw [fin_listing_length]; omega) (by omega) (by omega)
  rw [fin_listing_length] at actual
  exact actual

end ReducibleFlow.Formal

