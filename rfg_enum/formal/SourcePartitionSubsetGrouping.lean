module
public import SourcePartitionBlockGrouping
public import MarkedSubsetConvolution
public import IntegerSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def sourceBlockConvolution (s t k : Nat) : Int :=
  IntPrefixSum (s + 1) (fun m => (RegionBlockNumber s m : Int) *
    (if m ≤ k then nonemptySourceSign m * (RegionAcyclicAssemblyNumber t (k - m) : Int) *
      (2 ^ (s * (k - m)) : Nat) else 0))

theorem option_listing_size (vertices : FiniteListing V) :
    (optionListing vertices).elements.length = vertices.elements.length + 1 := by
  change (uniqueList (none :: vertices.elements.map some)).length = _
  have nodup : (none :: vertices.elements.map some).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨vertex, _, same⟩ := List.mem_map.mp member
      cases same
    · exact nodup_map_on vertices.nodup (fun _ _ _ _ same => Option.some.inj same)
  rw [uniqueList_eq_of_nodup nodup, List.length_cons, List.length_map]

theorem region_assembly_source_subset_sum (vertices : FiniteListing V) (h : V) (k : Nat)
    (positive : 0 < k) :
    (finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ : Int) =
      ((nonrootBlockListing vertices h).elements.map (fun selected =>
        sourceBlockConvolution (splitSelectedListing vertices selected.val).elements.length
          ((splitComplementListing vertices selected.val).elements.length - 1) k)).sum := by
  rw [region_assembly_split_partition_sum vertices h k positive]
  have rows := weighted_sigma_sum_integer (nonrootBlockListing vertices h)
    (fun selected => productListing
      (pointedPartitionListing (optionListing (splitSelectedListing vertices selected.val)) none)
      (pointedPartitionListing (splitComplementListing vertices selected.val) ⟨h, selected.property⟩))
    (splitPartitionSourceWeight vertices k)
  refine rows.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have pair := source_partition_pair_block_convolution
    (optionListing (splitSelectedListing vertices selected.val)) none
    (splitComplementListing vertices selected.val) ⟨h, selected.property⟩
    (splitSelectedListing vertices selected.val).elements.length k
  change _ = sourceBlockConvolution _ _ _
  rw [option_listing_size] at pair
  simp only [Nat.add_sub_cancel] at pair
  exact pair

theorem region_assembly_sum_unit_source_subset_sum (vertices : FiniteListing V) (k : Nat)
    (positive : 0 < k) :
    (finiteCardinality ⟨regionAcyclicAssemblyListing (sumListing unitListing vertices) (Sum.inl ()) k⟩ : Int) =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        sourceBlockConvolution (subtypeListing vertices selected).elements.length
          (subtypeListing vertices (fun v => ¬ selected v)).elements.length k)).sum := by
  rw [region_assembly_source_subset_sum _ _ k positive]
  have reindex := weighted_sum_relabel_integer (predicateListing vertices.elements vertices.complete)
    (nonrootBlockListing (sumListing unitListing vertices) (Sum.inl ())) (sumNonrootBlockLabels V)
    (fun selected => sourceBlockConvolution (subtypeListing vertices selected).elements.length
      (subtypeListing vertices (fun v => ¬ selected v)).elements.length k)
    (fun selected => sourceBlockConvolution
      (splitSelectedListing (sumListing unitListing vertices) selected.val).elements.length
      ((splitComplementListing (sumListing unitListing vertices) selected.val).elements.length - 1) k)
    (by
      intro selected
      change sourceBlockConvolution _ _ _ = sourceBlockConvolution
        (subtypeListing (sumListing unitListing vertices) (sumNonrootBlock selected).val).elements.length
        ((subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumNonrootBlock selected).val v)).elements.length - 1) k
      rw [sum_nonroot_selected_size, sum_nonroot_complement_size, Nat.add_sub_cancel_left])
  exact reindex.symm

theorem region_acyclic_assembly_binomial_source_sum (n k : Nat) (positive : 0 < k) :
    (RegionAcyclicAssemblyNumber n k : Int) =
      IntPrefixSum (n + 1) (fun s => (Binomial n s : Int) * sourceBlockConvolution s (n - s) k) := by
  have counted := region_acyclic_assembly_count_by_size (sumListing unitListing (finListing n)) (Sum.inl ()) k
  have size : (sumListing unitListing (finListing n)).elements.length - 1 = n := by
    simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
      List.length_nil, fin_listing_length]
    omega
  rw [size] at counted
  have actual := (congrArg (fun count : Nat => (count : Int)) counted).symm.trans
    (region_assembly_sum_unit_source_subset_sum (finListing n) k positive)
  refine actual.trans ?_
  have terms : ∀ selected : Fin n → Prop,
      sourceBlockConvolution (subtypeListing (finListing n) selected).elements.length
        (subtypeListing (finListing n) (fun v => ¬ selected v)).elements.length k =
      sourceBlockConvolution (selectionSize (finListing n).elements selected)
        (n - selectionSize (finListing n).elements selected) k := by
    intro selected
    have split := subset_and_complement_size (finListing n) selected
    have chosen := selection_size_listing (finListing n) selected
    have absent : (subtypeListing (finListing n) (fun v => ¬ selected v)).elements.length =
        n - selectionSize (finListing n).elements selected := by
      rw [fin_listing_length] at split
      omega
    rw [chosen, absent]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (predicateListing (finListing n).elements (finListing n).complete).elements)
    (fun selected _ => terms selected))
  refine changed.trans ?_
  have elements : (predicateListing (finListing n).elements (finListing n).complete).elements =
      predicateCandidates (finListing n).elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup (finListing n).nodup)
  rw [elements]
  have grouped := subset_integer_size_sum (finListing n) (fun s => sourceBlockConvolution s (n - s) k)
  rw [fin_listing_length] at grouped
  exact grouped

end ReducibleFlow.Formal

