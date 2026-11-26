module
public import CoReachSinkPartitionBlockGrouping
public import SourcePartitionSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def coSinkBlockConvolution (a s t k : Nat) : Int :=
  IntPrefixSum (s + 1) (fun m => (RegionCoReachSinkAssemblyNumber a s m : Int) *
    (if m ≤ k then (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int) else 0))

theorem region_reachable_sink_subset_sum (a : Nat) (vertices : FiniteListing V) (h : V) (k : Nat) :
    (finiteCardinality ⟨regionReachableSinkAssemblyListing (finListing a) vertices h k⟩ : Int) =
      ((nonrootBlockListing vertices h).elements.map (fun selected =>
        coSinkBlockConvolution a (splitSelectedListing vertices selected.val).elements.length
          ((splitComplementListing vertices selected.val).elements.length - 1) k)).sum := by
  rw [region_reachable_sink_split_partition_sum (finListing a) vertices h k]
  have rows := weighted_sigma_sum_integer (nonrootBlockListing vertices h)
    (fun selected => productListing
      (pointedPartitionListing (optionListing (splitSelectedListing vertices selected.val)) none)
      (pointedPartitionListing (splitComplementListing vertices selected.val) ⟨h, selected.property⟩))
    (splitSinkPoolPartitionWeight (finListing a) vertices k)
  refine rows.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have pair := sink_pool_partition_pair_block_convolution a
    (splitSelectedListing vertices selected.val)
    (optionListing (splitSelectedListing vertices selected.val)) none
    (splitComplementListing vertices selected.val) ⟨h, selected.property⟩ k
  change _ = coSinkBlockConvolution _ _ _ _
  rw [option_listing_size] at pair
  simp only [Nat.add_sub_cancel] at pair
  exact pair

theorem region_reachable_sink_sum_unit_subset_sum (a : Nat) (vertices : FiniteListing V) (k : Nat) :
    (finiteCardinality ⟨regionReachableSinkAssemblyListing (finListing a)
      (sumListing unitListing vertices) (Sum.inl ()) k⟩ : Int) =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        coSinkBlockConvolution a (subtypeListing vertices selected).elements.length
          (subtypeListing vertices (fun v => ¬ selected v)).elements.length k)).sum := by
  rw [region_reachable_sink_subset_sum a _ _ k]
  have reindex := weighted_sum_relabel_integer (predicateListing vertices.elements vertices.complete)
    (nonrootBlockListing (sumListing unitListing vertices) (Sum.inl ())) (sumNonrootBlockLabels V)
    (fun selected => coSinkBlockConvolution a (subtypeListing vertices selected).elements.length
      (subtypeListing vertices (fun v => ¬ selected v)).elements.length k)
    (fun selected => coSinkBlockConvolution a
      (splitSelectedListing (sumListing unitListing vertices) selected.val).elements.length
      ((splitComplementListing (sumListing unitListing vertices) selected.val).elements.length - 1) k)
    (by
      intro selected
      change coSinkBlockConvolution a _ _ _ = coSinkBlockConvolution a
        (subtypeListing (sumListing unitListing vertices) (sumNonrootBlock selected).val).elements.length
        ((subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumNonrootBlock selected).val v)).elements.length - 1) k
      rw [sum_nonroot_selected_size, sum_nonroot_complement_size, Nat.add_sub_cancel_left])
  exact reindex.symm

theorem region_reachable_sink_binomial_sum (a n k : Nat) :
    (RegionReachablePoolAssemblyNumber a n k : Int) * (2 ^ n : Nat) =
      IntPrefixSum (n + 1) (fun s => (Binomial n s : Int) * coSinkBlockConvolution a s (n - s) k) := by
  have counted := region_reachable_sink_assembly_count (finListing a)
    (sumListing unitListing (finListing n)) (Sum.inl ()) k
  rw [region_reachable_pool_count_by_size a (sumListing unitListing (finListing n)) (Sum.inl ()) k] at counted
  have size : (sumListing unitListing (finListing n)).elements.length - 1 = n := by
    simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
      List.length_nil, fin_listing_length]
    omega
  rw [size] at counted
  have cast := congrArg (fun count : Nat => (count : Int)) counted
  rw [Int.natCast_mul] at cast
  have actual := cast.symm.trans (region_reachable_sink_sum_unit_subset_sum a (finListing n) k)
  refine actual.trans ?_
  have terms : ∀ selected : Fin n → Prop,
      coSinkBlockConvolution a (subtypeListing (finListing n) selected).elements.length
        (subtypeListing (finListing n) (fun v => ¬ selected v)).elements.length k =
      coSinkBlockConvolution a (selectionSize (finListing n).elements selected)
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
  have grouped := subset_integer_size_sum (finListing n) (fun s => coSinkBlockConvolution a s (n - s) k)
  rw [fin_listing_length] at grouped
  exact grouped

end ReducibleFlow.Formal

