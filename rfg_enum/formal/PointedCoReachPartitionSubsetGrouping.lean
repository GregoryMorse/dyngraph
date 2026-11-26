module
public import PointedCoReachPartitionReindexing
public import PointedCoReachPartitionBlockGrouping
public import RootAnchorSubsetGrouping
public import SourcePartitionSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def coPointedBlockConvolution (a s t k : Nat) : Int :=
  IntPrefixSum (s + 1) (fun m => (RegionCoReachPointedAssemblyNumber a s m : Int) *
    (if m ≤ k then (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int) else 0))

theorem region_reachable_pointed_subset_sum (a : Nat) (vertices : FiniteListing V)
    (h : V) (exit : {v // v ≠ h}) (k : Nat) :
    (finiteCardinality ⟨regionReachablePoolAssemblyListing (finListing a) vertices h k⟩ : Int) =
      ((nonrootBlockListing vertices h).elements.map (fun selected =>
        if selected.val exit.val then
          coPointedBlockConvolution a (splitSelectedListing vertices selected.val).elements.length
            ((splitComplementListing vertices selected.val).elements.length - 1) k
        else 0)).sum := by
  rw [region_reachable_pointed_split_partition_sum (finListing a) vertices h exit k]
  have rows := weighted_sigma_sum_integer (nonrootBlockListing vertices h)
    (fun selected => productListing
      (pointedPartitionListing (optionListing (splitSelectedListing vertices selected.val)) none)
      (pointedPartitionListing (splitComplementListing vertices selected.val) ⟨h, selected.property⟩))
    (splitPointedPoolPartitionWeight (finListing a) vertices k exit)
  refine rows.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  by_cases member : selected.val exit.val
  · rw [if_pos member]
    have pair := pointed_pool_partition_pair_block_convolution a
      (splitSelectedListing vertices selected.val)
      (optionListing (splitSelectedListing vertices selected.val)) none ⟨some ⟨exit.val, member⟩, by simp⟩
      (splitComplementListing vertices selected.val) ⟨h, selected.property⟩ k
    have terms : ∀ data : SplitPointedPartitionData V h selected.val selected.property,
        splitPointedPoolPartitionWeight (finListing a) vertices k exit ⟨selected, data⟩ =
          pointedPoolPartitionPairWeight a (splitSelectedListing vertices selected.val)
            (optionListing (splitSelectedListing vertices selected.val)) none ⟨some ⟨exit.val, member⟩, by simp⟩
            (splitComplementListing vertices selected.val) ⟨h, selected.property⟩ k data := by
      intro data
      unfold splitPointedPoolPartitionWeight
      rw [dif_pos member]
      rfl
    rw [congrArg List.sum (List.map_congr_left (fun data _ => terms data))]
    rw [option_listing_size] at pair
    simp only [Nat.add_sub_cancel] at pair
    exact pair
  · rw [if_neg member]
    have terms : ∀ data : SplitPointedPartitionData V h selected.val selected.property,
        splitPointedPoolPartitionWeight (finListing a) vertices k exit ⟨selected, data⟩ = 0 := by
      intro data
      unfold splitPointedPoolPartitionWeight
      rw [dif_neg member]
    rw [congrArg List.sum (List.map_congr_left (fun data _ => terms data))]
    exact sum_map_zero_integer _

theorem region_reachable_pointed_sum_unit_subset_sum (a : Nat) (vertices : FiniteListing V)
    (exit : V) (k : Nat) :
    (finiteCardinality ⟨regionReachablePoolAssemblyListing (finListing a)
      (sumListing unitListing vertices) (Sum.inl ()) k⟩ : Int) =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        if selected exit then coPointedBlockConvolution a (subtypeListing vertices selected).elements.length
          (subtypeListing vertices (fun v => ¬ selected v)).elements.length k else 0)).sum := by
  rw [region_reachable_pointed_subset_sum a _ _ ⟨.inr exit, by intro same; cases same⟩ k]
  have reindex := weighted_sum_relabel_integer (predicateListing vertices.elements vertices.complete)
    (nonrootBlockListing (sumListing unitListing vertices) (Sum.inl ())) (sumNonrootBlockLabels V)
    (fun selected => if selected exit then coPointedBlockConvolution a (subtypeListing vertices selected).elements.length
      (subtypeListing vertices (fun v => ¬ selected v)).elements.length k else 0)
    (fun selected => if selected.val (.inr exit) then coPointedBlockConvolution a
      (splitSelectedListing (sumListing unitListing vertices) selected.val).elements.length
      ((splitComplementListing (sumListing unitListing vertices) selected.val).elements.length - 1) k else 0)
    (by
      intro selected
      change (if selected exit then coPointedBlockConvolution a _ _ k else 0) =
        (if selected exit then coPointedBlockConvolution a
          (subtypeListing (sumListing unitListing vertices) (sumNonrootBlock selected).val).elements.length
          ((subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumNonrootBlock selected).val v)).elements.length - 1) k else 0)
      rw [sum_nonroot_selected_size, sum_nonroot_complement_size, Nat.add_sub_cancel_left])
  exact reindex.symm

theorem region_reachable_pointed_sum_unit_anchor_sum (a : Nat) (vertices : FiniteListing V)
    (exit : V) (k : Nat) :
    (finiteCardinality ⟨regionReachablePoolAssemblyListing (finListing a)
      (sumListing unitListing vertices) (Sum.inl ()) k⟩ : Int) =
      ((unrootedAnchorBlockListing vertices exit).elements.map (fun selected =>
        coPointedBlockConvolution a (subtypeListing vertices selected.val).elements.length
          (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length k)).sum := by
  rw [region_reachable_pointed_sum_unit_subset_sum]
  exact (weighted_subtype_sum_integer (predicateListing vertices.elements vertices.complete)
    (fun selected => selected exit) (fun selected => coPointedBlockConvolution a
      (subtypeListing vertices selected).elements.length
      (subtypeListing vertices (fun v => ¬ selected v)).elements.length k)).symm

theorem region_reachable_pointed_binomial_sum (a n k : Nat) :
    (RegionReachablePoolAssemblyNumber a (n + 1) k : Int) =
      IntPrefixSum (n + 1) (fun s => (Binomial n s : Int) * coPointedBlockConvolution a (s + 1) (n - s) k) := by
  let vertices := finListing (n + 1)
  let exit : Fin (n + 1) := ⟨0, by omega⟩
  have counted := region_reachable_pool_count_by_size a (sumListing unitListing vertices) (Sum.inl ()) k
  have size : (sumListing unitListing vertices).elements.length - 1 = n + 1 := by
    simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
      List.length_nil, fin_listing_length, vertices]
    omega
  rw [size] at counted
  have actual := (congrArg (fun count : Nat => (count : Int)) counted).symm.trans
    (region_reachable_pointed_sum_unit_anchor_sum a vertices exit k)
  have terms : ∀ selected : UnrootedAnchorBlock (Fin (n + 1)) exit,
      coPointedBlockConvolution a (subtypeListing vertices selected.val).elements.length
        (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length k =
      coPointedBlockConvolution a (subtypeListing vertices selected.val).elements.length
        (n + 1 - (subtypeListing vertices selected.val).elements.length) k := by
    intro selected
    have split := subset_and_complement_size vertices selected.val
    rw [fin_listing_length] at split
    have absent : (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length =
        n + 1 - (subtypeListing vertices selected.val).elements.length := by omega
    rw [absent]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (unrootedAnchorBlockListing vertices exit).elements) (fun selected _ => terms selected))
  have grouped := root_anchor_integer_size_sum vertices exit
    (fun s => coPointedBlockConvolution a s (n + 1 - s) k)
  rw [fin_listing_length, Nat.add_sub_cancel] at grouped
  exact actual.trans (changed.trans (grouped.trans (int_prefix_sum_congr (n + 1) _ _ (by
    intro s _
    rw [show n + 1 - (s + 1) = n - s by omega]))))

end ReducibleFlow.Formal

