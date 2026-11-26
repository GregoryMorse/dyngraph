module
public import RootAnchorSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def rootedAssemblyConvolution (n a : Nat) : Int :=
  (StrongRootNumber a : Int) * IntPrefixSum (n - a + 1)
    (fun k => (RegionReachablePoolAssemblyNumber a (n - a) k : Int))

theorem rooted_header_root_block_numeric_term (vertices : FiniteListing V) (h : V)
    (block : UnrootedAnchorBlock V h) :
    (StrongRootNumber (subtypeListing vertices block.val).elements.length : Int) *
      IntPrefixSum ((subtypeListing vertices (fun v => ¬ block.val v)).elements.length + 1)
        (fun k => (RegionReachablePoolAssemblyNumber (subtypeListing vertices block.val).elements.length
          (subtypeListing vertices (fun v => ¬ block.val v)).elements.length k : Int)) =
      rootedAssemblyConvolution vertices.elements.length (subtypeListing vertices block.val).elements.length := by
  have split := subset_and_complement_size vertices block.val
  have complement : (subtypeListing vertices (fun v => ¬ block.val v)).elements.length =
      vertices.elements.length - (subtypeListing vertices block.val).elements.length := by omega
  rw [complement]
  rfl

theorem rooted_labeled_table_convolution (vertices : FiniteListing V) (h : V) :
    (simpleLabeledCount vertices (RootedReducible h) : Int) =
      IntPrefixSum vertices.elements.length (fun m =>
        (Binomial (vertices.elements.length - 1) m : Int) * rootedAssemblyConvolution vertices.elements.length (m + 1)) := by
  rw [rooted_header_root_subset_table_formula vertices h]
  have normalized := congrArg List.sum (List.map_congr_left
    (l := (unrootedAnchorBlockListing vertices h).elements)
    (fun block _ => rooted_header_root_block_numeric_term vertices h block))
  exact normalized.trans (root_anchor_integer_size_sum vertices h (rootedAssemblyConvolution vertices.elements.length))

theorem labeled_rooted_table_formula {n : Nat} (h : Fin n) :
    (simpleLabeledCount (finListing n) (RootedReducible h) : Int) =
      IntPrefixSum n (fun m => (Binomial (n - 1) m : Int) *
        ((StrongRootNumber (m + 1) : Int) * IntPrefixSum (n - (m + 1) + 1)
          (fun k => (RegionReachablePoolAssemblyNumber (m + 1) (n - (m + 1)) k : Int)))) := by
  have actual := rooted_labeled_table_convolution (finListing n) h
  rw [fin_listing_length] at actual
  exact actual

theorem labeled_rooted_evaluator_formula {n : Nat} (h : Fin n) :
    (simpleLabeledCount (finListing n) (RootedReducible h) : Int) =
      IntPrefixSum n (fun m => (Binomial (n - 1) m : Int) *
        ((StrongRootNumber (m + 1) : Int) * IntPrefixSum (n - (m + 1) + 1)
          (fun k => reachableAssemblyTable RegionAcyclicAssemblyNumber (m + 1) (n - (m + 1)) k))) := by
  have actual := labeled_rooted_table_formula h
  simpa only [reachable_assembly_table_exact] using actual

theorem labeled_rooted_table_inner_tail_zero (n a k : Nat) (tail : n - a < k) :
    RegionReachablePoolAssemblyNumber a (n - a) k = 0 :=
  region_reachable_pool_number_above_size a (n - a) k tail

theorem labeled_rooted_table_fixed_inner_bound {n : Nat} (h : Fin n) :
    (simpleLabeledCount (finListing n) (RootedReducible h) : Int) =
      IntPrefixSum n (fun m => (Binomial (n - 1) m : Int) *
        ((StrongRootNumber (m + 1) : Int) * IntPrefixSum n
          (fun k => (RegionReachablePoolAssemblyNumber (m + 1) (n - (m + 1)) k : Int)))) := by
  rw [labeled_rooted_table_formula h]
  apply int_prefix_sum_congr
  intro m bound
  have truncated := int_prefix_sum_truncate
    (fun k => (RegionReachablePoolAssemblyNumber (m + 1) (n - (m + 1)) k : Int))
    (n - (m + 1) + 1) n (by omega) (by
      intro k lower _
      rw [labeled_rooted_table_inner_tail_zero n (m + 1) k (by omega)]
      rfl)
  rw [truncated]

end ReducibleFlow.Formal

