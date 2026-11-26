module
public import ColoredSinkPairConvolution
public import ColoredReachPartitionReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def coloredSinkSubsetConvolution (a : Nat) (vertices : FiniteListing V)
    {h : V} (marked : V → Prop) (k : Nat) (selected : NonrootBlock V h) : Int :=
  let leftVertices := optionListing (splitSelectedListing vertices selected.val)
  let rightVertices := splitComplementListing vertices selected.val
  coloredSinkBlockConvolution a
    ((splitComplementListing leftVertices (splitSelectedVertexColor marked)).elements.length - 1)
    (splitSelectedListing leftVertices (splitSelectedVertexColor marked)).elements.length
    ((splitComplementListing rightVertices (splitComplementVertexColor marked)).elements.length - 1)
    (splitSelectedListing rightVertices (splitComplementVertexColor marked)).elements.length
    k leftVertices.elements.length

theorem fixed_marked_sink_pool_colored_subset_sum {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (a : Nat) (vertices : FiniteListing V) (k : Nat) :
    fixedMarkedSinkPoolAssemblyCount (finListing a) vertices h marked k =
      ((nonrootBlockListing vertices h).elements.map (coloredSinkSubsetConvolution a vertices marked k)).sum := by
  rw [fixed_marked_sink_pool_colored_split_sum outside]
  have rows := weighted_sigma_sum_integer (nonrootBlockListing vertices h)
    (fun selected => splitColoredPartitionListing selected.property vertices marked)
    (coloredSplitReachPartitionWeight (finListing a) vertices marked k)
  refine rows.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact colored_sink_partition_pair_block_convolution a
    (optionListing (splitSelectedListing vertices selected.val)) none
    (splitSelectedVertexColor marked) (fun impossible => impossible)
    (splitComplementListing vertices selected.val) ⟨h, selected.property⟩
    (splitComplementVertexColor marked) outside k

theorem fixed_marked_sink_colored_subset_convolution {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (a : Nat) (vertices : FiniteListing V) (k : Nat) :
    (2 ^ (a * k) : Nat) *
      markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber
        ((splitComplementListing vertices marked).elements.length - 1)
        (splitSelectedListing vertices marked).elements.length k =
      ((nonrootBlockListing vertices h).elements.map (coloredSinkSubsetConvolution a vertices marked k)).sum := by
  have count := fixed_marked_sink_pool_colored_subset_sum outside a vertices k
  rw [fixed_marked_sink_pool_assembly_count, fin_listing_length,
    fixed_marked_sink_assembly_table_exact outside vertices k] at count
  exact count

end ReducibleFlow.Formal

