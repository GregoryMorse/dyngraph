module
public import SplitMarkedSinkSigns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem split_colored_exact_sink_pool_signed_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (marked : V → Prop) (markOutside : ¬ marked h)
    (saturated : ∀ v, marked ((joinSplitPointedPartition data).owner v) ↔ marked v) :
    markedPartitionSign vertices (joinSplitPointedPartition data) marked *
      (finiteCardinality ⟨partitionExactMarkedSinkPoolAssemblyListing pools vertices (joinSplitPointedPartition data)
        (fun root => marked root.val) (fun root => selected root.val)⟩ : Int) =
      (markedPartitionSign (optionListing (splitSelectedListing vertices selected)) data.fst (splitSelectedVertexColor marked) *
        (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools
          (optionListing (splitSelectedListing vertices selected)) data.fst
          (fun root => splitSelectedVertexColor marked root.val)⟩ : Int)) *
      (markedPartitionSign (splitComplementListing vertices selected) data.snd (splitComplementVertexColor marked) *
        (finiteCardinality ⟨partitionMarkedSinkAssemblyListing (splitComplementListing vertices selected) data.snd
          (fun root => splitComplementVertexColor marked root.val)⟩ : Int)) *
      (2 ^ (((splitComplementListing (splitComplementListing vertices selected) (splitComplementVertexColor marked)).elements.length - 1) *
        partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst) : Nat) := by
  rw [split_colored_marked_partition_sign vertices data marked,
    split_exact_marked_sink_pool_assembly_count pools vertices data (fun root => marked root.val),
    split_unreachable_unmarked_tail_count vertices data marked markOutside saturated,
    split_left_sink_marks_vertex_color data marked, split_right_sink_marks_vertex_color data marked,
    Int.natCast_mul, Int.natCast_mul]
  ac_rfl

end ReducibleFlow.Formal

