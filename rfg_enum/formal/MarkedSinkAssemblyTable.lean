module
public import FixedMarkedSinkCounting
public import AcyclicAssemblyTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

def markedSinkAssemblyTable (blocks assemblies : Nat → Nat → Nat) (unmarked marked k : Nat) : Int :=
  IntPrefixSum (k + 1) (fun m => AlternatingSign m *
    (assemblies unmarked (k - m) : Int) * (blocks marked m : Int) * (2 ^ (unmarked * m) : Nat))

theorem marked_sink_assembly_convolution_block_bounds (unmarked marked k : Nat) :
    markedSinkAssemblyConvolution unmarked marked k =
      markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k := by
  let weight := fun m => (RegionBlockNumber marked m : Int) *
    (if m ≤ k then AlternatingSign m * (RegionAcyclicAssemblyNumber unmarked (k - m) : Int) *
      (2 ^ (unmarked * m) : Nat) else 0)
  have extended : IntPrefixSum (marked + 1) weight = IntPrefixSum (max marked k + 1) weight := by
    apply Eq.symm
    apply int_prefix_sum_truncate
    · have bounded := Nat.le_max_left marked k
      omega
    · intro m lower _
      unfold weight
      rw [region_block_number_above_size marked m (by omega), Int.natCast_zero, Int.zero_mul]
  have truncated : IntPrefixSum (max marked k + 1) weight = IntPrefixSum (k + 1) weight := by
    apply int_prefix_sum_truncate
    · have bounded := Nat.le_max_right marked k
      omega
    · intro m lower _
      unfold weight
      rw [if_neg (by omega), Int.mul_zero]
  refine extended.trans (truncated.trans ?_)
  apply int_prefix_sum_congr
  intro m lower
  unfold weight
  rw [if_pos (by omega)]
  ac_rfl

theorem fixed_marked_sink_assembly_table_exact {V : Type u} {h : V} {selected : V → Prop} (outside : ¬ selected h)
    (vertices : FiniteListing V) (k : Nat) :
    fixedMarkedSinkAssemblyCount vertices h selected k =
      markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber
        ((splitComplementListing vertices selected).elements.length - 1)
        (splitSelectedListing vertices selected).elements.length k :=
  (fixed_marked_sink_assembly_count_convolution outside vertices k).trans
    (marked_sink_assembly_convolution_block_bounds _ _ _)

end ReducibleFlow.Formal

