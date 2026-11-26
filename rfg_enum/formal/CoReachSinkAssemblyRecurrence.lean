module
public import CoReachSinkPartitionSubsetGrouping
public import CoReachSinkAssemblyBounds
public import ReachableAssemblyTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem co_sink_block_convolution_block_bound (a s t k : Nat) :
    coSinkBlockConvolution a s t k =
      IntPrefixSum (k + 1) (fun m => (RegionCoReachSinkAssemblyNumber a s m : Int) *
        (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int)) := by
  unfold coSinkBlockConvolution
  by_cases bounded : k ≤ s
  · have truncated := int_prefix_sum_truncate
      (fun m => (RegionCoReachSinkAssemblyNumber a s m : Int) *
        (if m ≤ k then (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int) else 0))
      (k + 1) (s + 1) (by omega) (by
        intro m lower _
        rw [if_neg (by omega), Int.mul_zero])
    refine truncated.trans ?_
    apply int_prefix_sum_congr
    intro m lower
    rw [if_pos (by omega)]
  · have extended := int_prefix_sum_truncate
      (fun m => (RegionCoReachSinkAssemblyNumber a s m : Int) *
        (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int))
      (s + 1) (k + 1) (by omega) (by
        intro m lower _
        rw [region_co_reach_sink_number_above_size a s m (by omega), Int.natCast_zero, Int.zero_mul])
    refine Eq.trans ?_ extended.symm
    apply int_prefix_sum_congr
    intro m lower
    rw [if_pos (by omega)]

theorem region_reachable_pool_empty_row (a k : Nat) :
    RegionReachablePoolAssemblyNumber a 0 k = if k = 0 then 1 else 0 := by
  by_cases zero : k = 0
  · subst k
    rw [if_pos rfl, region_reachable_pool_number_empty]
  · rw [if_neg zero, region_reachable_pool_number_above_size a 0 k (by omega)]

theorem co_sink_block_convolution_empty_remainder (a n k : Nat) :
    coSinkBlockConvolution a n 0 k = (RegionCoReachSinkAssemblyNumber a n k : Int) := by
  rw [co_sink_block_convolution_block_bound]
  have terms := int_prefix_sum_congr (k + 1)
    (fun m => (RegionCoReachSinkAssemblyNumber a n m : Int) *
      (RegionReachablePoolAssemblyNumber (a + n) 0 (k - m) : Int))
    (fun m => if m = k then (RegionCoReachSinkAssemblyNumber a n m : Int) else 0) (by
      intro m lower
      rw [region_reachable_pool_empty_row]
      by_cases same : m = k
      · subst m
        rw [Nat.sub_self, if_pos rfl, Int.natCast_one, Int.mul_one, if_pos rfl]
      · rw [if_neg (show k - m ≠ 0 by omega), Int.natCast_zero, Int.mul_zero, if_neg same])
  exact terms.trans (int_prefix_sum_single (k + 1) k (by omega)
    (fun m => (RegionCoReachSinkAssemblyNumber a n m : Int)))

theorem co_sink_block_convolution_nonempty_remainder (a s t k : Nat) (nonempty : 0 < t) :
    coSinkBlockConvolution a s t k =
      IntPrefixSum k (fun m => (RegionCoReachSinkAssemblyNumber a s m : Int) *
        (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int)) := by
  rw [co_sink_block_convolution_block_bound, int_prefix_sum_succ, Nat.sub_self,
    region_reachable_pool_zero_column_integer, if_neg (by omega), Int.mul_zero, Int.add_zero]

/-- Exact sink-assembly sieve over every proper co-reaching vertex subset. -/
theorem region_co_reach_sink_assembly_number_recurrence (a n k : Nat) :
    (RegionCoReachSinkAssemblyNumber a n k : Int) =
      (2 ^ n : Nat) * (RegionReachablePoolAssemblyNumber a n k : Int) -
        IntPrefixSum n (fun s => (Binomial n s : Int) *
          IntPrefixSum k (fun m => (RegionCoReachSinkAssemblyNumber a s m : Int) *
            (RegionReachablePoolAssemblyNumber (a + s) (n - s) (k - m) : Int))) := by
  have counted := region_reachable_sink_binomial_sum a n k
  rw [int_prefix_sum_succ, Nat.sub_self, co_sink_block_convolution_empty_remainder,
    binomial_diagonal, Int.natCast_one, Int.one_mul] at counted
  have proper := int_prefix_sum_congr n
    (fun s => (Binomial n s : Int) * coSinkBlockConvolution a s (n - s) k)
    (fun s => (Binomial n s : Int) * IntPrefixSum k (fun m =>
      (RegionCoReachSinkAssemblyNumber a s m : Int) *
        (RegionReachablePoolAssemblyNumber (a + s) (n - s) (k - m) : Int))) (by
      intro s lower
      rw [co_sink_block_convolution_nonempty_remainder a s (n - s) k (by omega)])
  rw [proper, Int.mul_comm] at counted
  omega

end ReducibleFlow.Formal

