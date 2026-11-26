module
public import PointedCoReachPartitionSubsetGrouping
public import CoReachSinkAssemblyRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem co_pointed_block_convolution_block_bound (a s t k : Nat) :
    coPointedBlockConvolution a s t k =
      IntPrefixSum (k + 1) (fun m => (RegionCoReachPointedAssemblyNumber a s m : Int) *
        (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int)) := by
  unfold coPointedBlockConvolution
  by_cases bounded : k ≤ s
  · have truncated := int_prefix_sum_truncate
      (fun m => (RegionCoReachPointedAssemblyNumber a s m : Int) *
        (if m ≤ k then (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int) else 0))
      (k + 1) (s + 1) (by omega) (by
        intro m lower _
        rw [if_neg (by omega), Int.mul_zero])
    refine truncated.trans ?_
    apply int_prefix_sum_congr
    intro m lower
    rw [if_pos (by omega)]
  · have extended := int_prefix_sum_truncate
      (fun m => (RegionCoReachPointedAssemblyNumber a s m : Int) *
        (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int))
      (s + 1) (k + 1) (by omega) (by
        intro m lower _
        rw [region_co_reach_pointed_number_above_size a s m (by omega), Int.natCast_zero, Int.zero_mul])
    refine Eq.trans ?_ extended.symm
    apply int_prefix_sum_congr
    intro m lower
    rw [if_pos (by omega)]

theorem co_pointed_block_convolution_empty_remainder (a n k : Nat) :
    coPointedBlockConvolution a n 0 k = (RegionCoReachPointedAssemblyNumber a n k : Int) := by
  rw [co_pointed_block_convolution_block_bound]
  have terms := int_prefix_sum_congr (k + 1)
    (fun m => (RegionCoReachPointedAssemblyNumber a n m : Int) *
      (RegionReachablePoolAssemblyNumber (a + n) 0 (k - m) : Int))
    (fun m => if m = k then (RegionCoReachPointedAssemblyNumber a n m : Int) else 0) (by
      intro m lower
      rw [region_reachable_pool_empty_row]
      by_cases same : m = k
      · subst m
        rw [Nat.sub_self, if_pos rfl, Int.natCast_one, Int.mul_one, if_pos rfl]
      · rw [if_neg (show k - m ≠ 0 by omega), Int.natCast_zero, Int.mul_zero, if_neg same])
  exact terms.trans (int_prefix_sum_single (k + 1) k (by omega)
    (fun m => (RegionCoReachPointedAssemblyNumber a n m : Int)))

theorem co_pointed_block_convolution_nonempty_remainder (a s t k : Nat) (nonempty : 0 < t) :
    coPointedBlockConvolution a s t k =
      IntPrefixSum k (fun m => (RegionCoReachPointedAssemblyNumber a s m : Int) *
        (RegionReachablePoolAssemblyNumber (a + s) t (k - m) : Int)) := by
  rw [co_pointed_block_convolution_block_bound, int_prefix_sum_succ, Nat.sub_self,
    region_reachable_pool_zero_column_integer, if_neg (by omega), Int.mul_zero, Int.add_zero]

/-- The exact pointed-exit sieve counts only cores containing the distinguished exit. -/
theorem region_co_reach_pointed_assembly_number_recurrence (a n k : Nat) :
    (RegionCoReachPointedAssemblyNumber a (n + 1) k : Int) =
      (RegionReachablePoolAssemblyNumber a (n + 1) k : Int) -
        IntPrefixSum n (fun s => (Binomial n s : Int) *
          IntPrefixSum k (fun m => (RegionCoReachPointedAssemblyNumber a (s + 1) m : Int) *
            (RegionReachablePoolAssemblyNumber (a + (s + 1)) (n - s) (k - m) : Int))) := by
  have counted := region_reachable_pointed_binomial_sum a n k
  rw [int_prefix_sum_succ, Nat.sub_self, co_pointed_block_convolution_empty_remainder,
    binomial_diagonal, Int.natCast_one, Int.one_mul] at counted
  have proper := int_prefix_sum_congr n
    (fun s => (Binomial n s : Int) * coPointedBlockConvolution a (s + 1) (n - s) k)
    (fun s => (Binomial n s : Int) * IntPrefixSum k (fun m =>
      (RegionCoReachPointedAssemblyNumber a (s + 1) m : Int) *
        (RegionReachablePoolAssemblyNumber (a + (s + 1)) (n - s) (k - m) : Int))) (by
      intro s lower
      rw [co_pointed_block_convolution_nonempty_remainder a (s + 1) (n - s) k (by omega)])
  rw [proper] at counted
  omega

end ReducibleFlow.Formal

