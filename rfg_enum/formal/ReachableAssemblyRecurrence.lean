module
public import ReachablePartitionSubsetGrouping
public import AcyclicAssemblyTable
public import ExponentialSubstitutionIdentities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

noncomputable def pooledAssemblyTerm (a n k m s : Nat) : Int :=
  (Binomial n s : Int) * (RegionReachablePoolAssemblyNumber a s m : Int) *
    (2 ^ ((n - s) * m) : Nat) * (RegionAcyclicAssemblyNumber (n - s) (k - m) : Int)

theorem pooled_block_convolution_extend (a s t k n : Nat) (bounded : s ≤ n) :
    pooledBlockConvolution a s t k =
      IntPrefixSum (n + 1) (fun m => (RegionReachablePoolAssemblyNumber a s m : Int) *
        (if m ≤ k then (RegionAcyclicAssemblyNumber t (k - m) : Int) *
          (2 ^ (t * m) : Nat) else 0)) := by
  unfold pooledBlockConvolution
  apply Eq.symm
  apply int_prefix_sum_truncate
  · omega
  · intro m lower _
    rw [region_reachable_pool_number_above_size a s m (by omega), Int.natCast_zero, Int.zero_mul]

theorem region_pool_rectangular_reachable_sum (a n k : Nat) :
    (RegionAcyclicAssemblyNumber n k : Int) * (2 ^ (a * k) : Nat) =
      IntPrefixSum (n + 1) (fun m => IntPrefixSum (n + 1) (fun s =>
        if m ≤ k then pooledAssemblyTerm a n k m s else 0)) := by
  rw [region_pool_binomial_reachable_sum a n k]
  have rows := int_prefix_sum_congr (n + 1)
    (fun s => (Binomial n s : Int) * pooledBlockConvolution a s (n - s) k)
    (fun s => IntPrefixSum (n + 1) (fun m =>
      if m ≤ k then pooledAssemblyTerm a n k m s else 0)) (by
      intro s bounded
      rw [pooled_block_convolution_extend a s (n - s) k n (by omega)]
      rw [← int_prefix_sum_mul_left]
      apply int_prefix_sum_congr
      intro m _
      unfold pooledAssemblyTerm
      by_cases same : m ≤ k
      · rw [if_pos same, if_pos same]
        ac_rfl
      · rw [if_neg same, if_neg same, Int.mul_zero, Int.mul_zero])
  exact rows.trans (int_prefix_sum_exchange (n + 1) (n + 1) _)

theorem region_pool_reachable_block_sum (a n k : Nat) (bounded : k ≤ n) :
    (RegionAcyclicAssemblyNumber n k : Int) * (2 ^ (a * k) : Nat) =
      IntPrefixSum (k + 1) (fun m => IntPrefixSum (n + 1) (fun s =>
        pooledAssemblyTerm a n k m s)) := by
  have rectangle := region_pool_rectangular_reachable_sum a n k
  have truncated := int_prefix_sum_truncate
    (fun m => IntPrefixSum (n + 1) (fun s =>
      if m ≤ k then pooledAssemblyTerm a n k m s else 0))
    (k + 1) (n + 1) (by omega) (by
      intro m lower _
      apply int_prefix_sum_all_zero
      intro s _
      rw [if_neg (by omega)])
  refine rectangle.trans (truncated.trans ?_)
  apply int_prefix_sum_congr
  intro m lower
  apply int_prefix_sum_congr
  intro s _
  exact if_pos (by omega)

theorem pooled_assembly_full_reachable_term (a n k s : Nat) (bounded : s ≤ n) :
    pooledAssemblyTerm a n k k s =
      if s = n then (RegionReachablePoolAssemblyNumber a n k : Int) else 0 := by
  unfold pooledAssemblyTerm
  rw [Nat.sub_self, region_acyclic_assembly_zero_column]
  by_cases same : s = n
  · subst s
    rw [if_pos rfl, Nat.sub_self, if_pos rfl, binomial_diagonal,
      Int.natCast_one, Int.one_mul, Nat.zero_mul, Nat.pow_zero,
      Int.natCast_one, Int.mul_one, Int.mul_one]
  · have remaining : n - s ≠ 0 := by omega
    rw [if_neg same, if_neg remaining, Int.mul_zero]

theorem pooled_assembly_full_reachable_sum (a n k : Nat) :
    IntPrefixSum (n + 1) (fun s => pooledAssemblyTerm a n k k s) =
      (RegionReachablePoolAssemblyNumber a n k : Int) := by
  have terms := int_prefix_sum_congr (n + 1)
    (fun s => pooledAssemblyTerm a n k k s)
    (fun s => if s = n then (RegionReachablePoolAssemblyNumber a n k : Int) else 0)
    (fun s lower => pooled_assembly_full_reachable_term a n k s (by omega))
  exact terms.trans (int_prefix_sum_single (n + 1) n (by omega)
    (fun _ => (RegionReachablePoolAssemblyNumber a n k : Int)))

/-- The reachable pooled-assembly recurrence, including the empty reachable subset. -/
theorem region_reachable_pool_assembly_number_recurrence (a n k : Nat) (bounded : k ≤ n) :
    (RegionReachablePoolAssemblyNumber a n k : Int) =
      (2 ^ (a * k) : Nat) * (RegionAcyclicAssemblyNumber n k : Int) -
        IntPrefixSum k (fun m => IntPrefixSum (n + 1) (fun s => pooledAssemblyTerm a n k m s)) := by
  have counted := region_pool_reachable_block_sum a n k bounded
  rw [int_prefix_sum_succ, pooled_assembly_full_reachable_sum a n k] at counted
  rw [Int.mul_comm] at counted
  omega

theorem pooled_assembly_term_above_total_size (a n k m s : Nat) (above : n < k)
    (blocks : m ≤ k) (vertices : s ≤ n) : pooledAssemblyTerm a n k m s = 0 := by
  unfold pooledAssemblyTerm
  by_cases left : s < m
  · rw [region_reachable_pool_number_above_size a s m left, Int.natCast_zero,
      Int.mul_zero, Int.zero_mul, Int.zero_mul]
  · rw [region_acyclic_assembly_number_above_size (n - s) (k - m) (by omega),
      Int.natCast_zero, Int.mul_zero]

theorem region_reachable_pool_assembly_recurrence_all_sizes (a n k : Nat) :
    (RegionReachablePoolAssemblyNumber a n k : Int) =
      (2 ^ (a * k) : Nat) * (RegionAcyclicAssemblyNumber n k : Int) -
        IntPrefixSum k (fun m => IntPrefixSum (n + 1) (fun s => pooledAssemblyTerm a n k m s)) := by
  by_cases bounded : k ≤ n
  · exact region_reachable_pool_assembly_number_recurrence a n k bounded
  · have above : n < k := by omega
    rw [region_reachable_pool_number_above_size a n k above,
      region_acyclic_assembly_number_above_size n k above, Int.natCast_zero, Int.mul_zero]
    have empty : IntPrefixSum k (fun m => IntPrefixSum (n + 1) (fun s => pooledAssemblyTerm a n k m s)) = 0 := by
      apply int_prefix_sum_all_zero
      intro m lower
      apply int_prefix_sum_all_zero
      intro s inRange
      exact pooled_assembly_term_above_total_size a n k m s above (by omega) (by omega)
    rw [empty, Int.sub_self]

end ReducibleFlow.Formal

