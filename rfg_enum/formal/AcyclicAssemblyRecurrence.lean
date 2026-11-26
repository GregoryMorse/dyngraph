module
public import SourcePartitionSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

noncomputable def sourceAssemblyTerm (n k m s : Nat) : Int :=
  (Binomial n s : Int) * (RegionBlockNumber s m : Int) *
    (2 ^ (s * (k - m)) : Nat) * (RegionAcyclicAssemblyNumber (n - s) (k - m) : Int)

theorem source_block_convolution_extend (s t k n : Nat) (bounded : s ≤ n) :
    sourceBlockConvolution s t k =
      IntPrefixSum (n + 1) (fun m => (RegionBlockNumber s m : Int) *
        (if m ≤ k then nonemptySourceSign m * (RegionAcyclicAssemblyNumber t (k - m) : Int) *
          (2 ^ (s * (k - m)) : Nat) else 0)) := by
  unfold sourceBlockConvolution
  apply Eq.symm
  apply int_prefix_sum_truncate
  · omega
  · intro m lower _
    rw [region_block_number_above_size s m (by omega), Int.natCast_zero, Int.zero_mul]

theorem int_prefix_sum_all_zero (n : Nat) (weight : Nat → Int)
    (zero : ∀ i, i < n → weight i = 0) : IntPrefixSum n weight = 0 := by
  have same := int_prefix_sum_congr n weight (fun _ => 0) zero
  exact same.trans (sum_map_zero_integer _)

theorem region_acyclic_assembly_rectangular_source_sum (n k : Nat) (positive : 0 < k) :
    (RegionAcyclicAssemblyNumber n k : Int) =
      IntPrefixSum (n + 1) (fun m => IntPrefixSum (n + 1) (fun s =>
        if m ≤ k then nonemptySourceSign m * sourceAssemblyTerm n k m s else 0)) := by
  rw [region_acyclic_assembly_binomial_source_sum n k positive]
  have rows := int_prefix_sum_congr (n + 1)
    (fun s => (Binomial n s : Int) * sourceBlockConvolution s (n - s) k)
    (fun s => IntPrefixSum (n + 1) (fun m =>
      if m ≤ k then nonemptySourceSign m * sourceAssemblyTerm n k m s else 0)) (by
      intro s bounded
      rw [source_block_convolution_extend s (n - s) k n (by omega)]
      rw [← int_prefix_sum_mul_left]
      apply int_prefix_sum_congr
      intro m _
      unfold sourceAssemblyTerm
      by_cases same : m ≤ k
      · rw [if_pos same, if_pos same]
        ac_rfl
      · rw [if_neg same, if_neg same, Int.mul_zero, Int.mul_zero])
  exact rows.trans (int_prefix_sum_exchange (n + 1) (n + 1) _)

theorem region_acyclic_assembly_source_block_sum (n k : Nat) (positive : 0 < k) (bounded : k ≤ n) :
    (RegionAcyclicAssemblyNumber n k : Int) =
      IntPrefixSum (k + 1) (fun m => nonemptySourceSign m *
        IntPrefixSum (n + 1) (fun s => sourceAssemblyTerm n k m s)) := by
  have rectangle := region_acyclic_assembly_rectangular_source_sum n k positive
  have truncated := int_prefix_sum_truncate
    (fun m => IntPrefixSum (n + 1) (fun s =>
      if m ≤ k then nonemptySourceSign m * sourceAssemblyTerm n k m s else 0))
    (k + 1) (n + 1) (by omega) (by
      intro m lower _
      apply int_prefix_sum_all_zero
      intro s _
      rw [if_neg (by omega)])
  refine rectangle.trans (truncated.trans ?_)
  apply int_prefix_sum_congr
  intro m lower
  have same : m ≤ k := by omega
  have rows := int_prefix_sum_congr (n + 1)
    (fun s => if m ≤ k then nonemptySourceSign m * sourceAssemblyTerm n k m s else 0)
    (fun s => nonemptySourceSign m * sourceAssemblyTerm n k m s)
    (fun _ _ => if_pos same)
  exact rows.trans (int_prefix_sum_mul_left (n + 1) (nonemptySourceSign m) _)

theorem source_assembly_term_low_zero (n k m s : Nat) (lower : s < m) :
    sourceAssemblyTerm n k m s = 0 := by
  unfold sourceAssemblyTerm
  rw [region_block_number_above_size s m lower, Int.natCast_zero, Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem source_assembly_term_high_zero (n k m s : Nat) (upper : n - (k - m) < s) (inRange : s ≤ n) :
    sourceAssemblyTerm n k m s = 0 := by
  unfold sourceAssemblyTerm
  rw [region_acyclic_assembly_number_above_size (n - s) (k - m) (by omega), Int.natCast_zero, Int.mul_zero]

theorem source_assembly_vertex_sum_bounds (n k m : Nat) (bounded : k ≤ n) (selected : m ≤ k) :
    IntPrefixSum (n + 1) (fun s => sourceAssemblyTerm n k m s) =
      IntPrefixSum (n - k + 1) (fun i => sourceAssemblyTerm n k m (m + i)) := by
  have upper := int_prefix_sum_truncate (fun s => sourceAssemblyTerm n k m s)
    (n - (k - m) + 1) (n + 1) (by omega) (by
      intro s lower inRange
      exact source_assembly_term_high_zero n k m s (by omega) (by omega))
  have size : m + (n - k + 1) = n - (k - m) + 1 := by omega
  rw [← size] at upper
  have low : IntPrefixSum m (fun s => sourceAssemblyTerm n k m s) = 0 :=
    int_prefix_sum_all_zero m _ (fun s lower => source_assembly_term_low_zero n k m s lower)
  exact upper.trans ((int_prefix_sum_split m (n - k + 1) (fun s => sourceAssemblyTerm n k m s)).trans (by
    rw [low, Int.zero_add]))

/-- The displayed D(v,k) recurrence, with m=j+1 and v'=m+i.
Both summation bounds follow from actual empty block/assembly families. -/
theorem region_acyclic_assembly_number_recurrence (n k : Nat) (positive : 0 < k) (bounded : k ≤ n) :
    (RegionAcyclicAssemblyNumber n k : Int) =
      IntPrefixSum k (fun j => AlternatingSign (j + 2) *
        IntPrefixSum (n - k + 1) (fun i =>
          sourceAssemblyTerm n k (j + 1) (j + 1 + i))) := by
  rw [region_acyclic_assembly_source_block_sum n k positive bounded,
    int_prefix_sum_head]
  simp only [nonemptySourceSign, if_true, Int.zero_mul, Int.zero_add]
  apply int_prefix_sum_congr
  intro j inRange
  have notZero : j + 1 ≠ 0 := by omega
  rw [if_neg notZero, source_assembly_vertex_sum_bounds n k (j + 1) bounded (by omega)]

end ReducibleFlow.Formal

