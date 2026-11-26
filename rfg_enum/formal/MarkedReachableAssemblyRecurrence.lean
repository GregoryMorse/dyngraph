module
public import MarkedReachableAssemblyBounds
public import ExponentialSubstitutionIdentities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

noncomputable def markedPooledAssemblyTerm (a unmarked marked k m i j : Nat) : Int :=
  (Binomial unmarked i : Int) * (Binomial marked j : Int) * MarkedReachableAssemblyNumber a i j m *
    (2 ^ ((unmarked - i) * m) : Nat) *
    markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber (unmarked - i) (marked - j) (k - m)

theorem colored_sink_block_convolution_exact_range (a i j unmarked marked k : Nat) :
    coloredSinkBlockConvolution a i j unmarked marked k (i + j + 1) =
      IntPrefixSum (k + 1) (fun m => MarkedReachableAssemblyNumber a i j m *
        markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked (k - m) *
          (2 ^ (unmarked * m) : Nat)) := by
  let weight := fun m => MarkedReachableAssemblyNumber a i j m *
    (if m ≤ k then markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked (k - m) *
      (2 ^ (unmarked * m) : Nat) else 0)
  have extended : IntPrefixSum (i + j + 1) weight = IntPrefixSum (max (i + j) k + 1) weight := by
    apply Eq.symm
    apply int_prefix_sum_truncate
    · have bound := Nat.le_max_left (i + j) k
      omega
    · intro m lower _
      unfold weight
      rw [marked_reachable_assembly_number_above_size a i j m (by omega), Int.zero_mul]
  have truncated : IntPrefixSum (max (i + j) k + 1) weight = IntPrefixSum (k + 1) weight := by
    apply int_prefix_sum_truncate
    · have bound := Nat.le_max_right (i + j) k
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

theorem marked_sink_pool_reachable_block_sum (a unmarked marked k : Nat) :
    (2 ^ (a * k) : Nat) * markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k =
      IntPrefixSum (k + 1) (fun m => IntPrefixSum (unmarked + 1) (fun i =>
        IntPrefixSum (marked + 1) (fun j => markedPooledAssemblyTerm a unmarked marked k m i j))) := by
  rw [marked_sink_pool_reachable_binomial_decomposition]
  have rows : markedPoolReachDecomposition a unmarked marked k =
      IntPrefixSum (unmarked + 1) (fun i => IntPrefixSum (marked + 1) (fun j =>
        IntPrefixSum (k + 1) (fun m => markedPooledAssemblyTerm a unmarked marked k m i j))) := by
    unfold markedPoolReachDecomposition
    apply int_prefix_sum_congr
    intro i _
    rw [← int_prefix_sum_mul_left]
    apply int_prefix_sum_congr
    intro j _
    rw [colored_sink_block_convolution_exact_range,
      ← int_prefix_sum_mul_left, ← int_prefix_sum_mul_left]
    apply int_prefix_sum_congr
    intro m _
    unfold markedPooledAssemblyTerm
    ac_rfl
  refine rows.trans ?_
  have inner := int_prefix_sum_congr (unmarked + 1)
    (fun i => IntPrefixSum (marked + 1) (fun j => IntPrefixSum (k + 1)
      (fun m => markedPooledAssemblyTerm a unmarked marked k m i j)))
    (fun i => IntPrefixSum (k + 1) (fun m => IntPrefixSum (marked + 1)
      (fun j => markedPooledAssemblyTerm a unmarked marked k m i j)))
    (fun i _ => int_prefix_sum_exchange (marked + 1) (k + 1) _)
  exact inner.trans (int_prefix_sum_exchange (unmarked + 1) (k + 1) _)

theorem marked_pooled_assembly_full_reachable_term (a unmarked marked k i j : Nat)
    (left : i ≤ unmarked) (right : j ≤ marked) :
    markedPooledAssemblyTerm a unmarked marked k k i j =
      if i = unmarked then (if j = marked then MarkedReachableAssemblyNumber a unmarked marked k else 0) else 0 := by
  unfold markedPooledAssemblyTerm
  rw [Nat.sub_self, marked_sink_assembly_table_zero_column]
  by_cases first : i = unmarked
  · subst i
    rw [if_pos rfl, Nat.sub_self, binomial_diagonal, Int.natCast_one, Int.one_mul,
      Nat.zero_mul, Nat.pow_zero, Int.natCast_one, Int.mul_one]
    by_cases second : j = marked
    · subst j
      rw [Nat.sub_self, if_pos ⟨rfl, rfl⟩, if_pos rfl, binomial_diagonal, Int.natCast_one, Int.one_mul, Int.mul_one]
    · have rest : marked - j ≠ 0 := by omega
      rw [if_neg second, if_neg (fun both => rest both.2), Int.mul_zero]
  · have rest : unmarked - i ≠ 0 := by omega
    rw [if_neg first, if_neg (fun both => rest both.1), Int.mul_zero]

theorem marked_pooled_assembly_full_reachable_sum (a unmarked marked k : Nat) :
    IntPrefixSum (unmarked + 1) (fun i => IntPrefixSum (marked + 1)
      (fun j => markedPooledAssemblyTerm a unmarked marked k k i j)) =
      MarkedReachableAssemblyNumber a unmarked marked k := by
  have rows : IntPrefixSum (unmarked + 1) (fun i => IntPrefixSum (marked + 1)
      (fun j => markedPooledAssemblyTerm a unmarked marked k k i j)) =
      IntPrefixSum (unmarked + 1) (fun i => if i = unmarked then MarkedReachableAssemblyNumber a unmarked marked k else 0) := by
    apply int_prefix_sum_congr
    intro i left
    have terms := int_prefix_sum_congr (marked + 1)
      (fun j => markedPooledAssemblyTerm a unmarked marked k k i j)
      (fun j => if i = unmarked then (if j = marked then MarkedReachableAssemblyNumber a unmarked marked k else 0) else 0)
      (fun j right => marked_pooled_assembly_full_reachable_term a unmarked marked k i j (by omega) (by omega))
    refine terms.trans ?_
    by_cases same : i = unmarked
    · rw [if_pos same]
      simp only [if_pos same]
      exact int_prefix_sum_single (marked + 1) marked (by omega) (fun _ => MarkedReachableAssemblyNumber a unmarked marked k)
    · simp only [if_neg same]
      exact int_prefix_sum_all_zero _ _ (fun _ _ => rfl)
  exact rows.trans (int_prefix_sum_single (unmarked + 1) unmarked (by omega)
    (fun _ => MarkedReachableAssemblyNumber a unmarked marked k))

/-- The displayed marked reachability recurrence follows from the actual signed family decomposition at every size. -/
theorem marked_reachable_assembly_number_recurrence_all_sizes (a unmarked marked k : Nat) :
    MarkedReachableAssemblyNumber a unmarked marked k =
      (2 ^ (a * k) : Nat) * markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k -
        IntPrefixSum k (fun m => IntPrefixSum (unmarked + 1) (fun i => IntPrefixSum (marked + 1)
          (fun j => markedPooledAssemblyTerm a unmarked marked k m i j))) := by
  have actual := marked_sink_pool_reachable_block_sum a unmarked marked k
  rw [int_prefix_sum_succ, marked_pooled_assembly_full_reachable_sum] at actual
  omega

end ReducibleFlow.Formal

