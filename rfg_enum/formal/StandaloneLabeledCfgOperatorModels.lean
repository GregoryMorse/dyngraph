module
public import StandaloneLabeledCfgOperators
public import LabeledTableExpressionCorrectness

@[expose] public section

/-! Every literal public-program transition agrees with the existing whole
source-family table model. The longer D row, truncated B row and reversed
marked convolution are justified at all orders. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_even_sign (n : Nat) :
    AlternatingSign n = (if n % 2 = 0 then 1 else -1) := by
  induction n with
  | zero => simp [AlternatingSign]
  | succ n ih =>
    rw [alternating_sign_succ, ih]
    by_cases even : n % 2 = 0
    · have odd : (n + 1) % 2 ≠ 0 := by omega
      simp only [ite_eq_left even, ite_eq_right odd]
    · have next : (n + 1) % 2 = 0 := by omega
      simp only [ite_eq_right even, ite_eq_left next]
      rfl

theorem standalone_cfg_source_sign (n : Nat) :
    AlternatingSign (n + 1) = (if n % 2 = 1 then 1 else -1) := by
  rw [alternating_sign_succ, standalone_cfg_even_sign]
  by_cases even : n % 2 = 0
  · have odd : n % 2 ≠ 1 := by omega
    simp only [ite_eq_left even, ite_eq_right odd]
  · have odd : n % 2 = 1 := by omega
    simp only [ite_eq_right even, ite_eq_left odd]
    rfl

theorem standalone_cfg_prefix_reverse (n : Nat) (weight : Nat → Int) :
    IntPrefixSum (n + 1) (fun i => weight (n - i)) = IntPrefixSum (n + 1) weight := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [int_prefix_sum_head, int_prefix_sum_succ (n + 1) weight]
    have tail : IntPrefixSum (n + 1) (fun i => weight (n + 1 - (i + 1))) =
        IntPrefixSum (n + 1) (fun i => weight (n - i)) := by
      apply int_prefix_sum_congr
      intro i _
      rw [Nat.add_sub_add_right]
    rw [tail, ih]
    simp only [Nat.sub_zero]
    omega

theorem standalone_cfg_content_model (m : Nat) :
    (standaloneCfgContent m).eval labeledTableValue = (m : Int) * (StrongRootNumber m : Int) := by
  by_cases one : m = 1
  · subst m
    simp [standaloneCfgContent, CachedIntExpr.eval, strong_root_number_one]
  · simp only [standaloneCfgContent, ite_eq_right one, CachedIntExpr.eval, labeledTableValue]

theorem standalone_cfg_block_expression_model (n k : Nat) (bounded : k ≤ n) :
    (standaloneCfgBlockExpression (n + 1) (k + 1)).eval labeledTableValue =
      (RegionBlockNumber (n + 1) (k + 1) : Int) := by
  let weight := fun i => (Binomial n i : Int) * (i + 1 : Nat) *
    (StrongRootNumber (i + 1) : Int) * (RegionBlockNumber (n - i) k : Int)
  have original := labeled_block_expression_exact (n + 1) (k + 1)
  simp only [labeledBlockExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue] at original
  have truncated : IntPrefixSum (n + 1) weight = IntPrefixSum (n - k + 1) weight := by
    apply int_prefix_sum_truncate
    · omega
    · intro i lower upper
      dsimp only [weight]
      rw [region_block_number_above_size (n - i) k (by omega), Int.natCast_zero, Int.mul_zero]
  calc
    (standaloneCfgBlockExpression (n + 1) (k + 1)).eval labeledTableValue =
        IntPrefixSum (n - k + 1) weight := by
      simp only [standaloneCfgBlockExpression, cached_prefix_sum_eval, CachedIntExpr.eval,
        standalone_cfg_content_model, labeledTableValue, Nat.add_sub_add_right, Nat.add_sub_cancel]
      apply int_prefix_sum_congr
      intro i _
      dsimp only [weight]
      ac_rfl
    _ = IntPrefixSum (n + 1) weight := truncated.symm
    _ = (RegionBlockNumber (n + 1) (k + 1) : Int) := original

theorem standalone_cfg_acyclic_expression_model (v k : Nat) (positive : 0 < k) (bounded : k ≤ v) :
    (standaloneCfgAcyclicExpression v k).eval labeledTableValue =
      (RegionAcyclicAssemblyNumber v k : Int) := by
  simp only [standaloneCfgAcyclicExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
  rw [region_acyclic_assembly_number_recurrence v k positive bounded]
  apply int_prefix_sum_congr
  intro j selected
  let weight := fun i => sourceAssemblyTerm v k (j + 1) (j + 1 + i)
  have truncated : IntPrefixSum (v - (j + 1) + 1) weight = IntPrefixSum (v - k + 1) weight := by
    apply int_prefix_sum_truncate
    · omega
    · intro i lower upper
      exact source_assembly_term_high_zero v k (j + 1) (j + 1 + i) (by omega) (by omega)
  calc
    _ = IntPrefixSum (v - (j + 1) + 1) (fun i => AlternatingSign (j + 2) * weight i) := by
      apply int_prefix_sum_congr
      intro i _
      dsimp only [weight, sourceAssemblyTerm]
      ac_rfl
    _ = AlternatingSign (j + 2) * IntPrefixSum (v - (j + 1) + 1) weight := int_prefix_sum_mul_left _ _ _
    _ = _ := congrArg (fun value => AlternatingSign (j + 2) * value) truncated

theorem standalone_cfg_marked_expression_model (vu vm blocks : Nat) :
    (standaloneCfgMarkedExpression vu vm blocks).eval labeledTableValue =
      markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber vu vm blocks := by
  simp only [standaloneCfgMarkedExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
  let weight := fun km => AlternatingSign km * (RegionAcyclicAssemblyNumber vu (blocks - km) : Int) *
    (RegionBlockNumber vm km : Int) * (2 ^ (vu * km) : Nat)
  have terms : IntPrefixSum (blocks + 1) (fun ku => AlternatingSign (blocks - ku) *
      (RegionAcyclicAssemblyNumber vu ku : Int) * (RegionBlockNumber vm (blocks - ku) : Int) *
      (2 ^ (vu * (blocks - ku)) : Nat)) =
      IntPrefixSum (blocks + 1) (fun ku => weight (blocks - ku)) := by
    apply int_prefix_sum_congr
    intro ku bound
    dsimp only [weight]
    rw [show blocks - (blocks - ku) = ku from by omega]
  exact terms.trans (standalone_cfg_prefix_reverse blocks weight)

theorem standalone_cfg_reachable_expression_model (vu capacity blocks : Nat) :
    (standaloneCfgReachableExpression vu capacity blocks).eval labeledTableValue =
      (RegionReachablePoolAssemblyNumber capacity vu blocks : Int) := by
  by_cases empty : vu = 0
  · subst vu
    by_cases zero : blocks = 0
    · subst blocks
      change (1 : Int) = (RegionReachablePoolAssemblyNumber capacity 0 0 : Int)
      exact (region_reachable_pool_zero_column_integer capacity 0).symm
    · simp [standaloneCfgReachableExpression, zero, CachedIntExpr.eval,
        region_reachable_pool_number_above_size capacity 0 blocks (by omega)]
  · by_cases zero : blocks = 0
    · subst blocks
      simp only [standaloneCfgReachableExpression, ite_eq_right empty]
      change (0 : Int) = (RegionReachablePoolAssemblyNumber capacity vu 0 : Int)
      simpa only [ite_eq_right empty] using (region_reachable_pool_zero_column_integer capacity vu).symm
    · have original := labeled_reachable_expression_exact capacity vu blocks
      simp only [labeledReachableExpression, ite_eq_right zero, cached_prefix_sum_eval, CachedIntExpr.eval,
        labeledTableValue] at original
      simp only [standaloneCfgReachableExpression, ite_eq_right empty, ite_eq_right zero, cached_prefix_sum_eval,
        CachedIntExpr.eval, labeledTableValue]
      rw [← original]
      rw [Int.mul_comm (RegionAcyclicAssemblyNumber vu blocks : Int)
        (2 ^ (capacity * blocks) : Nat)]
      apply congrArg (fun value : Int =>
        (2 ^ (capacity * blocks) : Nat) * (RegionAcyclicAssemblyNumber vu blocks : Int) - value)
      apply int_prefix_sum_congr
      intro keptBlocks _
      apply int_prefix_sum_congr
      intro keptVertices _
      ac_rfl

theorem standalone_cfg_marked_reachable_expression_model (vu vm blocks : Nat) :
    (standaloneCfgMarkedReachableExpression vu vm blocks).eval labeledTableValue =
      MarkedReachableAssemblyNumber 1 vu vm blocks := by
  by_cases zero : blocks = 0
  · subst blocks
    change (if vu = 0 ∧ vm = 0 then (1 : Int) else 0) = MarkedReachableAssemblyNumber 1 vu vm 0
    exact (marked_reachable_assembly_number_zero_column 1 vu vm).symm
  · have original := labeled_marked_reachable_expression_exact 1 vu vm blocks
    simp only [labeledMarkedReachableExpression, ite_eq_right zero, cached_prefix_sum_eval,
      CachedIntExpr.eval, labeledTableValue, Nat.one_mul] at original
    simp only [standaloneCfgMarkedReachableExpression, ite_eq_right zero, cached_prefix_sum_eval,
      CachedIntExpr.eval, standalone_cfg_marked_expression_model, labeledTableValue]
    rw [← original]
    rw [Int.mul_comm (markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber vu vm blocks)
      (2 ^ blocks : Nat)]
    apply congrArg (fun value : Int =>
      (2 ^ blocks : Nat) * markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber vu vm blocks - value)
    apply int_prefix_sum_congr
    intro keptBlocks _
    apply int_prefix_sum_congr
    intro keptUnmarked _
    apply int_prefix_sum_congr
    intro keptMarked _
    ac_rfl

theorem standalone_cfg_strong_expression_model (v : Nat) (nontrivial : 2 ≤ v) :
    (standaloneCfgStrongExpression v).eval labeledTableValue = (StrongRootNumber v : Int) := by
  simp only [standaloneCfgStrongExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
  exact (strong_root_marked_table_formula_vertices v nontrivial).symm

theorem standalone_cfg_source_expression_model (n : Nat) (positive : 0 < n) :
    (standaloneCfgSourceExpression n).eval labeledTableValue = labeledTableValue (.source n) := by
  by_cases one : n = 1
  · subst n
    have original := labeled_source_expression_exact 1
    simp only [labeledSourceExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue,
      int_prefix_sum_succ, int_prefix_sum_zero, Int.zero_add] at original
    have zero := region_reachable_pool_zero_column_integer 1 0
    rw [zero] at original
    simpa [standaloneCfgSourceExpression, CachedIntExpr.eval, labeledTableValue] using original
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa only [Nat.succ_eq_add_one, standaloneCfgSourceExpression, ite_eq_right one, Nat.add_sub_cancel,
      labeledSourceExpression, cached_prefix_sum_eval, CachedIntExpr.eval] using labeled_source_expression_exact (m + 1)

theorem standalone_cfg_rooted_expression_model (n : Nat) (positive : 0 < n) :
    (standaloneCfgRootedExpression n).eval labeledTableValue = labeledTableValue (.rooted n) := by
  simp only [standaloneCfgRootedExpression, cached_prefix_sum_eval, CachedIntExpr.eval, labeledTableValue]
  have original := labeled_rooted_table_formula (⟨0, positive⟩ : Fin n)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change _ = (simpleLabeledCount (finListing (m + 1)) (RootedReducible ⟨0, Nat.zero_lt_succ m⟩) : Int)
  rw [original]
  apply int_prefix_sum_congr
  intro i _
  ac_rfl

end ReducibleFlow.Formal

