module
public import RootedExitBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem region_co_reach_pointed_recurrence_full_blocks (a n k : Nat) :
    (RegionCoReachPointedAssemblyNumber a (n + 1) k : Int) =
      (RegionReachablePoolAssemblyNumber a (n + 1) k : Int) -
        IntPrefixSum n (fun s => (Binomial n s : Int) *
          IntPrefixSum (k + 1) (fun m => (RegionCoReachPointedAssemblyNumber a (s + 1) m : Int) *
            (RegionReachablePoolAssemblyNumber (a + (s + 1)) (n - s) (k - m) : Int))) := by
  rw [region_co_reach_pointed_assembly_number_recurrence]
  apply congrArg (fun count : Int => (RegionReachablePoolAssemblyNumber a (n + 1) k : Int) - count)
  apply int_prefix_sum_congr
  intro s bounded
  rw [int_prefix_sum_succ, Nat.sub_self, region_reachable_pool_zero_column_integer,
    if_neg (show n - s ≠ 0 by omega), Int.mul_zero, Int.add_zero]

/-- The actual pointed-exit graph family, recurrence, singleton boundary
and complete finite block range are verified together. -/
theorem co_reach_pointed_manuscript_table :
    (∀ a k, RegionCoReachPointedAssemblyNumber a 0 k = 0) ∧
    (∀ a n k, (RegionCoReachPointedAssemblyNumber a (n + 1) k : Int) =
      (RegionReachablePoolAssemblyNumber a (n + 1) k : Int) -
        IntPrefixSum n (fun s => (Binomial n s : Int) *
          IntPrefixSum (k + 1) (fun m => (RegionCoReachPointedAssemblyNumber a (s + 1) m : Int) *
            (RegionReachablePoolAssemblyNumber (a + (s + 1)) (n - s) (k - m) : Int)))) ∧
    RootedExitNumber 1 = 1 ∧
    (∀ n, (RootedExitNumber (n + 2) : Int) =
      (StrongRootNumber (n + 2) : Int) + IntPrefixSum (n + 1) (fun m =>
        (Binomial n m : Int) * (StrongRootNumber (m + 1) : Int) *
          IntPrefixSum (n + 2 - (m + 1) + 1) (fun k =>
            (RegionCoReachPointedAssemblyNumber (m + 1) (n + 2 - (m + 1)) k : Int)))) ∧
    (∀ a n k, n < k → RegionCoReachPointedAssemblyNumber a n k = 0) :=
  ⟨region_co_reach_pointed_number_empty, region_co_reach_pointed_recurrence_full_blocks,
    rooted_exit_number_one, rooted_exit_number_table_formula, region_co_reach_pointed_number_above_size⟩

end ReducibleFlow.Formal

