module
public import ReachableAssemblyRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def reachableAssemblyTableFuel (assemblies : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Int
  | 0, _, n, k => if k = 0 then (if n = 0 then 1 else 0) else 0
  | fuel + 1, a, n, k =>
      if k = 0 then (if n = 0 then 1 else 0) else
        (2 ^ (a * k) : Nat) * (assemblies n k : Int) -
          IntPrefixSum k (fun m => IntPrefixSum (n + 1) (fun s =>
            (Binomial n s : Int) * reachableAssemblyTableFuel assemblies fuel a s m *
              (2 ^ ((n - s) * m) : Nat) * (assemblies (n - s) (k - m) : Int)))

def reachableAssemblyTable (assemblies : Nat → Nat → Nat) (a n k : Nat) : Int :=
  reachableAssemblyTableFuel assemblies k a n k

theorem region_reachable_pool_zero_column_integer (a n : Nat) :
    (RegionReachablePoolAssemblyNumber a n 0 : Int) = if n = 0 then 1 else 0 := by
  rw [region_reachable_pool_number_zero_column, region_acyclic_assembly_zero_column]

theorem region_reachable_pool_number_empty (a : Nat) : RegionReachablePoolAssemblyNumber a 0 0 = 1 := by
  rw [region_reachable_pool_number_zero_column, region_acyclic_assembly_number_empty]

theorem region_reachable_pool_number_nonempty_zero (a n : Nat) :
    RegionReachablePoolAssemblyNumber a (n + 1) 0 = 0 := by
  rw [region_reachable_pool_number_zero_column, region_acyclic_assembly_number_nonempty_zero]

theorem reachable_assembly_table_fuel_exact (fuel a n k : Nat) (bounded : k ≤ fuel) :
    reachableAssemblyTableFuel RegionAcyclicAssemblyNumber fuel a n k =
      (RegionReachablePoolAssemblyNumber a n k : Int) := by
  induction fuel generalizing a n k with
  | zero =>
    have same : k = 0 := by omega
    subst k
    exact (region_reachable_pool_zero_column_integer a n).symm
  | succ fuel ih =>
    by_cases zero : k = 0
    · subst k
      exact (region_reachable_pool_zero_column_integer a n).symm
    · rw [reachableAssemblyTableFuel, if_neg zero,
        region_reachable_pool_assembly_recurrence_all_sizes a n k]
      apply congrArg (fun value : Int => (2 ^ (a * k) : Nat) * (RegionAcyclicAssemblyNumber n k : Int) - value)
      apply int_prefix_sum_congr
      intro m lower
      apply int_prefix_sum_congr
      intro s _
      unfold pooledAssemblyTerm
      rw [ih a s m (by omega)]

theorem reachable_assembly_table_exact (a n k : Nat) :
    reachableAssemblyTable RegionAcyclicAssemblyNumber a n k =
      (RegionReachablePoolAssemblyNumber a n k : Int) :=
  reachable_assembly_table_fuel_exact k a n k (Nat.le_refl k)

theorem reachable_assembly_table_nonnegative (a n k : Nat) :
    0 ≤ reachableAssemblyTable RegionAcyclicAssemblyNumber a n k := by
  rw [reachable_assembly_table_exact]
  exact Int.natCast_nonneg _

theorem reachable_assembly_table_fuel_stable (first second a n k : Nat) (left : k ≤ first) (right : k ≤ second) :
    reachableAssemblyTableFuel RegionAcyclicAssemblyNumber first a n k =
      reachableAssemblyTableFuel RegionAcyclicAssemblyNumber second a n k :=
  (reachable_assembly_table_fuel_exact first a n k left).trans
    (reachable_assembly_table_fuel_exact second a n k right).symm

end ReducibleFlow.Formal

