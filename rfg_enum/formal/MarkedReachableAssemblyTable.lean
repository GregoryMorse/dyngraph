module
public import MarkedReachableAssemblyRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def markedReachableAssemblyTableFuel (blocks assemblies : Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, unmarked, marked, k => if k = 0 then (if unmarked = 0 ∧ marked = 0 then 1 else 0) else 0
  | fuel + 1, a, unmarked, marked, k =>
      if k = 0 then (if unmarked = 0 ∧ marked = 0 then 1 else 0) else
        (2 ^ (a * k) : Nat) * markedSinkAssemblyTable blocks assemblies unmarked marked k -
          IntPrefixSum k (fun m => IntPrefixSum (unmarked + 1) (fun i => IntPrefixSum (marked + 1) (fun j =>
            (Binomial unmarked i : Int) * (Binomial marked j : Int) *
              markedReachableAssemblyTableFuel blocks assemblies fuel a i j m *
              (2 ^ ((unmarked - i) * m) : Nat) *
              markedSinkAssemblyTable blocks assemblies (unmarked - i) (marked - j) (k - m))))

def markedReachableAssemblyTable (blocks assemblies : Nat → Nat → Nat) (a unmarked marked k : Nat) : Int :=
  markedReachableAssemblyTableFuel blocks assemblies k a unmarked marked k

theorem marked_reachable_assembly_table_fuel_exact (fuel a unmarked marked k : Nat) (bounded : k ≤ fuel) :
    markedReachableAssemblyTableFuel RegionBlockNumber RegionAcyclicAssemblyNumber fuel a unmarked marked k =
      MarkedReachableAssemblyNumber a unmarked marked k := by
  induction fuel generalizing a unmarked marked k with
  | zero =>
    have same : k = 0 := by omega
    subst k
    exact (marked_reachable_assembly_number_zero_column a unmarked marked).symm
  | succ fuel ih =>
    by_cases zero : k = 0
    · subst k
      exact (marked_reachable_assembly_number_zero_column a unmarked marked).symm
    · rw [markedReachableAssemblyTableFuel, if_neg zero,
        marked_reachable_assembly_number_recurrence_all_sizes a unmarked marked k]
      apply congrArg (fun value : Int => (2 ^ (a * k) : Nat) *
        markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k - value)
      apply int_prefix_sum_congr
      intro m lower
      apply int_prefix_sum_congr
      intro i _
      apply int_prefix_sum_congr
      intro j _
      unfold markedPooledAssemblyTerm
      rw [ih a i j m (by omega)]

theorem marked_reachable_assembly_table_exact (a unmarked marked k : Nat) :
    markedReachableAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber a unmarked marked k =
      MarkedReachableAssemblyNumber a unmarked marked k :=
  marked_reachable_assembly_table_fuel_exact k a unmarked marked k (Nat.le_refl k)

theorem marked_reachable_assembly_table_fuel_stable (first second a unmarked marked k : Nat)
    (left : k ≤ first) (right : k ≤ second) :
    markedReachableAssemblyTableFuel RegionBlockNumber RegionAcyclicAssemblyNumber first a unmarked marked k =
      markedReachableAssemblyTableFuel RegionBlockNumber RegionAcyclicAssemblyNumber second a unmarked marked k :=
  (marked_reachable_assembly_table_fuel_exact first a unmarked marked k left).trans
    (marked_reachable_assembly_table_fuel_exact second a unmarked marked k right).symm

theorem marked_reachable_assembly_table_above_size (a unmarked marked k : Nat) (above : unmarked + marked < k) :
    markedReachableAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber a unmarked marked k = 0 := by
  rw [marked_reachable_assembly_table_exact, marked_reachable_assembly_number_above_size a unmarked marked k above]

end ReducibleFlow.Formal

