module
public import AcyclicAssemblyRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def acyclicAssemblyTableFuel (blocks : Nat → Nat → Nat) : Nat → Nat → Nat → Int
  | 0, n, k => if k = 0 then (if n = 0 then 1 else 0) else 0
  | fuel + 1, n, k =>
      if k = 0 then (if n = 0 then 1 else 0) else
      if k ≤ n then
        IntPrefixSum k (fun j => AlternatingSign (j + 2) *
          IntPrefixSum (n - k + 1) (fun i =>
            (Binomial n (j + 1 + i) : Int) * (blocks (j + 1 + i) (j + 1) : Int) *
              (2 ^ ((j + 1 + i) * (k - (j + 1))) : Nat) *
              acyclicAssemblyTableFuel blocks fuel (n - (j + 1 + i)) (k - (j + 1))))
      else 0

def acyclicAssemblyTable (blocks : Nat → Nat → Nat) (n k : Nat) : Int :=
  acyclicAssemblyTableFuel blocks k n k

theorem region_acyclic_assembly_zero_column (n : Nat) :
    (RegionAcyclicAssemblyNumber n 0 : Int) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => rw [region_acyclic_assembly_number_empty]; rfl
  | succ n => rw [region_acyclic_assembly_number_nonempty_zero]; rfl

theorem acyclic_assembly_table_fuel_exact (fuel n k : Nat) (bounded : k ≤ fuel) :
    acyclicAssemblyTableFuel RegionBlockNumber fuel n k = (RegionAcyclicAssemblyNumber n k : Int) := by
  induction fuel generalizing n k with
  | zero =>
    have same : k = 0 := by omega
    subst k
    exact (region_acyclic_assembly_zero_column n).symm
  | succ fuel ih =>
    by_cases zero : k = 0
    · subst k
      exact (region_acyclic_assembly_zero_column n).symm
    · have positive : 0 < k := by omega
      by_cases size : k ≤ n
      · rw [acyclicAssemblyTableFuel, if_neg zero, if_pos size,
          region_acyclic_assembly_number_recurrence n k positive size]
        apply int_prefix_sum_congr
        intro j inRange
        apply congrArg (fun value : Int => AlternatingSign (j + 2) * value)
        apply int_prefix_sum_congr
        intro i _
        unfold sourceAssemblyTerm
        rw [ih (n - (j + 1 + i)) (k - (j + 1)) (by omega)]
      · rw [acyclicAssemblyTableFuel, if_neg zero, if_neg size,
          region_acyclic_assembly_number_above_size n k (by omega), Int.natCast_zero]

theorem acyclic_assembly_table_exact (n k : Nat) :
    acyclicAssemblyTable RegionBlockNumber n k = (RegionAcyclicAssemblyNumber n k : Int) :=
  acyclic_assembly_table_fuel_exact k n k (Nat.le_refl k)

theorem acyclic_assembly_table_nonnegative (n k : Nat) : 0 ≤ acyclicAssemblyTable RegionBlockNumber n k := by
  rw [acyclic_assembly_table_exact]
  exact Int.natCast_nonneg _

theorem acyclic_assembly_table_fuel_stable (first second n k : Nat) (left : k ≤ first) (right : k ≤ second) :
    acyclicAssemblyTableFuel RegionBlockNumber first n k = acyclicAssemblyTableFuel RegionBlockNumber second n k :=
  (acyclic_assembly_table_fuel_exact first n k left).trans (acyclic_assembly_table_fuel_exact second n k right).symm

end ReducibleFlow.Formal

