module
public import CoReachSinkAssemblyRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def coReachSinkAssemblyTableFuel (reachable : Nat → Nat → Nat → Int) : Nat → Nat → Nat → Nat → Int
  | 0, _, n, k => if n = 0 ∧ k = 0 then 1 else 0
  | fuel + 1, a, n, k =>
      (2 ^ n : Nat) * reachable a n k -
        IntPrefixSum n (fun s => (Binomial n s : Int) *
          IntPrefixSum k (fun m => coReachSinkAssemblyTableFuel reachable fuel a s m *
            reachable (a + s) (n - s) (k - m)))

def coReachSinkAssemblyTable (reachable : Nat → Nat → Nat → Int) (a n k : Nat) : Int :=
  coReachSinkAssemblyTableFuel reachable n a n k

theorem co_reach_sink_assembly_table_fuel_exact (reachable : Nat → Nat → Nat → Int)
    (correct : ∀ a n k, reachable a n k = (RegionReachablePoolAssemblyNumber a n k : Int))
    (fuel a n k : Nat) (bounded : n ≤ fuel) :
    coReachSinkAssemblyTableFuel reachable fuel a n k = (RegionCoReachSinkAssemblyNumber a n k : Int) := by
  induction fuel generalizing a n k with
  | zero =>
    have empty : n = 0 := by omega
    subst n
    by_cases zero : k = 0
    · subst k
      rw [coReachSinkAssemblyTableFuel, if_pos ⟨rfl, rfl⟩, region_co_reach_sink_number_empty]
      rfl
    · rw [coReachSinkAssemblyTableFuel, if_neg (fun same => zero same.2),
        region_co_reach_sink_number_above_size a 0 k (by omega)]
      rfl
  | succ fuel ih =>
    rw [coReachSinkAssemblyTableFuel, correct a n k, region_co_reach_sink_assembly_number_recurrence]
    apply congrArg (fun value : Int => (2 ^ n : Nat) * (RegionReachablePoolAssemblyNumber a n k : Int) - value)
    apply int_prefix_sum_congr
    intro s lower
    apply congrArg (fun value : Int => (Binomial n s : Int) * value)
    apply int_prefix_sum_congr
    intro m _
    rw [ih a s m (by omega), correct (a + s) (n - s) (k - m)]

theorem co_reach_sink_assembly_table_exact (a n k : Nat) :
    coReachSinkAssemblyTable (reachableAssemblyTable RegionAcyclicAssemblyNumber) a n k =
      (RegionCoReachSinkAssemblyNumber a n k : Int) :=
  co_reach_sink_assembly_table_fuel_exact (reachableAssemblyTable RegionAcyclicAssemblyNumber)
    reachable_assembly_table_exact n a n k (Nat.le_refl n)

theorem co_reach_sink_assembly_table_nonnegative (a n k : Nat) :
    0 ≤ coReachSinkAssemblyTable (reachableAssemblyTable RegionAcyclicAssemblyNumber) a n k := by
  rw [co_reach_sink_assembly_table_exact]
  exact Int.natCast_nonneg _

theorem co_reach_sink_assembly_table_fuel_stable (first second a n k : Nat)
    (left : n ≤ first) (right : n ≤ second) :
    coReachSinkAssemblyTableFuel (reachableAssemblyTable RegionAcyclicAssemblyNumber) first a n k =
      coReachSinkAssemblyTableFuel (reachableAssemblyTable RegionAcyclicAssemblyNumber) second a n k :=
  (co_reach_sink_assembly_table_fuel_exact (reachableAssemblyTable RegionAcyclicAssemblyNumber)
    reachable_assembly_table_exact first a n k left).trans
    (co_reach_sink_assembly_table_fuel_exact (reachableAssemblyTable RegionAcyclicAssemblyNumber)
      reachable_assembly_table_exact second a n k right).symm

end ReducibleFlow.Formal

