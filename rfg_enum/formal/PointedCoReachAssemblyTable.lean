module
public import PointedCoReachAssemblyRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def coReachPointedAssemblyTableFuel (reachable : Nat → Nat → Nat → Int) : Nat → Nat → Nat → Nat → Int
  | 0, _, _, _ => 0
  | fuel + 1, a, n, k => match n with
    | 0 => 0
    | v + 1 => reachable a (v + 1) k -
        IntPrefixSum v (fun s => (Binomial v s : Int) *
          IntPrefixSum k (fun m => coReachPointedAssemblyTableFuel reachable fuel a (s + 1) m *
            reachable (a + (s + 1)) (v - s) (k - m)))

def coReachPointedAssemblyTable (reachable : Nat → Nat → Nat → Int) (a n k : Nat) : Int :=
  coReachPointedAssemblyTableFuel reachable n a n k

theorem co_reach_pointed_assembly_table_fuel_exact (reachable : Nat → Nat → Nat → Int)
    (correct : ∀ a n k, reachable a n k = (RegionReachablePoolAssemblyNumber a n k : Int))
    (fuel a n k : Nat) (bounded : n ≤ fuel) :
    coReachPointedAssemblyTableFuel reachable fuel a n k = (RegionCoReachPointedAssemblyNumber a n k : Int) := by
  induction fuel generalizing a n k with
  | zero =>
    have empty : n = 0 := by omega
    subst n
    rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [coReachPointedAssemblyTableFuel, correct a (n + 1) k,
        region_co_reach_pointed_assembly_number_recurrence]
      apply congrArg (fun value : Int => (RegionReachablePoolAssemblyNumber a (n + 1) k : Int) - value)
      apply int_prefix_sum_congr
      intro s lower
      apply congrArg (fun value : Int => (Binomial n s : Int) * value)
      apply int_prefix_sum_congr
      intro m _
      rw [ih a (s + 1) m (by omega), correct (a + (s + 1)) (n - s) (k - m)]

theorem co_reach_pointed_assembly_table_exact (a n k : Nat) :
    coReachPointedAssemblyTable (reachableAssemblyTable RegionAcyclicAssemblyNumber) a n k =
      (RegionCoReachPointedAssemblyNumber a n k : Int) :=
  co_reach_pointed_assembly_table_fuel_exact (reachableAssemblyTable RegionAcyclicAssemblyNumber)
    reachable_assembly_table_exact n a n k (Nat.le_refl n)

theorem co_reach_pointed_assembly_table_nonnegative (a n k : Nat) :
    0 ≤ coReachPointedAssemblyTable (reachableAssemblyTable RegionAcyclicAssemblyNumber) a n k := by
  rw [co_reach_pointed_assembly_table_exact]
  exact Int.natCast_nonneg _

theorem co_reach_pointed_assembly_table_fuel_stable (first second a n k : Nat)
    (left : n ≤ first) (right : n ≤ second) :
    coReachPointedAssemblyTableFuel (reachableAssemblyTable RegionAcyclicAssemblyNumber) first a n k =
      coReachPointedAssemblyTableFuel (reachableAssemblyTable RegionAcyclicAssemblyNumber) second a n k :=
  (co_reach_pointed_assembly_table_fuel_exact (reachableAssemblyTable RegionAcyclicAssemblyNumber)
    reachable_assembly_table_exact first a n k left).trans
    (co_reach_pointed_assembly_table_fuel_exact (reachableAssemblyTable RegionAcyclicAssemblyNumber)
      reachable_assembly_table_exact second a n k right).symm

end ReducibleFlow.Formal

