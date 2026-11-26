module
public import OeisLabeledCfgExports
public import CoReachSinkManuscriptTable
public import RootedExitBoundaries

@[expose] public section

/-! Genuine bounded G2/G3 evaluators using the completed integer cache
for every reachable-assembly and region callback. No graph-count oracle
or assumed callback correctness occurs in these exported evaluators. -/
namespace ReducibleFlow.Formal

def oeisLabeledExitReachable (bound a n k : Nat) : Int :=
  labeledTableCache bound (.reachable a n k)

theorem oeis_labeled_exit_reachable_count (bound a n k : Nat) (positive : 0 < bound)
    (frame : a + n ≤ bound) (column : k ≤ bound) :
    oeisLabeledExitReachable bound a n k = (RegionReachablePoolAssemblyNumber a n k : Int) :=
  labeled_table_cache_exact bound positive (.reachable a n k) ⟨by omega, by omega, column⟩

theorem oeis_labeled_exit_sink_fuel_count (bound fuel a n k : Nat) (positive : 0 < bound)
    (frame : a + n ≤ bound) (column : k ≤ bound) (enough : n ≤ fuel) :
    coReachSinkAssemblyTableFuel (oeisLabeledExitReachable bound) fuel a n k =
      (RegionCoReachSinkAssemblyNumber a n k : Int) := by
  induction fuel generalizing a n k with
  | zero =>
    have empty : n = 0 := by omega
    subst n
    by_cases zero : k = 0
    · subst k
      rw [coReachSinkAssemblyTableFuel, ite_eq_left (show 0 = 0 ∧ 0 = 0 from ⟨rfl, rfl⟩),
        region_co_reach_sink_number_empty]
      rfl
    · rw [coReachSinkAssemblyTableFuel, ite_eq_right (fun same => zero same.2),
        region_co_reach_sink_number_above_size a 0 k (by omega)]
      rfl
  | succ fuel ih =>
    rw [coReachSinkAssemblyTableFuel, oeis_labeled_exit_reachable_count bound a n k positive frame column,
      region_co_reach_sink_assembly_number_recurrence]
    apply congrArg (fun count : Int => (2 ^ n : Nat) * (RegionReachablePoolAssemblyNumber a n k : Int) - count)
    apply int_prefix_sum_congr
    intro s smaller
    apply congrArg (fun count : Int => (Binomial n s : Int) * count)
    apply int_prefix_sum_congr
    intro m smallColumn
    rw [ih a s m (by omega) (by omega) (by omega),
      oeis_labeled_exit_reachable_count bound (a + s) (n - s) (k - m) positive (by omega) (by omega)]

theorem oeis_labeled_exit_pointed_fuel_count (bound fuel a n k : Nat) (positive : 0 < bound)
    (frame : a + n ≤ bound) (column : k ≤ bound) (enough : n ≤ fuel) :
    coReachPointedAssemblyTableFuel (oeisLabeledExitReachable bound) fuel a n k =
      (RegionCoReachPointedAssemblyNumber a n k : Int) := by
  induction fuel generalizing a n k with
  | zero =>
    have empty : n = 0 := by omega
    subst n
    rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [coReachPointedAssemblyTableFuel,
        oeis_labeled_exit_reachable_count bound a (n + 1) k positive frame column,
        region_co_reach_pointed_assembly_number_recurrence]
      apply congrArg (fun count : Int => (RegionReachablePoolAssemblyNumber a (n + 1) k : Int) - count)
      apply int_prefix_sum_congr
      intro s smaller
      apply congrArg (fun count : Int => (Binomial n s : Int) * count)
      apply int_prefix_sum_congr
      intro m smallColumn
      rw [ih a (s + 1) m (by omega) (by omega) (by omega),
        oeis_labeled_exit_reachable_count bound (a + (s + 1)) (n - s) (k - m) positive (by omega) (by omega)]

def oeisLabeledExitG2 (bound n k : Nat) : Int :=
  coReachSinkAssemblyTable (oeisLabeledExitReachable bound) 1 n k

def oeisLabeledExitG3 (bound a n k : Nat) : Int :=
  coReachPointedAssemblyTable (oeisLabeledExitReachable bound) a n k

theorem oeis_labeled_exit_g2_count (bound n k : Nat) (frame : 1 + n ≤ bound) (column : k ≤ bound) :
    oeisLabeledExitG2 bound n k = (RegionCoReachSinkAssemblyNumber 1 n k : Int) :=
  oeis_labeled_exit_sink_fuel_count bound n 1 n k (by omega) frame column (Nat.le_refl _)

theorem oeis_labeled_exit_g3_count (bound a n k : Nat) (positive : 0 < bound)
    (frame : a + n ≤ bound) (column : k ≤ bound) :
    oeisLabeledExitG3 bound a n k = (RegionCoReachPointedAssemblyNumber a n k : Int) :=
  oeis_labeled_exit_pointed_fuel_count bound n a n k positive frame column (Nat.le_refl _)

theorem oeis_labeled_exit_reachable_unwritten_column (bound a n k : Nat) (positive : 0 < bound)
    (frame : a + n ≤ bound) (column : k ≤ bound) (unwritten : n < k) :
    oeisLabeledExitReachable bound a n k = 0 := by
  rw [oeis_labeled_exit_reachable_count bound a n k positive frame column,
    region_reachable_pool_number_above_size a n k unwritten, Int.natCast_zero]

theorem oeis_labeled_exit_g2_unwritten_column (bound n k : Nat) (frame : 1 + n ≤ bound)
    (column : k ≤ bound) (unwritten : n < k) : oeisLabeledExitG2 bound n k = 0 := by
  rw [oeis_labeled_exit_g2_count bound n k frame column,
    region_co_reach_sink_number_above_size 1 n k unwritten, Int.natCast_zero]

theorem oeis_labeled_exit_g3_unwritten_column (bound a n k : Nat) (positive : 0 < bound)
    (frame : a + n ≤ bound) (column : k ≤ bound) (unwritten : n < k) :
    oeisLabeledExitG3 bound a n k = 0 := by
  rw [oeis_labeled_exit_g3_count bound a n k positive frame column,
    region_co_reach_pointed_number_above_size a n k unwritten, Int.natCast_zero]

theorem oeis_labeled_exit_g3_empty_frame (bound a k : Nat) (positive : 0 < bound)
    (frame : a ≤ bound) (column : k ≤ bound) : oeisLabeledExitG3 bound a 0 k = 0 := by
  rw [oeis_labeled_exit_g3_count bound a 0 k positive (by omega) column,
    region_co_reach_pointed_number_empty, Int.natCast_zero]

def oeisLabeledExitR2 (bound : Nat) : Nat → Int
  | 0 => 1
  | 1 => 1
  | n + 2 => labeledTableCache bound (.strong (n + 2)) + IntPrefixSum (n + 1) (fun m =>
      (Binomial n m : Int) * labeledTableCache bound (.strong (m + 1)) *
        IntPrefixSum (n + 2 - (m + 1) + 1) (fun k =>
          oeisLabeledExitG3 bound (m + 1) (n + 2 - (m + 1)) k))

def oeisLabeledExitS2 (bound : Nat) : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => 2 * IntPrefixSum (n + 2) (fun k => oeisLabeledExitG2 bound (n + 1) k)

theorem oeis_labeled_exit_r2_count (bound n : Nat) (positive : 0 < n) (frame : n ≤ bound) :
    oeisLabeledExitR2 bound n = (RootedExitNumber n : Int) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => rw [oeisLabeledExitR2, rooted_exit_number_one]; rfl
    | succ n =>
      rw [oeisLabeledExitR2, labeled_table_cached_strong_count bound (n + 2) (by omega) frame,
        rooted_exit_number_table_formula]
      apply congrArg (fun count : Int => (StrongRootNumber (n + 2) : Int) + count)
      apply int_prefix_sum_congr
      intro m smaller
      rw [labeled_table_cached_strong_count bound (m + 1) (by omega) (by omega)]
      apply congrArg (fun count : Int => (Binomial n m : Int) * (StrongRootNumber (m + 1) : Int) * count)
      apply int_prefix_sum_congr
      intro k column
      exact oeis_labeled_exit_g3_count bound (m + 1) (n + 2 - (m + 1)) k (by omega) (by omega) (by omega)

theorem oeis_labeled_exit_s2_count (bound n : Nat) (positive : 0 < n) (frame : n ≤ bound) :
    oeisLabeledExitS2 bound n = (SourceSinkNumber n : Int) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => rw [oeisLabeledExitS2, source_sink_number_one]; rfl
    | succ n =>
      cases n with
      | zero => rw [oeisLabeledExitS2, source_sink_number_two]; rfl
      | succ n =>
        rw [oeisLabeledExitS2, source_sink_number_co_reach_sum]
        apply congrArg (fun count : Int => 2 * count)
        apply int_prefix_sum_congr
        intro k column
        exact oeis_labeled_exit_g2_count bound (n + 1) k (by omega) (by omega)

end ReducibleFlow.Formal

