module
public import OeisFlatReturnExportTables

@[expose] public section

/-! The bounded rational fixed-point route used by the return export.
For every requested bound K, K+1 updates determine every requested
coefficient. This is an arbitrary-bound theorem, not a numerical check. -/
namespace ReducibleFlow.Formal

def oeisFlatRationalIteration : Nat → RationalSeries
  | 0 => fun _ => 0
  | fuel + 1 => rationalSeriesShift (rationalFlatRight (oeisFlatRationalIteration fuel))

theorem oeis_flat_rational_iteration_prefix (fuel n : Nat) (bounded : n ≤ fuel) :
    oeisFlatRationalIteration fuel n = oeisFlatNativeTau n := by
  induction fuel generalizing n with
  | zero =>
    have same : n = 0 := by omega
    subst n
    exact oeis_native_flat_formal_system.1.symm
  | succ fuel ih =>
    cases n with
    | zero => exact oeis_native_flat_formal_system.1.symm
    | succ n =>
      have equation := congrArg (fun series : RationalSeries => series (n + 1))
        oeis_native_flat_formal_system.2.2
      change oeisFlatNativeTau (n + 1) = rationalFlatRight oeisFlatNativeTau n at equation
      change rationalFlatRight (oeisFlatRationalIteration fuel) n = oeisFlatNativeTau (n + 1)
      rw [equation]
      exact rational_flat_right_prefix n _ _ (fun j lower => ih j (by omega))

theorem oeis_flat_iteration_return_denominator_unit (fuel : Nat) :
    rationalReturnDenominator (oeisFlatRationalIteration fuel) 0 = 1 := by
  have zero : oeisFlatRationalIteration fuel 0 = 0 :=
    (oeis_flat_rational_iteration_prefix fuel 0 (Nat.zero_le fuel)).trans oeis_native_flat_formal_system.1
  simp [rationalReturnDenominator, rationalSeriesProduct, rationalSeriesOne, rational_exp_zero, zero,
    List.finRange_succ, List.finRange_zero]
  decide +kernel

theorem oeis_rational_unit_quotient_prefix (n : Nat)
    (firstDenominator secondDenominator firstNumerator secondNumerator : RationalSeries)
    (denominator : RationalSeriesAgreeThrough n firstDenominator secondDenominator)
    (numerator : RationalSeriesAgreeThrough n firstNumerator secondNumerator) :
    rationalUnitQuotient firstDenominator firstNumerator n =
      rationalUnitQuotient secondDenominator secondNumerator n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa only [rationalUnitQuotient] using numerator 0 (Nat.le_refl 0)
    | succ n =>
      rw [rationalUnitQuotient, rationalUnitQuotient, numerator (n + 1) (Nat.le_refl _)]
      apply congrArg (fun total => secondNumerator (n + 1) - total)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [denominator (i.val + 1) (by omega),
        ih (n - i.val) (by omega) (fun j lower => denominator j (by omega))
          (fun j lower => numerator j (by omega))]

def oeisReturnRationalFormula (tau : RationalSeries) : RationalSeries :=
  fun n => rationalSeriesExp tau n + rationalUnitQuotient
    (rationalReturnDenominator tau) (rationalReturnNumerator tau) n

theorem oeis_return_rational_formula_prefix (n : Nat) (first second : RationalSeries)
    (same : RationalSeriesAgreeThrough n first second) :
    oeisReturnRationalFormula first n = oeisReturnRationalFormula second n := by
  have exps : ∀ j, j ≤ n → rationalSeriesExp first j = rationalSeriesExp second j :=
    fun j lower => rational_exp_prefix j _ _ (fun k smaller => same k (by omega))
  have products : ∀ j, j ≤ n →
      rationalSeriesProduct first (rationalSeriesExp first) j =
        rationalSeriesProduct second (rationalSeriesExp second) j :=
    fun j lower => rational_product_prefix_congr j _ _ _ _
      (fun k smaller => same k (by omega)) (fun k smaller => exps k (by omega))
  have denominators : RationalSeriesAgreeThrough n (rationalReturnDenominator first)
      (rationalReturnDenominator second) := by
    intro j lower
    unfold rationalReturnDenominator
    rw [exps j lower, products j lower]
  have numerators : RationalSeriesAgreeThrough n (rationalReturnNumerator first)
      (rationalReturnNumerator second) := by
    intro j lower
    unfold rationalReturnNumerator
    apply rational_product_prefix_congr j _ _ _ _
    · exact fun k smaller => products k (by omega)
    · intro k smaller
      dsimp only
      rw [exps k (by omega)]
  unfold oeisReturnRationalFormula
  rw [exps n (Nat.le_refl n), oeis_rational_unit_quotient_prefix n _ _ _ _ denominators numerators]

def A400124RationalNativeTable (K : Nat) : List Rat :=
  List.ofFn (fun i : Fin (K + 1) =>
    oeisReturnRationalFormula (oeisFlatRationalIteration (K + 1)) i.val)

def A400560RationalNativeTable (K : Nat) : List Rat :=
  List.ofFn (fun i : Fin (K + 1) => rationalSeriesExp (oeisFlatRationalIteration (K + 1)) i.val)

theorem a400124_rational_native_table_length (K : Nat) :
    (A400124RationalNativeTable K).length = K + 1 := List.length_ofFn

theorem a400560_rational_native_table_length (K : Nat) :
    (A400560RationalNativeTable K).length = K + 1 := List.length_ofFn

theorem a400124_rational_native_table_getter (K n : Nat) (bounded : n ≤ K) :
    (A400124RationalNativeTable K)[n]'(by rw [a400124_rational_native_table_length]; omega) =
      mkRat (A400124EntryNumber n : Int) (Factorial n) := by
  have coefficient := a400124_normalized_export n
  rw [a400124_native_export] at coefficient
  simp only [A400124RationalNativeTable, List.getElem_ofFn]
  exact (oeis_return_rational_formula_prefix n _ _
    (fun j smaller => oeis_flat_rational_iteration_prefix (K + 1) j (by omega))).trans
    coefficient.symm

theorem a400560_rational_native_table_getter (K n : Nat) (bounded : n ≤ K) :
    (A400560RationalNativeTable K)[n]'(by rw [a400560_rational_native_table_length]; omega) =
      mkRat (A400560EntryNumber n : Int) (Factorial n) := by
  simp only [A400560RationalNativeTable, List.getElem_ofFn]
  exact (rational_exp_prefix n _ _
    (fun j smaller => oeis_flat_rational_iteration_prefix (K + 1) j (by omega))).trans
    (by rw [← a400560_native_export]; exact (a400560_normalized_export n).symm)

theorem oeis_factorial_normalized_count (count n : Nat) :
    (Factorial n : Rat) * mkRat (count : Int) (Factorial n) = (count : Rat) := by
  have cast : (Factorial n : Rat) = mkRat (Factorial n : Int) 1 :=
    (mk_rat_integer (Factorial n : Int)).symm
  rw [cast, Rat.mkRat_mul_mkRat, Nat.one_mul]
  simpa only [Nat.mul_one, Rat.intCast_natCast] using
    (Rat.mkRat_mul_left (n := (count : Int)) (d := 1) (factorial_nonzero n)).trans
      (mk_rat_integer (count : Int))

/-- Final factorial multiplication and integer extraction of the bounded
closed-form route. Equality to a natural cardinality proves integrality
before any integer extraction; no rounding assumption is used. -/
def A400124ClosedFormulaNativeTable (K : Nat) : List Nat :=
  List.ofFn (fun i : Fin (K + 1) =>
    ((Factorial i.val : Rat) *
      oeisReturnRationalFormula (oeisFlatRationalIteration (K + 1)) i.val).floor.toNat)

def A400560ClosedFormulaNativeTable (K : Nat) : List Nat :=
  List.ofFn (fun i : Fin (K + 1) =>
    ((Factorial i.val : Rat) * rationalSeriesExp (oeisFlatRationalIteration (K + 1)) i.val).floor.toNat)

theorem a400124_closed_formula_native_table_length (K : Nat) :
    (A400124ClosedFormulaNativeTable K).length = K + 1 := List.length_ofFn

theorem a400560_closed_formula_native_table_length (K : Nat) :
    (A400560ClosedFormulaNativeTable K).length = K + 1 := List.length_ofFn

theorem a400124_closed_formula_native_table_getter (K n : Nat) (bounded : n ≤ K) :
    (A400124ClosedFormulaNativeTable K)[n]'(by rw [a400124_closed_formula_native_table_length]; omega) =
      A400124EntryNumber n := by
  have coefficient := a400124_rational_native_table_getter K n bounded
  simp only [A400124RationalNativeTable, List.getElem_ofFn] at coefficient
  simp only [A400124ClosedFormulaNativeTable, List.getElem_ofFn]
  rw [coefficient, oeis_factorial_normalized_count]
  rw [← Rat.intCast_natCast, Rat.floor_intCast, Int.toNat_natCast]

theorem a400560_closed_formula_native_table_getter (K n : Nat) (bounded : n ≤ K) :
    (A400560ClosedFormulaNativeTable K)[n]'(by rw [a400560_closed_formula_native_table_length]; omega) =
      A400560EntryNumber n := by
  have coefficient := a400560_rational_native_table_getter K n bounded
  simp only [A400560RationalNativeTable, List.getElem_ofFn] at coefficient
  simp only [A400560ClosedFormulaNativeTable, List.getElem_ofFn]
  rw [coefficient, oeis_factorial_normalized_count]
  rw [← Rat.intCast_natCast, Rat.floor_intCast, Int.toNat_natCast]

theorem a400124_two_export_routes_equal (K : Nat) :
    A400124ClosedFormulaNativeTable K = A400124NativeTable K := by
  apply List.ext_getElem
  · rw [a400124_closed_formula_native_table_length, a400124_native_table_length]
  · intro n first second
    have bounded : n ≤ K := by rw [a400124_native_table_length] at second; omega
    rw [a400124_closed_formula_native_table_getter K n bounded,
      a400124_native_table_getter K n bounded]

theorem a400560_two_export_routes_equal (K : Nat) :
    A400560ClosedFormulaNativeTable K = A400560NativeTable K := by
  apply List.ext_getElem
  · rw [a400560_closed_formula_native_table_length, a400560_native_table_length]
  · intro n first second
    have bounded : n ≤ K := by rw [a400560_native_table_length] at second; omega
    rw [a400560_closed_formula_native_table_getter K n bounded,
      a400560_native_table_getter K n bounded]

end ReducibleFlow.Formal

