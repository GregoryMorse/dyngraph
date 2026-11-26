module
public import RationalPolynomialComposition
public import OeisFlatReturnFiniteEvaluation

@[expose] public section

/-! The source's stored block update, including its zero-prefix slice,
closed Phi operand and exactly N+1 complete cached composition passes. -/
namespace ReducibleFlow.Formal

def rationalPolynomialShift (bound : Nat) (values : RationalPolynomial) : RationalPolynomial :=
  0 :: values.take bound

theorem rational_polynomial_shift_models (bound : Nat) (values : RationalPolynomial)
    (series : RationalSeries) (model : RationalPolynomialModels bound values series) :
    RationalPolynomialModels bound (rationalPolynomialShift bound values)
      (rationalSeriesShift series) := by
  constructor
  · simp only [rationalPolynomialShift, List.length_cons, List.length_take, model.1]
    rw [Nat.min_eq_left (by omega)]
  · intro n bounded
    cases n with
    | zero => rfl
    | succ n =>
      change (values.take bound).getD n 0 = series n
      rw [← List.getElem_eq_getD (h := by simp only [List.length_take, model.1]; omega),
        List.getElem_take, List.getElem_eq_getD 0]
      exact model.2 n (by omega)

def sesePolynomialPhiTable (bound : Nat) : RationalPolynomial :=
  let fre := A400124ClosedFormulaNativeTable bound
  rationalPolynomialOfSeries bound (fun b =>
    mkRat (fre.getD b 0 : Int) (Factorial b))

theorem sese_polynomial_phi_table_models (bound : Nat) :
    RationalPolynomialModels bound (sesePolynomialPhiTable bound) seseRationalPhi := by
  have stored := rational_polynomial_of_series_models bound (fun b =>
    mkRat ((A400124ClosedFormulaNativeTable bound).getD b 0 : Int) (Factorial b))
  constructor
  · exact stored.1
  · intro n bounded
    unfold sesePolynomialPhiTable
    rw [stored.2 n bounded]
    change mkRat ((A400124ClosedFormulaNativeTable bound).getD n 0 : Int) (Factorial n) = _
    have getter : (A400124ClosedFormulaNativeTable bound).getD n 0 = A400124EntryNumber n :=
      (List.getElem_eq_getD (h := by rw [a400124_closed_formula_native_table_length]; omega) 0).symm.trans
        (a400124_closed_formula_native_table_getter bound n bounded)
    rw [getter,
      ← a400124_native_export, a400124_normalized_export]
    exact (congrFun sese_rational_phi_closed_formula n).symm

def sesePolynomialBlockIteration (bound : Nat) (phi : RationalPolynomial) : Nat → RationalPolynomial
  | 0 => rationalPolynomialZero bound
  | fuel + 1 =>
    let previous := sesePolynomialBlockIteration bound phi fuel
    rationalPolynomialShift bound (rationalPolynomialCompose bound phi previous)

theorem sese_polynomial_block_iteration_models (bound fuel : Nat) (phi : RationalPolynomial)
    (phiModel : RationalPolynomialModels bound phi seseRationalPhi) :
    RationalPolynomialModels bound (sesePolynomialBlockIteration bound phi fuel)
      (seseRationalBoundedBlockIteration bound fuel) := by
  induction fuel with
  | zero => exact rational_polynomial_zero_models bound
  | succ fuel ih =>
    have composed := rational_polynomial_compose_models bound phi
      (sesePolynomialBlockIteration bound phi fuel) seseRationalPhi
      (seseRationalBoundedBlockIteration bound fuel) phiModel ih
      (sese_rational_bounded_iteration_zero bound fuel)
    have shifted := rational_polynomial_shift_models bound _ _ composed
    constructor
    · exact shifted.1
    · intro n bounded
      rw [sesePolynomialBlockIteration]
      rw [shifted.2 n bounded]
      change _ = if n ≤ bound then _ else 0
      rw [ite_eq_left bounded]

def sesePolynomialBlockTable (bound : Nat) : RationalPolynomial :=
  sesePolynomialBlockIteration bound (sesePolynomialPhiTable bound) (bound + 1)

theorem sese_polynomial_block_table_length (bound : Nat) :
    (sesePolynomialBlockTable bound).length = bound + 1 :=
  (sese_polynomial_block_iteration_models bound (bound + 1) _
    (sese_polynomial_phi_table_models bound)).1

theorem sese_polynomial_block_table_count (bound n : Nat) (bounded : n ≤ bound) :
    rationalPolynomialRead (sesePolynomialBlockTable bound) n =
      mkRat (SeseBlockNumber n : Int) (Factorial n) :=
  ((sese_polynomial_block_iteration_models bound (bound + 1) _
    (sese_polynomial_phi_table_models bound)).2 n bounded).trans
      (sese_rational_source_update_count bound n bounded)

theorem sese_polynomial_block_table_zero (bound : Nat) :
    rationalPolynomialRead (sesePolynomialBlockTable bound) 0 = 0 :=
  ((sese_polynomial_block_iteration_models bound (bound + 1) _
    (sese_polynomial_phi_table_models bound)).2 0 (Nat.zero_le bound)).trans
      (sese_rational_bounded_iteration_zero bound (bound + 1))

def sesePolynomialBlockCountTable (bound : Nat) : List Nat :=
  let coefficients := sesePolynomialBlockTable bound
  List.ofFn (fun i : Fin (bound + 1) =>
    ((Factorial i.val : Rat) * rationalPolynomialRead coefficients i.val).floor.toNat)

theorem sese_polynomial_block_integer_extraction (bound n : Nat) (bounded : n ≤ bound) :
    ((Factorial n : Rat) * rationalPolynomialRead (sesePolynomialBlockTable bound) n).floor.toNat =
      SeseBlockNumber n := by
  rw [sese_polynomial_block_table_count bound n bounded, oeis_factorial_normalized_count,
    ← Rat.intCast_natCast, Rat.floor_intCast, Int.toNat_natCast]

theorem sese_polynomial_block_count_table_length (bound : Nat) :
    (sesePolynomialBlockCountTable bound).length = bound + 1 := List.length_ofFn

theorem sese_polynomial_block_count_table_getter (bound n : Nat) (bounded : n ≤ bound) :
    (sesePolynomialBlockCountTable bound)[n]'(by rw [sese_polynomial_block_count_table_length]; omega) =
      SeseBlockNumber n := by
  simp only [sesePolynomialBlockCountTable, List.getElem_ofFn]
  exact sese_polynomial_block_integer_extraction bound n bounded

def sesePolynomialNormalizedBlocks (bound : Nat) : RationalPolynomial :=
  let counts := sesePolynomialBlockCountTable bound
  rationalPolynomialOfSeries bound (fun n => if n = 0 then 0 else
    mkRat (counts.getD n 0 : Int) (Factorial n))

theorem sese_polynomial_normalized_blocks_models (bound : Nat) :
    RationalPolynomialModels bound (sesePolynomialNormalizedBlocks bound) seseNativeRationalBlock := by
  have stored := rational_polynomial_of_series_models bound (fun n => if n = 0 then 0 else
    mkRat ((sesePolynomialBlockCountTable bound).getD n 0 : Int) (Factorial n))
  constructor
  · exact stored.1
  · intro n bounded
    unfold sesePolynomialNormalizedBlocks
    rw [stored.2 n bounded]
    change (if n = 0 then 0 else
      mkRat ((sesePolynomialBlockCountTable bound).getD n 0 : Int) (Factorial n)) = _
    by_cases empty : n = 0
    · subst n
      exact sese_native_rational_block_zero.symm
    · rw [ite_eq_right empty]
      have getter : (sesePolynomialBlockCountTable bound).getD n 0 = SeseBlockNumber n :=
        (List.getElem_eq_getD (h := by rw [sese_polynomial_block_count_table_length]; omega) 0).symm.trans
          (sese_polynomial_block_count_table_getter bound n bounded)
      rw [getter]
      exact (sese_rational_block_whole_count n).symm

def sesePolynomialFlatTable (bound : Nat) : RationalPolynomial :=
  rationalPolynomialOfSeries bound (fun b => if b = 0 then 1 else
    mkRat (A400560Native b : Int) (Factorial b))

theorem sese_polynomial_flat_table_models (bound : Nat) :
    RationalPolynomialModels bound (sesePolynomialFlatTable bound) seseRationalFlat := by
  have stored := rational_polynomial_of_series_models bound (fun b => if b = 0 then 1 else
    mkRat (A400560Native b : Int) (Factorial b))
  constructor
  · exact stored.1
  · intro n bounded
    unfold sesePolynomialFlatTable
    rw [stored.2 n bounded, sese_rational_flat_closed_formula]
    change (if n = 0 then 1 else mkRat (A400560Native n : Int) (Factorial n)) = _
    by_cases empty : n = 0
    · subst n
      exact (rational_exp_zero oeisFlatNativeTau).symm
    · rw [ite_eq_right empty]
      exact a400560_normalized_export n

def sesePolynomialVallTable (bound : Nat) : RationalPolynomial :=
  rationalPolynomialCompose bound (sesePolynomialFlatTable bound) (sesePolynomialNormalizedBlocks bound)

theorem sese_polynomial_vall_table_models (bound : Nat) :
    RationalPolynomialModels bound (sesePolynomialVallTable bound) seseNativeRationalVall := by
  have stored := rational_polynomial_compose_models bound
    (sesePolynomialFlatTable bound) (sesePolynomialNormalizedBlocks bound)
    seseRationalFlat seseNativeRationalBlock (sese_polynomial_flat_table_models bound)
    (sese_polynomial_normalized_blocks_models bound) sese_native_rational_block_zero
  constructor
  · exact stored.1
  · intro n bounded
    unfold sesePolynomialVallTable
    rw [stored.2 n bounded, rational_bounded_compose_coefficient bound n bounded
      _ _ sese_native_rational_block_zero]
    exact (congrFun sese_native_rational_vall_equation n).symm

theorem sese_polynomial_vall_table_length (bound : Nat) :
    (sesePolynomialVallTable bound).length = bound + 1 :=
  (sese_polynomial_vall_table_models bound).1

theorem sese_polynomial_vall_table_count (bound n : Nat) (bounded : n ≤ bound) :
    rationalPolynomialRead (sesePolynomialVallTable bound) n =
      mkRat (EverywhereStrongNumber (n + 1) : Int) (Factorial n) :=
  ((sese_polynomial_vall_table_models bound).2 n bounded).trans (sese_rational_vall_whole_count n)

def sesePolynomialVallCountTable (bound : Nat) : List Nat :=
  let coefficients := sesePolynomialVallTable bound
  List.ofFn (fun i : Fin (bound + 1) =>
    ((Factorial i.val : Rat) * rationalPolynomialRead coefficients i.val).floor.toNat)

theorem sese_polynomial_vall_integer_extraction (bound n : Nat) (bounded : n ≤ bound) :
    ((Factorial n : Rat) * rationalPolynomialRead (sesePolynomialVallTable bound) n).floor.toNat =
      EverywhereStrongNumber (n + 1) := by
  rw [sese_polynomial_vall_table_count bound n bounded, oeis_factorial_normalized_count,
    ← Rat.intCast_natCast, Rat.floor_intCast, Int.toNat_natCast]

theorem sese_polynomial_vall_count_table_length (bound : Nat) :
    (sesePolynomialVallCountTable bound).length = bound + 1 := List.length_ofFn

theorem sese_polynomial_vall_count_table_getter (bound n : Nat) (bounded : n ≤ bound) :
    (sesePolynomialVallCountTable bound)[n]'(by rw [sese_polynomial_vall_count_table_length]; omega) =
      EverywhereStrongNumber (n + 1) := by
  simp only [sesePolynomialVallCountTable, List.getElem_ofFn]
  exact sese_polynomial_vall_integer_extraction bound n bounded

end ReducibleFlow.Formal

