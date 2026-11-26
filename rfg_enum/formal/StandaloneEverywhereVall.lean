module
public import StandaloneEverywhereFlatCache
public import StandaloneEverywhereBlock

@[expose] public section

/-! Actual count_all_valid_flat_composition: normalize the actual closed
block counts by increasing writes, obtain each Flat coefficient from the
live global cache, accumulate before multiplying the previous power, and
extract cell m-1. The constant b=0 is supplied independently of source F(0). -/
namespace ReducibleFlow.Formal

def standaloneEverywhereVallBlockStep (counts factorials : List Nat)
    (values : RationalPolynomial) (k : Nat) : RationalPolynomial :=
  values.set k (mkRat (counts.getD k 0 : Int) (factorials.getD k 0))

def standaloneEverywhereVallBlockCache (bound : Nat) (counts factorials : List Nat) :
    Nat → RationalPolynomial
  | 0 => rationalPolynomialZero bound
  | steps + 1 => standaloneEverywhereVallBlockStep counts factorials
      (standaloneEverywhereVallBlockCache bound counts factorials steps) (steps + 1)

theorem standalone_everywhere_vall_block_schedule (bound steps : Nat) (counts factorials : List Nat) :
    standaloneEverywhereVallBlockCache bound counts factorials steps =
      (List.range' 1 steps).foldl (standaloneEverywhereVallBlockStep counts factorials)
        (rationalPolynomialZero bound) := by
  rw [List.range'_eq_map_range, List.foldl_map]
  simp only [Nat.add_comm 1]
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneEverywhereVallBlockCache, ih]

theorem standalone_everywhere_vall_block_cache_models (bound steps : Nat)
    (counts factorials : List Nat) :
    RationalPolynomialModels bound (standaloneEverywhereVallBlockCache bound counts factorials steps)
      (fun n => if 0 < n ∧ n ≤ steps then mkRat (counts.getD n 0 : Int) (factorials.getD n 0) else 0) := by
  induction steps with
  | zero =>
    constructor
    · exact (rational_polynomial_zero_models bound).1
    · intro n bounded
      change rationalPolynomialRead (rationalPolynomialZero bound) n = _
      dsimp only
      rw [(rational_polynomial_zero_models bound).2 n bounded, ite_eq_right (by omega)]
  | succ steps ih =>
    constructor
    · exact List.length_set.trans ih.1
    · intro n bounded
      change ((standaloneEverywhereVallBlockCache bound counts factorials steps).set (steps + 1)
        (mkRat (counts.getD (steps + 1) 0 : Int) (factorials.getD (steps + 1) 0))).getD n 0 = _
      rw [← List.getElem_eq_getD (h := by rw [List.length_set, ih.1]; omega), List.getElem_set]
      by_cases same : n = steps + 1
      · subst n
        simp only [ite_true, ite_eq_left (show 0 < steps + 1 ∧ steps + 1 ≤ steps + 1 by omega)]
      · rw [ite_eq_right (Ne.symm same), List.getElem_eq_getD 0]
        change rationalPolynomialRead _ n = _
        rw [ih.2 n bounded]
        have guard : (0 < n ∧ n ≤ steps) ↔ (0 < n ∧ n ≤ steps + 1) := by omega
        simp only [guard]

def standaloneEverywhereVallBlocks (bound : Nat) : RationalPolynomial :=
  standaloneEverywhereVallBlockCache bound (standaloneEverywhereBlockCountTable bound)
    (standaloneEverywhereFactorials bound) bound

theorem standalone_everywhere_vall_blocks_models (bound : Nat) :
    RationalPolynomialModels bound (standaloneEverywhereVallBlocks bound) seseNativeRationalBlock := by
  have cached := standalone_everywhere_vall_block_cache_models bound bound
    (standaloneEverywhereBlockCountTable bound) (standaloneEverywhereFactorials bound)
  constructor
  · exact cached.1
  · intro n bounded
    unfold standaloneEverywhereVallBlocks
    rw [cached.2 n bounded]
    dsimp only
    by_cases empty : n = 0
    · subst n
      rw [ite_eq_right (by omega)]
      exact sese_native_rational_block_zero.symm
    · rw [ite_eq_left (show 0 < n ∧ n ≤ bound by omega),
        standalone_everywhere_block_count_table_getter bound n bounded,
        standalone_everywhere_factorials_getter bound n bounded, a400559_literal_count]
      exact (sese_rational_block_whole_count n).symm

def standaloneEverywhereVallCoefficient (factorials : List Nat) (b : Nat)
    (state : StandaloneEverywhereFlatState) : Rat × StandaloneEverywhereFlatState :=
  if b = 0 then (mkRat 1 (factorials.getD b 0), state) else
    let query := standaloneEverywhereFlatSourceQuery b state
    (mkRat query.1 (factorials.getD b 0), query.2)

theorem standalone_everywhere_vall_coefficient_models (factorials : List Nat) (b : Nat)
    (factorial : factorials.getD b 0 = Factorial b)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    (standaloneEverywhereVallCoefficient factorials b state).1 = seseRationalFlat b ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereVallCoefficient factorials b state).2 := by
  by_cases empty : b = 0
  · subst b
    simp only [standaloneEverywhereVallCoefficient, ite_true]
    rw [factorial, show Factorial 0 = 1 from rfl, mk_rat_integer]
    rw [sese_rational_flat_closed_formula]
    exact ⟨(rational_exp_zero oeisFlatNativeTau).symm, model⟩
  · have query := standalone_everywhere_flat_source_query_models b state model
    rw [standaloneEverywhereFlatExpected, ite_eq_right empty] at query
    simp only [standaloneEverywhereVallCoefficient, empty, ite_false]
    constructor
    · rw [query.1, factorial, sese_rational_flat_closed_formula]
      change mkRat (FlatNumber b : Int) (Factorial b) = _
      rw [← a400560_literal_count, ← a400560_native_export]
      exact a400560_normalized_export b
    · exact query.2

theorem standalone_everywhere_vall_constant_bypasses_flat (factorials : List Nat)
    (state : StandaloneEverywhereFlatState) :
    standaloneEverywhereVallCoefficient factorials 0 state = (mkRat 1 (factorials.getD 0 0), state) := rfl

abbrev StandaloneEverywhereVallState :=
  (RationalPolynomial × RationalPolynomial) × StandaloneEverywhereFlatState

def standaloneEverywhereVallStep (bound : Nat) (blocks : RationalPolynomial) (factorials : List Nat)
    (stored : StandaloneEverywhereVallState) (b : Nat) : StandaloneEverywhereVallState :=
  let coefficient := standaloneEverywhereVallCoefficient factorials b stored.2
  let accumulated := rationalPolynomialCompositionRow bound coefficient.1 stored.1.1 stored.1.2
  let nextPower := rationalPolynomialScatter bound stored.1.1 blocks
  ((nextPower, accumulated), coefficient.2)

def standaloneEverywhereVallCache (bound : Nat) (blocks : RationalPolynomial) (factorials : List Nat)
    (state : StandaloneEverywhereFlatState) : Nat → StandaloneEverywhereVallState
  | 0 => ((rationalPolynomialOne bound, rationalPolynomialZero bound), state)
  | steps + 1 => standaloneEverywhereVallStep bound blocks factorials
      (standaloneEverywhereVallCache bound blocks factorials state steps) steps

theorem standalone_everywhere_vall_cache_schedule (bound steps : Nat)
    (blocks : RationalPolynomial) (factorials : List Nat) (state : StandaloneEverywhereFlatState) :
    standaloneEverywhereVallCache bound blocks factorials state steps =
      (List.range steps).foldl (standaloneEverywhereVallStep bound blocks factorials)
        ((rationalPolynomialOne bound, rationalPolynomialZero bound), state) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneEverywhereVallCache, ih]

theorem standalone_everywhere_vall_cache_models (bound steps : Nat) (bounded : steps ≤ bound + 1)
    (blocks : RationalPolynomial) (blockModel : RationalPolynomialModels bound blocks seseNativeRationalBlock)
    (factorials : List Nat) (factorialModel : ∀ b, b ≤ bound → factorials.getD b 0 = Factorial b)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    RationalPolynomialModels bound (standaloneEverywhereVallCache bound blocks factorials state steps).1.1
        (rationalSeriesPower seseNativeRationalBlock steps) ∧
      RationalPolynomialModels bound (standaloneEverywhereVallCache bound blocks factorials state steps).1.2
        (rationalCompositionPartial steps seseRationalFlat seseNativeRationalBlock) ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereVallCache bound blocks factorials state steps).2 := by
  induction steps with
  | zero => exact ⟨rational_polynomial_one_models bound, rational_polynomial_zero_models bound, model⟩
  | succ steps ih =>
    have prior := ih (by omega)
    have coefficient := standalone_everywhere_vall_coefficient_models factorials steps
      (factorialModel steps (by omega))
      (standaloneEverywhereVallCache bound blocks factorials state steps).2 prior.2.2
    have next := rational_polynomial_scatter_models bound _ blocks _ seseNativeRationalBlock
      prior.1 blockModel sese_native_rational_block_zero
    have accumulated := rational_polynomial_composition_row_models bound
      (standaloneEverywhereVallCoefficient factorials steps
        (standaloneEverywhereVallCache bound blocks factorials state steps).2).1 _ _ _ _ prior.1 prior.2.1
    rw [coefficient.1] at accumulated
    rw [← rational_composition_partial_step] at accumulated
    refine ⟨next, ?_, coefficient.2⟩
    change RationalPolynomialModels bound
      (rationalPolynomialCompositionRow bound
        (standaloneEverywhereVallCoefficient factorials steps
          (standaloneEverywhereVallCache bound blocks factorials state steps).2).1
        (standaloneEverywhereVallCache bound blocks factorials state steps).1.1
        (standaloneEverywhereVallCache bound blocks factorials state steps).1.2) _
    rw [coefficient.1]
    exact accumulated

def standaloneEverywhereVallTable (bound : Nat) (state : StandaloneEverywhereFlatState) :
    RationalPolynomial × StandaloneEverywhereFlatState :=
  let cached := standaloneEverywhereVallCache bound (standaloneEverywhereVallBlocks bound)
    (standaloneEverywhereFactorials bound) state (bound + 1)
  (cached.1.2, cached.2)

theorem standalone_everywhere_vall_table_models (bound : Nat)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    RationalPolynomialModels bound (standaloneEverywhereVallTable bound state).1 seseNativeRationalVall ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereVallTable bound state).2 := by
  have cache := standalone_everywhere_vall_cache_models bound (bound + 1) (Nat.le_refl _)
    (standaloneEverywhereVallBlocks bound) (standalone_everywhere_vall_blocks_models bound)
    (standaloneEverywhereFactorials bound) (standalone_everywhere_factorials_getter bound) state model
  constructor
  · constructor
    · exact cache.2.1.1
    · intro n bounded
      unfold standaloneEverywhereVallTable
      rw [cache.2.1.2 n bounded]
      rw [rational_composition_partial_bound, rational_bounded_compose_coefficient bound n bounded
        _ _ sese_native_rational_block_zero]
      exact (congrFun sese_native_rational_vall_equation n).symm
  · exact cache.2.2

theorem standalone_everywhere_vall_table_count (bound n : Nat) (bounded : n ≤ bound)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    rationalPolynomialRead (standaloneEverywhereVallTable bound state).1 n =
      mkRat (EverywhereStrongNumber (n + 1) : Int) (Factorial n) :=
  ((standalone_everywhere_vall_table_models bound state model).1.2 n bounded).trans
    (sese_rational_vall_whole_count n)

theorem standalone_everywhere_vall_table_complete (bound : Nat)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    (standaloneEverywhereVallTable bound state).1 = sesePolynomialVallTable bound := by
  apply List.ext_getElem
  · exact (standalone_everywhere_vall_table_models bound state model).1.1.trans
      (sese_polynomial_vall_table_length bound).symm
  · intro n first second
    have bounded : n ≤ bound := by rw [sese_polynomial_vall_table_length] at second; omega
    rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0]
    exact (standalone_everywhere_vall_table_count bound n bounded state model).trans
      (sese_polynomial_vall_table_count bound n bounded).symm

def standaloneEverywhereVallQuery (m : Int) (state : StandaloneEverywhereFlatState) :
    Nat × StandaloneEverywhereFlatState :=
  if m ≤ 0 then (1, state) else
    let bound := m.toNat - 1
    let table := standaloneEverywhereVallTable bound state
    let factorials := standaloneEverywhereFactorials bound
    ((rationalPolynomialRead table.1 bound * (factorials.getD bound 0 : Rat)).floor.toNat, table.2)

theorem standalone_everywhere_vall_nonpositive (m : Int) (nonpositive : m ≤ 0)
    (state : StandaloneEverywhereFlatState) :
    standaloneEverywhereVallQuery m state = (1, state) := by
  simp only [standaloneEverywhereVallQuery, nonpositive, ite_true]

theorem standalone_everywhere_vall_query_models (m : Int)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    (standaloneEverywhereVallQuery m state).1 = A400123Native m.toNat ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereVallQuery m state).2 := by
  by_cases nonpositive : m ≤ 0
  · rw [standalone_everywhere_vall_nonpositive m nonpositive state, Int.toNat_eq_zero.mpr nonpositive]
    exact ⟨rfl, model⟩
  · simp only [standaloneEverywhereVallQuery, nonpositive, ite_false]
    constructor
    · rw [standalone_everywhere_vall_table_count (m.toNat - 1) (m.toNat - 1) (Nat.le_refl _) state model,
        standalone_everywhere_factorials_getter (m.toNat - 1) (m.toNat - 1) (Nat.le_refl _),
        Rat.mul_comm, oeis_factorial_normalized_count, ← Rat.intCast_natCast, Rat.floor_intCast,
        Int.toNat_natCast, a400123_native_export]
      have positive : 0 < m.toNat := by omega
      rw [show m.toNat - 1 + 1 = m.toNat by omega, a400123_literal_count]
    · exact (standalone_everywhere_vall_table_models (m.toNat - 1) state model).2

theorem standalone_everywhere_vall_source_query (m : Int) :
    (standaloneEverywhereVallQuery m ([], [], none)).1 = A400123Native m.toNat ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereVallQuery m ([], [], none)).2 :=
  standalone_everywhere_vall_query_models m ([], [], none) standalone_everywhere_flat_empty_models

theorem standalone_everywhere_vall_literal_export (n : Nat) :
    (standaloneEverywhereVallQuery (n : Int) ([], [], none)).1 = A400123EntryNumber n := by
  rw [(standalone_everywhere_vall_source_query (n : Int)).1, Int.toNat_natCast, a400123_native_export]

end ReducibleFlow.Formal

