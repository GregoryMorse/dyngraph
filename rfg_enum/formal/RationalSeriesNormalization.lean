module
public import ExponentialFactorials
public import Init.Data.Rat.Lemmas

@[expose] public section

namespace ReducibleFlow.Formal

abbrev RationalSeries := Nat → Rat

def rationalSeriesProduct (first second : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (n + 1)).map (fun i => first i.val * second (n - i.val))).sum

def rationalSeriesOne : RationalSeries := fun n => if n = 0 then 1 else 0

def rationalSeriesShift (series : RationalSeries) : RationalSeries
  | 0 => 0
  | n + 1 => series n

def rationalSeriesDerivative (series : RationalSeries) : RationalSeries :=
  fun n => (n + 1 : Nat) * series (n + 1)

def normalizeExponentialSeries (series : IntegerSeries) : RationalSeries :=
  fun n => mkRat (series n) (Factorial n)

theorem mk_rat_integer (value : Int) : mkRat value 1 = (value : Rat) :=
  Rat.mkRat_self (value : Rat)

theorem mk_rat_common_den_add (first second : Int) (den : Nat) (nonzero : den ≠ 0) :
    mkRat (first + second) den = mkRat first den + mkRat second den := by
  rw [Rat.mkRat_add_mkRat first second nonzero nonzero, ← Int.add_mul]
  exact (Rat.mkRat_mul_right (n := first + second) (d := den) nonzero).symm

theorem sum_mk_rat_common_den {A : Type} (labels : List A) (weight : A → Int)
    (den : Nat) (nonzero : den ≠ 0) :
    mkRat (labels.map weight).sum den = (labels.map (fun a => mkRat (weight a) den)).sum := by
  induction labels with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.zero_mkRat]
  | cons a labels ih =>
    simp only [List.map_cons, List.sum_cons, mk_rat_common_den_add _ _ den nonzero, ih]

theorem normalized_series_add (first second : IntegerSeries) :
    normalizeExponentialSeries (fun n => first n + second n) =
      fun n => normalizeExponentialSeries first n + normalizeExponentialSeries second n :=
  funext (fun n => mk_rat_common_den_add _ _ _ (factorial_nonzero n))

theorem normalized_series_neg (series : IntegerSeries) :
    normalizeExponentialSeries (fun n => -series n) = fun n => -normalizeExponentialSeries series n :=
  funext (fun n => (Rat.neg_mkRat _ _).symm)

theorem normalized_series_subtract (first second : IntegerSeries) :
    normalizeExponentialSeries (fun n => first n - second n) =
      fun n => normalizeExponentialSeries first n - normalizeExponentialSeries second n := by
  simp only [Int.sub_eq_add_neg, Rat.sub_eq_add_neg, normalized_series_add, normalized_series_neg]

theorem normalized_series_scale (factor : Int) (series : IntegerSeries) :
    normalizeExponentialSeries (fun n => factor * series n) =
      fun n => (factor : Rat) * normalizeExponentialSeries series n := by
  funext n
  unfold normalizeExponentialSeries
  rw [← mk_rat_integer factor, Rat.mkRat_mul_mkRat]
  simp only [Nat.one_mul]

theorem normalized_series_one : normalizeExponentialSeries exponentialSeriesOne = rationalSeriesOne := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [normalizeExponentialSeries, exponentialSeriesOne, rationalSeriesOne]

theorem normalized_series_shift (series : IntegerSeries) :
    normalizeExponentialSeries (seriesShift series) = rationalSeriesShift (normalizeExponentialSeries series) := by
  funext n
  cases n with
  | zero => simp [normalizeExponentialSeries, seriesShift, rationalSeriesShift]
  | succ n =>
    change mkRat ((n + 1 : Nat) * series n) ((n + 1) * Factorial n) = mkRat (series n) (Factorial n)
    exact Rat.mkRat_mul_left (by omega)

theorem normalized_series_derivative (series : IntegerSeries) :
    normalizeExponentialSeries (seriesDerivative series) =
      rationalSeriesDerivative (normalizeExponentialSeries series) := by
  funext n
  change mkRat (series (n + 1)) (Factorial n) =
    (n + 1 : Nat) * mkRat (series (n + 1)) (Factorial (n + 1))
  have cast : ((n + 1 : Nat) : Rat) = mkRat (n + 1 : Nat) 1 :=
    (mk_rat_integer (n + 1 : Nat)).symm
  rw [cast, Rat.mkRat_mul_mkRat, Nat.one_mul, Factorial]
  exact (Rat.mkRat_mul_left (by omega)).symm

theorem normalized_binomial_product (n i : Nat) (bounded : i ≤ n) (first second : Int) :
    mkRat ((Binomial n i : Int) * first * second) (Factorial n) =
      mkRat first (Factorial i) * mkRat second (Factorial (n - i)) := by
  rw [Rat.mkRat_mul_mkRat]
  apply (Rat.mkRat_eq_iff (factorial_nonzero n)
    (Nat.mul_ne_zero (factorial_nonzero i) (factorial_nonzero (n - i)))).mpr
  have factors := congrArg (fun value : Nat => (value : Int)) (binomial_factorial_identity n i bounded)
  simp only [Int.natCast_mul] at factors ⊢
  calc
    (Binomial n i : Int) * first * second * ((Factorial i : Int) * (Factorial (n - i) : Int)) =
        (first * second) * ((Binomial n i : Int) * (Factorial i : Int) * (Factorial (n - i) : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (first * second) * (Factorial n : Int) := by rw [factors]

/-- The factorial-scaled integer product really is the ordinary Cauchy
product after division by n!, including every finite coefficient. -/
theorem normalized_series_product (first second : IntegerSeries) :
    normalizeExponentialSeries (exponentialSeriesProduct first second) =
      rationalSeriesProduct (normalizeExponentialSeries first) (normalizeExponentialSeries second) := by
  funext n
  unfold normalizeExponentialSeries exponentialSeriesProduct rationalSeriesProduct
  rw [sum_mk_rat_common_den _ _ _ (factorial_nonzero n)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact normalized_binomial_product n i.val (by omega) _ _

theorem rational_reciprocal_nat_cancel (n : Nat) (positive : 0 < n) :
    mkRat 1 n * (n : Rat) = 1 := by
  have cast : (n : Rat) = mkRat (n : Int) 1 := (mk_rat_integer (n : Int)).symm
  rw [cast, Rat.mkRat_mul_mkRat, Int.one_mul, Nat.mul_one]
  have same := Rat.mkRat_mul_left (n := (1 : Int)) (d := 1) (Nat.ne_of_gt positive)
  simpa only [Int.mul_one, Nat.mul_one, mk_rat_integer, Rat.intCast_one] using same

end ReducibleFlow.Formal

