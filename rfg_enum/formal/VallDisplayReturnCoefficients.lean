module
public import VallDisplayFlatCoefficients

@[expose] public section

/-! The bounded return quotient needed only for the displayed Vall values.
Every entry is checked from the original unit-division recurrence. -/
namespace ReducibleFlow.Formal

def vallDisplayReturnDenominator : IntegerSeries :=
  fun n => 2 * vallDisplayFlat n - exponentialSeriesOne n -
    2 * exponentialSeriesProduct vallDisplayTau vallDisplayFlat n

def vallDisplayReturnNumerator : IntegerSeries :=
  exponentialSeriesProduct (exponentialSeriesProduct vallDisplayTau vallDisplayFlat)
    (fun n => 2 * vallDisplayFlat n - exponentialSeriesOne n)

def vallDisplayReturnQuotient : IntegerSeries :=
  fun n => ([0, 1, 12, 213, 5240, 166585, 6521100, 303883965, 16446668880] : List Int).getD n 0

theorem vall_display_return_arithmetic (n : Fin 8) :
    vallDisplayReturnQuotient (n.val + 1) = vallDisplayReturnNumerator (n.val + 1) -
      ((List.finRange (n.val + 1)).map (fun i => (Binomial (n.val + 1) (i.val + 1) : Int) *
        vallDisplayReturnDenominator (i.val + 1) * vallDisplayReturnQuotient (n.val - i.val))).sum := by
  have checked : ∀ k : Fin 8,
      vallDisplayReturnQuotient (k.val + 1) = vallDisplayReturnNumerator (k.val + 1) -
        ((List.finRange (k.val + 1)).map (fun i => (Binomial (k.val + 1) (i.val + 1) : Int) *
          vallDisplayReturnDenominator (i.val + 1) * vallDisplayReturnQuotient (k.val - i.val))).sum := by
    decide +kernel
  exact checked n

theorem vall_display_return_quotient (n : Nat) (bounded : n ≤ 8) :
    exponentialUnitQuotient vallDisplayReturnDenominator vallDisplayReturnNumerator n =
      vallDisplayReturnQuotient n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => decide +kernel
    | succ n =>
      rw [exponentialUnitQuotient]
      have terms := congrArg List.sum (List.map_congr_left (l := List.finRange (n + 1)) (fun i _ =>
        congrArg (fun value => (Binomial (n + 1) (i.val + 1) : Int) *
          vallDisplayReturnDenominator (i.val + 1) * value)
          (ih (n - i.val) (by omega) (by omega))))
      rw [terms]
      exact (vall_display_return_arithmetic ⟨n, by omega⟩).symm

theorem vall_display_return_original (n : Nat) (bounded : n ≤ 8) :
    returnCoefficientCount n = vallDisplayFlat n + vallDisplayReturnQuotient n := by
  have tau : SeriesAgreeThrough n flatSeriesTau vallDisplayTau :=
    fun j small => (vall_display_flat_original j (by omega)).1
  have flat : SeriesAgreeThrough n flatSeriesCount vallDisplayFlat :=
    fun j small => (vall_display_flat_original j (by omega)).2
  have products : SeriesAgreeThrough n
      (exponentialSeriesProduct flatSeriesTau (exponentialSeriesExp flatSeriesTau))
      (exponentialSeriesProduct vallDisplayTau vallDisplayFlat) := by
    intro j small
    exact exponential_product_prefix_congr j _ _ _ _
      (fun k lower => tau k (by omega)) (fun k lower => flat k (by omega))
  have denominator : SeriesAgreeThrough n (returnSeriesDenominator flatSeriesTau)
      vallDisplayReturnDenominator := by
    intro j small
    unfold returnSeriesDenominator returnSeriesA vallDisplayReturnDenominator
    change 2 * flatSeriesCount j - exponentialSeriesOne j - _ = _
    rw [flat j small, products j small]
  have numerator : SeriesAgreeThrough n (returnSeriesNumerator flatSeriesTau)
      vallDisplayReturnNumerator := by
    intro j small
    unfold returnSeriesNumerator vallDisplayReturnNumerator
    exact exponential_product_prefix_congr j _ _ _ _
      (fun k lower => products k (by omega))
      (fun k lower => congrArg (fun value => 2 * value - exponentialSeriesOne k) (flat k (by omega)))
  unfold returnCoefficientCount
  rw [flat n (Nat.le_refl n), exponential_unit_quotient_prefix n _ _ _ _ denominator numerator,
    vall_display_return_quotient n bounded]

end ReducibleFlow.Formal

