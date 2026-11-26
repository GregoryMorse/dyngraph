module
public import OeisVallEntryExports
public import ExponentialAssemblyBridge

@[expose] public section

/-! Kernel arithmetic for the explicitly displayed manuscript coefficients.
These finite controls identify the already proved all-order series; they
are never used in place of the whole graph/count/native evaluator bridge. -/
namespace ReducibleFlow.Formal

def vallDisplayTau : IntegerSeries :=
  fun n => ([0, 1, 6, 78, 1600, 45020, 1612644, 70213584, 3600630800, 212574958668] : List Int).getD n 0

def vallDisplayFlat : IntegerSeries :=
  fun n => ([1, 1, 7, 97, 2057, 59081, 2146195, 94400349, 4878534673, 289774878445] : List Int).getD n 0

theorem vall_display_flat_arithmetic (n : Fin 9) :
    vallDisplayTau (n.val + 1) = (n.val + 1 : Nat) * exponentialSeriesProduct
      (fun j => 2 * vallDisplayFlat j - exponentialSeriesOne j)
      (fun j => 2 * vallDisplayFlat j - exponentialSeriesOne j - vallDisplayTau j) n.val ∧
    vallDisplayFlat (n.val + 1) = ((List.finRange (n.val + 1)).map (fun i =>
      (Binomial n.val i.val : Int) * vallDisplayTau (i.val + 1) * vallDisplayFlat (n.val - i.val))).sum := by
  have checked : ∀ k : Fin 9,
      vallDisplayTau (k.val + 1) = (k.val + 1 : Nat) * exponentialSeriesProduct
        (fun j => 2 * vallDisplayFlat j - exponentialSeriesOne j)
        (fun j => 2 * vallDisplayFlat j - exponentialSeriesOne j - vallDisplayTau j) k.val ∧
      vallDisplayFlat (k.val + 1) = ((List.finRange (k.val + 1)).map (fun i =>
        (Binomial k.val i.val : Int) * vallDisplayTau (i.val + 1) * vallDisplayFlat (k.val - i.val))).sum := by
    decide +kernel
  exact checked n

theorem vall_display_flat_original (n : Nat) (bounded : n ≤ 9) :
    flatSeriesTau n = vallDisplayTau n ∧ flatSeriesCount n = vallDisplayFlat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨flat_series_tau_zero, flat_series_count_zero⟩
    | succ n =>
      have smaller : n < 9 := by omega
      have controls := vall_display_flat_arithmetic ⟨n, smaller⟩
      have priorTau : SeriesAgreeThrough n flatSeriesTau vallDisplayTau :=
        fun j small => (ih j (by omega) (by omega)).1
      have priorFlat : SeriesAgreeThrough n flatSeriesCount vallDisplayFlat :=
        fun j small => (ih j (by omega) (by omega)).2
      have product := exponential_product_prefix_congr n
        (fun j => 2 * exponentialSeriesExp flatSeriesTau j - exponentialSeriesOne j)
        (fun j => 2 * exponentialSeriesExp flatSeriesTau j - exponentialSeriesOne j - flatSeriesTau j)
        (fun j => 2 * vallDisplayFlat j - exponentialSeriesOne j)
        (fun j => 2 * vallDisplayFlat j - exponentialSeriesOne j - vallDisplayTau j)
        (fun j small => congrArg (fun value => 2 * value - exponentialSeriesOne j) (priorFlat j small))
        (fun j small => by
          change 2 * flatSeriesCount j - exponentialSeriesOne j - flatSeriesTau j = _
          rw [priorFlat j small, priorTau j small])
      have tau : flatSeriesTau (n + 1) = vallDisplayTau (n + 1) :=
        (flat_series_tau_equation n).trans
          ((congrArg (fun value : Int => (n + 1 : Nat) * value) product).trans controls.1.symm)
      refine ⟨tau, ?_⟩
      have tauThrough : SeriesAgreeThrough (n + 1) flatSeriesTau vallDisplayTau := by
        intro j small
        by_cases last : j = n + 1
        · subst j
          exact tau
        · exact priorTau j (by omega)
      change exponentialSeriesExp flatSeriesTau (n + 1) = _
      rw [exponential_series_exp_recurrence]
      have terms := congrArg List.sum (List.map_congr_left (l := List.finRange (n + 1)) (fun i _ => by
        change (Binomial n i.val : Int) * flatSeriesTau (i.val + 1) * flatSeriesCount (n - i.val) =
          (Binomial n i.val : Int) * vallDisplayTau (i.val + 1) * vallDisplayFlat (n - i.val)
        rw [tauThrough (i.val + 1) (by omega), priorFlat (n - i.val) (by omega)]))
      exact terms.trans controls.2.symm

end ReducibleFlow.Formal

