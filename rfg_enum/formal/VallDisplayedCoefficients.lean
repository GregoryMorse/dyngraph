module
public import VallDisplayBellArithmetic

@[expose] public section

/-! All ten displayed coefficients of the original manuscript graph family.
They follow from its already proved entire block/composition system and
kernel-checked arithmetic, without changing the all-orders evaluator. -/
namespace ReducibleFlow.Formal

theorem vall_display_bell_original (n k : Nat) (row : n ≤ 9) (column : k ≤ 9) :
    integerBellTable vallDisplayBlocks n k = vallDisplayBell n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      have boundary := vall_display_bell_boundaries.1 ⟨k, by omega⟩
      cases k with
      | zero =>
        rw [integerBellTable]
        exact boundary.symm
      | succ k =>
        rw [integerBellTable]
        simpa only [Nat.succ_ne_zero, ite_false] using boundary.symm
    | succ n =>
      cases k with
      | zero =>
        rw [integerBellTable]
        have boundary := vall_display_bell_boundaries.2 ⟨n + 1, by omega⟩
        simpa only [Nat.succ_ne_zero, ite_false] using boundary.symm
      | succ k =>
        rw [integerBellTable]
        have terms := congrArg List.sum (List.map_congr_left (l := List.finRange (n + 1)) (fun i _ =>
          congrArg (fun value => (Binomial n i.val : Int) * vallDisplayBlocks (i.val + 1) * value)
            (ih (n - i.val) (by omega) k (by omega) (by omega))))
        exact terms.trans (vall_display_bell_arithmetic ⟨n, by omega⟩ ⟨k, by omega⟩).symm

theorem vall_display_block_original (n : Nat) (bounded : n ≤ 9) :
    seseNativeBlockSeries n = vallDisplayBlocks n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact congrFun sese_native_block_series_equation 0
    | succ n =>
      have equation := congrFun sese_native_block_series_equation (n + 1)
      change seseNativeBlockSeries (n + 1) = (n + 1 : Nat) *
        exponentialSeriesCompose returnCoefficientCount seseNativeBlockSeries n at equation
      have same : SeriesAgreeThrough n seseNativeBlockSeries vallDisplayBlocks :=
        fun j small => ih j (by omega) (by omega)
      have terms : exponentialSeriesCompose returnCoefficientCount seseNativeBlockSeries n =
          ((List.finRange (n + 1)).map (fun b => vallDisplayBell n b.val *
            (vallDisplayFlat b.val + vallDisplayReturnQuotient b.val))).sum := by
        unfold exponentialSeriesCompose
        apply congrArg List.sum
        apply List.map_congr_left
        intro b _
        rw [integer_bell_table_prefix n b.val _ _ same,
          vall_display_bell_original n b.val (by omega) (by omega),
          vall_display_return_original b.val (by omega)]
      rw [terms] at equation
      exact equation.trans (vall_display_block_arithmetic ⟨n, by omega⟩).symm

theorem vall_display_vall_original (n : Nat) (bounded : n ≤ 9) :
    seseNativeVallRootedSeries n = vallDisplayRootedValues n := by
  have same : SeriesAgreeThrough n seseNativeBlockSeries vallDisplayBlocks :=
    fun j small => vall_display_block_original j (by omega)
  unfold seseNativeVallRootedSeries exponentialSeriesCompose
  have terms := congrArg List.sum (List.map_congr_left (l := List.finRange (n + 1)) (fun b _ => by
    change integerBellTable seseNativeBlockSeries n b.val * flatSeriesCount b.val =
      vallDisplayBell n b.val * vallDisplayFlat b.val
    rw [integer_bell_table_prefix n b.val _ _ same,
      vall_display_bell_original n b.val bounded (by omega),
      (vall_display_flat_original b.val (by omega)).2]))
  exact terms.trans (vall_display_composition_arithmetic ⟨n, by omega⟩).symm

theorem vall_display_source_count (n : Nat) (bounded : n ≤ 9) :
    EverywhereStrongNumber (n + 1) = (vallDisplayRootedValues n).toNat := by
  have cast := (sese_native_vall_whole_count n).symm.trans (vall_display_vall_original n bounded)
  simpa only [Int.toNat_natCast] using congrArg Int.toNat cast

theorem vall_manuscript_displayed_coefficients :
    List.ofFn (fun i : Fin 10 => EverywhereStrongNumber (i.val + 1)) =
      [1, 1, 11, 262, 9789, 500916, 32615491, 2580756032, 240495307065, 25800274705420] := by
  have values : (fun i : Fin 10 => EverywhereStrongNumber (i.val + 1)) =
      (fun i : Fin 10 => (vallDisplayRootedValues i.val).toNat) :=
    funext (fun i => vall_display_source_count i.val (by omega))
  rw [values]
  decide +kernel

end ReducibleFlow.Formal

