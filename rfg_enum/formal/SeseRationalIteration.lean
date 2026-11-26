module
public import SeseRationalComposition

@[expose] public section

/-! Actual arbitrary-bound composition cutoff and N+1 block updates.
Every power beyond the coefficient size vanishes, so retaining the source's
full 0,...,N power loop loses no coefficient. Stored-vector loop and efficient
production interfaces remain separate from this rational coefficient model. -/
namespace ReducibleFlow.Formal

def rationalBoundedCompose (bound : Nat) (outer inner : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (bound + 1)).map (fun b => outer b.val * rationalSeriesPower inner b.val n)).sum

theorem rational_bounded_compose_coefficient (bound n : Nat) (bounded : n ≤ bound)
    (outer inner : RationalSeries) (zero : inner 0 = 0) :
    rationalBoundedCompose bound outer inner n = rationalSeriesCompose outer inner n := by
  induction bound generalizing n with
  | zero =>
    have same : n = 0 := by omega
    subst n
    rfl
  | succ bound ih =>
    by_cases same : n = bound + 1
    · subst n
      rfl
    · change ((List.finRange (bound + 1 + 1)).map
        (fun b => outer b.val * rationalSeriesPower inner b.val n)).sum = _
      rw [List.finRange_succ_last]
      simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Function.comp_def, Fin.val_castSucc, Fin.val_last]
      rw [rational_power_above_size inner zero n (bound + 1) (by omega), Rat.mul_zero, Rat.add_zero]
      simp only [Rat.add_zero]
      exact ih n (by omega)

def seseRationalBlockIteration : Nat → RationalSeries
  | 0 => fun _ => 0
  | fuel + 1 => rationalSeriesShift (rationalSeriesCompose seseRationalPhi (seseRationalBlockIteration fuel))

theorem sese_rational_iteration_zero (fuel : Nat) : seseRationalBlockIteration fuel 0 = 0 := by
  cases fuel <;> rfl

theorem sese_rational_iteration_prefix (fuel n : Nat) (bounded : n ≤ fuel) :
    seseRationalBlockIteration fuel n = seseNativeRationalBlock n := by
  induction fuel generalizing n with
  | zero =>
    have same : n = 0 := by omega
    subst n
    exact sese_native_rational_block_zero.symm
  | succ fuel ih =>
    cases n with
    | zero => exact sese_native_rational_block_zero.symm
    | succ n =>
      have equation := congrFun sese_native_rational_block_equation (n + 1)
      change seseNativeRationalBlock (n + 1) = rationalSeriesCompose seseRationalPhi seseNativeRationalBlock n at equation
      change rationalSeriesCompose seseRationalPhi (seseRationalBlockIteration fuel) n = _
      rw [equation]
      exact rational_compose_prefix n _ _ _ (fun j smaller => ih j (by omega))

def seseRationalBoundedBlockIteration (bound : Nat) : Nat → RationalSeries
  | 0 => fun _ => 0
  | fuel + 1 => fun n => if n ≤ bound then
      rationalSeriesShift (rationalBoundedCompose bound seseRationalPhi
        (seseRationalBoundedBlockIteration bound fuel)) n else 0

theorem sese_rational_bounded_iteration_zero (bound fuel : Nat) :
    seseRationalBoundedBlockIteration bound fuel 0 = 0 := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [seseRationalBoundedBlockIteration, Nat.zero_le, ite_true, rationalSeriesShift]

theorem sese_rational_bounded_iteration_prefix (bound fuel n : Nat) (bounded : n ≤ bound) :
    seseRationalBoundedBlockIteration bound fuel n = seseRationalBlockIteration fuel n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    cases n with
    | zero => exact sese_rational_bounded_iteration_zero bound (fuel + 1)
    | succ n =>
      rw [seseRationalBoundedBlockIteration]
      dsimp only
      rw [ite_eq_left bounded]
      change rationalBoundedCompose bound seseRationalPhi
        (seseRationalBoundedBlockIteration bound fuel) n =
          rationalSeriesCompose seseRationalPhi (seseRationalBlockIteration fuel) n
      rw [rational_bounded_compose_coefficient bound n (by omega) _ _
        (sese_rational_bounded_iteration_zero bound fuel)]
      exact rational_compose_prefix n _ _ _ (fun j smaller => ih j (by omega))

theorem sese_rational_source_update_count (bound n : Nat) (bounded : n ≤ bound) :
    seseRationalBoundedBlockIteration bound (bound + 1) n =
      mkRat (SeseBlockNumber n : Int) (Factorial n) :=
  (sese_rational_bounded_iteration_prefix bound (bound + 1) n bounded).trans
    ((sese_rational_iteration_prefix (bound + 1) n (by omega)).trans
      (sese_rational_block_whole_count n))

theorem sese_rational_source_vall_count (bound n : Nat) (bounded : n ≤ bound) :
    rationalBoundedCompose bound seseRationalFlat
      (seseRationalBoundedBlockIteration bound (bound + 1)) n =
        mkRat (EverywhereStrongNumber (n + 1) : Int) (Factorial n) := by
  rw [rational_bounded_compose_coefficient bound n bounded _ _
    (sese_rational_bounded_iteration_zero bound (bound + 1))]
  have matching : RationalSeriesAgreeThrough n
      (seseRationalBoundedBlockIteration bound (bound + 1)) seseNativeRationalBlock := by
    intro j smaller
    exact (sese_rational_bounded_iteration_prefix bound (bound + 1) j (by omega)).trans
      (sese_rational_iteration_prefix (bound + 1) j (by omega))
  exact (rational_compose_prefix n _ _ _ matching).trans
    ((congrFun sese_native_rational_vall_equation n).symm.trans (sese_rational_vall_whole_count n))

end ReducibleFlow.Formal

