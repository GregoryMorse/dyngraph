module
public import OrbitCycleProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem label_power_multiple_return (permutation : LabelIso V V) (v : V) (period : Nat)
    (returns : (permutation.power period).forward v = v) (n : Nat) :
    (permutation.power (period * n)).forward v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (label_power_add_apply permutation (period * n) period v).trans ((congrArg _ returns).trans ih)

theorem label_power_mod_return (permutation : LabelIso V V) (v : V) (period n : Nat)
    (returns : (permutation.power period).forward v = v) :
    (permutation.power n).forward v = (permutation.power (n % period)).forward v := by
  have decomposition := Nat.mod_add_div n period
  calc
    _ = (permutation.power (n % period + period * (n / period))).forward v := congrArg (fun k => (permutation.power k).forward v) decomposition.symm
    _ = (permutation.power (n % period)).forward ((permutation.power (period * (n / period))).forward v) := label_power_add_apply _ _ _ _
    _ = _ := congrArg _ (label_power_multiple_return permutation v period returns _)

theorem exact_period_powers_injective (permutation : LabelIso V V) (v : V) (period : Nat)
    (exactPeriod : ExactPermutationPeriod permutation v period) (i j : Fin period)
    (same : (permutation.power i.val).forward v = (permutation.power j.val).forward v) : i = j := by
  have ordered : ∀ a b : Nat, a < b → b < period →
      (permutation.power a).forward v = (permutation.power b).forward v → False := by
    intro a b before bound equal
    have split : b = a + (b - a) := by omega
    have returnPower : (permutation.power (b - a)).forward v = v := by
      apply label_iso_injective (permutation.power a)
      exact (label_power_add_apply permutation a (b - a) v).symm.trans ((congrArg (fun n => (permutation.power n).forward v) split.symm).trans equal.symm)
    exact exactPeriod.2.2 (b - a) (by omega) (by omega) returnPower
  apply Fin.ext
  by_cases less : i.val < j.val
  · exact False.elim (ordered i.val j.val less j.isLt same)
  · by_cases greater : j.val < i.val
    · exact False.elim (ordered j.val i.val greater i.isLt same.symm)
    · omega

theorem exact_period_orbit_coordinate {permutation : LabelIso V V} {v w : V} {period : Nat}
    (exactPeriod : ExactPermutationPeriod permutation v period) (sameOrbit : SamePermutationOrbit permutation v w) :
    ∃ i : Fin period, (permutation.power i.val).forward v = w := by
  obtain ⟨n, power⟩ := permutation_orbit_power_representation permutation v w period exactPeriod.1 exactPeriod.2.1 sameOrbit
  exact ⟨⟨n % period, Nat.mod_lt _ exactPeriod.1⟩,
    (label_power_mod_return permutation v period n exactPeriod.2.1).symm.trans power⟩

end ReducibleFlow.Formal

