module
public import PermutationOrbits
public import FiniteLabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def LabelIso.identity (V : Type u) : LabelIso V V where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

def LabelIso.power (permutation : LabelIso V V) : Nat → LabelIso V V
  | 0 => LabelIso.identity V
  | n + 1 => (permutation.power n).trans permutation

theorem label_power_zero_apply (permutation : LabelIso V V) (v : V) :
    (permutation.power 0).forward v = v := rfl

theorem label_power_succ_apply (permutation : LabelIso V V) (n : Nat) (v : V) :
    (permutation.power (n + 1)).forward v = permutation.forward ((permutation.power n).forward v) := rfl

theorem label_power_add_apply (permutation : LabelIso V V) (n m : Nat) (v : V) :
    (permutation.power (n + m)).forward v = (permutation.power n).forward ((permutation.power m).forward v) := by
  induction n with
  | zero => simp only [Nat.zero_add, label_power_zero_apply]
  | succ n ih =>
    rw [Nat.succ_add, label_power_succ_apply, label_power_succ_apply, ih]

theorem label_power_commutes (permutation : LabelIso V V) (n : Nat) (v : V) :
    (permutation.power n).forward (permutation.forward v) =
      permutation.forward ((permutation.power n).forward v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply, label_power_succ_apply, ih]

theorem label_power_in_orbit (permutation : LabelIso V V) (n : Nat) (v : V) :
    SamePermutationOrbit permutation v ((permutation.power n).forward v) := by
  induction n with
  | zero => exact Reach.refl
  | succ n ih => exact Reach.tail ih (Or.inl rfl)

theorem label_power_fixed_point (permutation : LabelIso V V) {v : V}
    (fixed : permutation.forward v = v) (n : Nat) : (permutation.power n).forward v = v := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg permutation.forward ih).trans fixed

end ReducibleFlow.Formal

