module
public import PermutationPowers
public import Init.GrindInstances.Ring.Fin

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def cyclicPermutation (size : Nat) (positive : 0 < size) : LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }

theorem cyclic_permutation_value (size : Nat) (positive : 0 < size) (v : Fin size) :
    ((cyclicPermutation size positive).forward v).val = (v.val + 1) % size := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  change (v + 1).val = _
  have one : (1 : Fin size).val = 1 % size := rfl
  rw [Fin.val_add, one]
  exact Nat.add_mod_eq_add_mod_left v.val (Nat.mod_mod 1 size)

theorem cyclic_power_value (size : Nat) (positive : 0 < size) (n : Nat) (v : Fin size) :
    (((cyclicPermutation size positive).power n).forward v).val = (v.val + n) % size := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt v.isLt).symm
  | succ n ih =>
    rw [label_power_succ_apply, cyclic_permutation_value, ih]
    exact (Nat.add_mod_eq_add_mod_right 1 (Nat.mod_mod (v.val + n) size)).trans
      (congrArg (· % size) (Nat.add_assoc v.val n 1))

def finiteResidue (size : Nat) (positive : 0 < size) (n : Nat) : Fin size :=
  ⟨n % size, Nat.mod_lt _ positive⟩

theorem cyclic_power_as_add (size : Nat) (positive : 0 < size) (n : Nat) (v : Fin size) :
    ((cyclicPermutation size positive).power n).forward v = v + finiteResidue size positive n := by
  apply Fin.ext
  rw [cyclic_power_value]
  change (v.val + n) % size = (v.val + n % size) % size
  simp [Nat.add_mod]

theorem cyclic_power_fixed_iff (size : Nat) (positive : 0 < size) (n : Nat) (v : Fin size) :
    ((cyclicPermutation size positive).power n).forward v = v ↔ n % size = 0 := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  rw [cyclic_power_as_add]
  constructor
  · intro same
    have residueZero : finiteResidue size positive n = 0 := by grind
    exact congrArg Fin.val residueZero
  · intro zero
    have residueZero : finiteResidue size positive n = 0 := Fin.ext zero
    rw [residueZero, Fin.add_zero]

theorem cyclic_power_returns (size : Nat) (positive : 0 < size) (v : Fin size) :
    ((cyclicPermutation size positive).power size).forward v = v :=
  (cyclic_power_fixed_iff size positive size v).mpr (Nat.mod_self size)

theorem cyclic_power_no_earlier_return (size : Nat) (positive : 0 < size) (v : Fin size)
    (n : Nat) (nonzero : 0 < n) (before : n < size) :
    ((cyclicPermutation size positive).power n).forward v ≠ v := by
  intro same
  have zero := (cyclic_power_fixed_iff size positive n v).mp same
  rw [Nat.mod_eq_of_lt before] at zero
  omega

theorem cyclic_power_between (size : Nat) (positive : 0 < size) (a b : Fin size) :
    ∃ n, ((cyclicPermutation size positive).power n).forward a = b := by
  refine ⟨size - a.val + b.val, ?_⟩
  apply Fin.ext
  rw [cyclic_power_value]
  have sum : a.val + (size - a.val + b.val) = size + b.val := by omega
  rw [sum]
  simp [Nat.mod_eq_of_lt b.isLt]

theorem cyclic_single_orbit (size : Nat) (positive : 0 < size) (a b : Fin size) :
    SamePermutationOrbit (cyclicPermutation size positive) a b := by
  obtain ⟨n, reaches⟩ := cyclic_power_between size positive a b
  exact reaches ▸ label_power_in_orbit (cyclicPermutation size positive) n a

end ReducibleFlow.Formal

