module
public import SingleOrbitPartitionNormalization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def ExactPermutationPeriod (permutation : LabelIso V V) (v : V) (period : Nat) : Prop :=
  0 < period ∧ (permutation.power period).forward v = v ∧
    ∀ n, 0 < n → n < period → (permutation.power n).forward v ≠ v

def orbitAssignedReturn {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :
    LabelIso (OrbitAssignedRegion assignment 0) (OrbitAssignedRegion assignment 0) :=
  (permutation.power (length + 1)).restrict (fun v => assignment.val v = 0) (fun v => by
    have position := equivariant_position_power permutation length assignment.val assignment.property.1 (length + 1) v
    have zero : finiteResidue (length + 1) (Nat.zero_lt_succ length) (length + 1) = 0 := Fin.ext (Nat.mod_self _)
    rw [zero, Fin.add_zero] at position
    rw [position])

theorem orbit_assigned_return_power {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor)
    (n : Nat) (v : OrbitAssignedRegion assignment 0) :
    (((orbitAssignedReturn assignment).power n).forward v).val =
      ((permutation.power ((length + 1) * n)).forward v.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply]
    change (permutation.power (length + 1)).forward (((orbitAssignedReturn assignment).power n).forward v).val = _
    rw [ih, Nat.mul_succ, Nat.add_comm ((length + 1) * n) (length + 1)]
    exact (label_power_add_apply permutation (length + 1) ((length + 1) * n) v.val).symm

/-- A return cycle of length gamma occupies one original permutation
cycle of length ell*gamma; the period is exact, not merely a bound. -/
theorem orbit_return_period_lift {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (v : OrbitAssignedRegion assignment 0)
    (period : Nat) (exactReturn : ExactPermutationPeriod (orbitAssignedReturn assignment) v period) :
    ExactPermutationPeriod permutation v.val ((length + 1) * period) := by
  refine ⟨Nat.mul_pos (Nat.zero_lt_succ length) exactReturn.1, ?_, ?_⟩
  · exact (orbit_assigned_return_power assignment period v).symm.trans (congrArg Subtype.val exactReturn.2.1)
  · intro n positive before same
    obtain ⟨q, factor⟩ := equivariant_assignment_period_divides assignment v.val n same
    have qPositive : 0 < q := by
      by_cases zero : q = 0
      · rw [zero, Nat.mul_zero] at factor
        omega
      · omega
    have qBefore : q < period := by
      apply Nat.lt_of_mul_lt_mul_left
      exact factor ▸ before
    have returnSame : ((orbitAssignedReturn assignment).power q).forward v = v := by
      apply Subtype.ext
      rw [orbit_assigned_return_power, ← factor]
      exact same
    exact exactReturn.2.2 q qPositive qBefore returnSame

end ReducibleFlow.Formal

