module
public import OrbitReturnPeriods

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem permutation_orbit_power_representation (permutation : LabelIso V V) (a b : V)
    (period : Nat) (positive : 0 < period) (returns : (permutation.power period).forward a = a)
    (sameOrbit : SamePermutationOrbit permutation a b) :
    ∃ n, (permutation.power n).forward a = b := by
  induction sameOrbit with
  | refl => exact ⟨0, rfl⟩
  | @tail c d before step ih =>
    obtain ⟨n, power⟩ := ih
    rcases step with next | previous
    · exact ⟨n + 1, (label_power_succ_apply permutation n a).trans
        ((congrArg permutation.forward power).trans next.symm)⟩
    · cases n with
      | zero =>
        refine ⟨period - 1, ?_⟩
        apply label_iso_injective permutation
        rw [← label_power_succ_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt positive), returns]
        exact power.trans previous
      | succ n =>
        refine ⟨n, ?_⟩
        apply label_iso_injective permutation
        exact (label_power_succ_apply permutation n a).symm.trans (power.trans previous)

theorem return_orbit_projects {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor)
    (a b : OrbitAssignedRegion assignment 0) (sameOrbit : SamePermutationOrbit (orbitAssignedReturn assignment) a b) :
    SamePermutationOrbit permutation a.val b.val := by
  induction sameOrbit with
  | refl => exact Reach.refl
  | @tail c d before step ih =>
    rcases step with next | previous
    · have values := congrArg Subtype.val next
      change d.val = (permutation.power (length + 1)).forward c.val at values
      exact same_permutation_orbit_trans ih (values ▸ label_power_in_orbit permutation (length + 1) c.val)
    · have values := congrArg Subtype.val previous
      change c.val = (permutation.power (length + 1)).forward d.val at values
      exact same_permutation_orbit_trans ih (same_permutation_orbit_symm
        (values ▸ label_power_in_orbit permutation (length + 1) d.val))

theorem orbit_return_same_orbit_iff {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (a b : OrbitAssignedRegion assignment 0)
    (period : Nat) (exactReturn : ExactPermutationPeriod (orbitAssignedReturn assignment) a period) :
    SamePermutationOrbit permutation a.val b.val ↔ SamePermutationOrbit (orbitAssignedReturn assignment) a b := by
  constructor
  · intro sameOrbit
    have lifted := orbit_return_period_lift assignment a period exactReturn
    obtain ⟨n, power⟩ := permutation_orbit_power_representation permutation a.val b.val
      ((length + 1) * period) lifted.1 lifted.2.1 sameOrbit
    have position := equivariant_position_power permutation length assignment.val assignment.property.1 n a.val
    rw [power, a.property, b.property, Fin.zero_add] at position
    have divides : length + 1 ∣ n := Nat.dvd_of_mod_eq_zero (congrArg Fin.val position.symm)
    obtain ⟨q, factor⟩ := divides
    have returnPower : ((orbitAssignedReturn assignment).power q).forward a = b := by
      apply Subtype.ext
      rw [orbit_assigned_return_power, ← factor]
      exact power
    exact returnPower ▸ label_power_in_orbit (orbitAssignedReturn assignment) q a
  · exact return_orbit_projects assignment a b

def orbitZeroRepresentative {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (v : V) : OrbitAssignedRegion assignment 0 :=
  ⟨(permutation.power (assignment.val v).val).backward v, by
    have position := equivariant_position_power permutation length assignment.val assignment.property.1
      (assignment.val v).val ((permutation.power (assignment.val v).val).backward v)
    rw [LabelIso.right_inverse, finite_residue_of_fin] at position
    grind⟩

theorem orbit_zero_representative_same_orbit {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (v : V) :
    SamePermutationOrbit permutation (orbitZeroRepresentative assignment v).val v := by
  have same := label_power_in_orbit permutation (assignment.val v).val (orbitZeroRepresentative assignment v).val
  simpa only [orbitZeroRepresentative, LabelIso.right_inverse] using same

/-- Restricting a single block orbit does not merge or split occupied
permutation cycles: their orbit classes are in explicit bijection. -/
def orbitReturnCycleLabels {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor)
    (periods : ∀ v : OrbitAssignedRegion assignment 0, ∃ n, ExactPermutationPeriod (orbitAssignedReturn assignment) v n) :
    LabelIso (PermutationOrbit (orbitAssignedReturn assignment)) (PermutationOrbit permutation) where
  forward := Quotient.lift (fun v => permutationOrbitOf permutation v.val)
    (fun a b same => Quotient.sound (return_orbit_projects assignment a b same))
  backward := Quotient.lift (fun v => permutationOrbitOf (orbitAssignedReturn assignment) (orbitZeroRepresentative assignment v)) (by
    intro a b same
    obtain ⟨period, exactReturn⟩ := periods (orbitZeroRepresentative assignment a)
    apply Quotient.sound
    apply (orbit_return_same_orbit_iff assignment _ _ period exactReturn).mp
    exact same_permutation_orbit_trans (orbit_zero_representative_same_orbit assignment a)
      (same_permutation_orbit_trans same (same_permutation_orbit_symm (orbit_zero_representative_same_orbit assignment b))))
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      obtain ⟨period, exactReturn⟩ := periods (orbitZeroRepresentative assignment v.val)
      exact (orbit_return_same_orbit_iff assignment _ _ period exactReturn).mp
        (orbit_zero_representative_same_orbit assignment v.val)
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact Quotient.sound (orbit_zero_representative_same_orbit assignment v)

end ReducibleFlow.Formal

