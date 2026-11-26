module
public import CyclicAssignmentPartitions
public import CyclicRegionReturnCoordinates
public import PointedRegionTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev AssignmentRegion {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :=
  {v : OrbitCycleVertex length sizes // assignment.val v = k}

theorem finite_residue_of_fin {length : Nat} (k : Fin (length + 1)) :
    finiteResidue (length + 1) (Nat.zero_lt_succ length) k.val = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

def assignmentRegionChart {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :
    LabelIso (AssignmentZeroRegion assignment) (AssignmentRegion assignment k) where
  forward := fun v => ⟨((orbitCyclePermutation length sizes).power k.val).forward v.val, by
    rw [equivariant_position_power _ _ assignment.val assignment.property.1,
      v.property, finite_residue_of_fin, Fin.zero_add]⟩
  backward := fun v => ⟨((orbitCyclePermutation length sizes).power k.val).backward v.val, by
    have position := equivariant_position_power (orbitCyclePermutation length sizes) length assignment.val
      assignment.property.1 k.val (((orbitCyclePermutation length sizes).power k.val).backward v.val)
    rw [LabelIso.right_inverse, v.property, finite_residue_of_fin] at position
    grind⟩
  left_inverse := fun v => Subtype.ext (((orbitCyclePermutation length sizes).power k.val).left_inverse v.val)
  right_inverse := fun v => Subtype.ext (((orbitCyclePermutation length sizes).power k.val).right_inverse v.val)

def assignmentRegionStep {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :
    LabelIso (AssignmentRegion assignment k) (AssignmentRegion assignment (k + 1)) where
  forward := fun v => ⟨(orbitCyclePermutation length sizes).forward v.val, by
    rw [assignment.property.1, v.property]⟩
  backward := fun v => ⟨(orbitCyclePermutation length sizes).backward v.val, by
    have position := assignment.property.1 ((orbitCyclePermutation length sizes).backward v.val)
    rw [LabelIso.right_inverse, v.property] at position
    grind⟩
  left_inverse := fun v => Subtype.ext ((orbitCyclePermutation length sizes).left_inverse v.val)
  right_inverse := fun v => Subtype.ext ((orbitCyclePermutation length sizes).right_inverse v.val)

theorem fin_next_value {length : Nat} (k : Fin (length + 1)) :
    (k + 1).val = (k.val + 1) % (length + 1) :=
  cyclic_permutation_value (length + 1) (Nat.zero_lt_succ length) k

theorem assignment_region_chart_next {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) (beforeLast : k.val < length) :
    (assignmentRegionChart assignment k).trans (assignmentRegionStep assignment k) =
      assignmentRegionChart assignment (k + 1) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  change (orbitCyclePermutation length sizes).forward
    (((orbitCyclePermutation length sizes).power k.val).forward v.val) =
      (((orbitCyclePermutation length sizes).power (k + 1).val).forward v.val)
  rw [fin_next_value, Nat.mod_eq_of_lt (by omega), label_power_succ_apply]

theorem assignment_region_chart_wrap {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) (last : k.val = length) :
    (assignmentRegionChart assignment k).trans (assignmentRegionStep assignment k) =
      (assignmentReturnPermutation assignment).trans (assignmentRegionChart assignment (k + 1)) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  change (orbitCyclePermutation length sizes).forward
    (((orbitCyclePermutation length sizes).power k.val).forward v.val) =
      (((orbitCyclePermutation length sizes).power (k + 1).val).forward
        (((orbitCyclePermutation length sizes).power (length + 1)).forward v.val))
  rw [fin_next_value, last, Nat.mod_self, label_power_zero_apply, label_power_succ_apply]

noncomputable def assignmentRegionListing {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :
    FiniteListing (AssignmentRegion assignment k) := subtypeListing (orbitCycleVertexListing length sizes) _

end ReducibleFlow.Formal

