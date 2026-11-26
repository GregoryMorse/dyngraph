module
public import CyclicOrbitConfigurationCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev OrbitRegionAssignment (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  {position : V → Fin (length + 1) //
    (∀ v, position (permutation.forward v) = position v + 1) ∧ position anchor = 0}

abbrev OrbitAssignedRegion {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length + 1)) :=
  {v : V // assignment.val v = k}

def orbitAssignedStep {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length + 1)) :
    LabelIso (OrbitAssignedRegion assignment k) (OrbitAssignedRegion assignment (k + 1)) where
  forward := fun v => ⟨permutation.forward v.val, by rw [assignment.property.1, v.property]⟩
  backward := fun v => ⟨permutation.backward v.val, by
    have position := assignment.property.1 (permutation.backward v.val)
    rw [permutation.right_inverse, v.property] at position
    grind⟩
  left_inverse := fun v => Subtype.ext (permutation.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (permutation.right_inverse v.val)

noncomputable def orbitAssignedRegionListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length + 1)) :
    FiniteListing (OrbitAssignedRegion assignment k) := subtypeListing vertices _

abbrev EquivariantOrbitRegionFamily (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :=
  {regions : (k : Fin (length + 1)) → PointedRegion (OrbitAssignedRegion assignment k) //
    ∀ k, transportPointedRegion (orbitAssignedStep assignment k)
      (orbitAssignedRegionListing vertices assignment (k + 1)) (regions k) = regions (k + 1)}

def EquivariantOrbitRegionConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  Sigma (fun assignment : OrbitRegionAssignment permutation length anchor =>
    EquivariantOrbitRegionFamily vertices assignment)

theorem equivariant_assignment_anchor_position (permutation : LabelIso V V) (length : Nat) (anchor : V)
    (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length + 1)) :
    assignment.val ((permutation.power k.val).forward anchor) = k := by
  rw [equivariant_position_power _ _ assignment.val assignment.property.1,
    assignment.property.2, Fin.zero_add, finite_residue_of_fin]

theorem equivariant_assignment_partition_injective {permutation : LabelIso V V} {length : Nat} {anchor : V}
    {first second : OrbitRegionAssignment permutation length anchor}
    (samePartition : ∀ a b, first.val a = first.val b ↔ second.val a = second.val b) :
    first = second := by
  apply Subtype.ext
  funext v
  let representative := (permutation.power (first.val v).val).forward anchor
  have firstPosition : first.val representative = first.val v :=
    equivariant_assignment_anchor_position permutation length anchor first (first.val v)
  have secondPosition : second.val representative = first.val v :=
    equivariant_assignment_anchor_position permutation length anchor second (first.val v)
  exact secondPosition.symm.trans ((samePartition representative v).mp firstPosition)

theorem equivariant_assignment_period_divides {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (v : V) (n : Nat)
    (returns : (permutation.power n).forward v = v) : length + 1 ∣ n := by
  have position := equivariant_position_power permutation length assignment.val assignment.property.1 n v
  rw [returns] at position
  have zero : finiteResidue (length + 1) (Nat.zero_lt_succ length) n = 0 := by grind
  exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val zero)

end ReducibleFlow.Formal

