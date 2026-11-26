module
public import CyclicOrbitAssignments

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem cyclic_assignment_anchor_position {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :
    assignment.val (((orbitCyclePermutation length sizes).power k.val).forward
      (orbitCycleOrigin length sizes 0)) = k := by
  rw [equivariant_position_power _ _ assignment.val assignment.property.1, assignment.property.2, Fin.zero_add]
  exact Fin.ext (Nat.mod_eq_of_lt k.isLt)

def cyclicAssignmentPartition {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) : Setoid (OrbitCycleVertex length sizes) where
  r := fun a b => assignment.val a = assignment.val b
  iseqv := ⟨fun _ => rfl, fun same => same.symm, fun first second => first.trans second⟩

/-- The anchor fixes the labeling of an actual region partition. Equal
unlabeled partitions cannot conceal an extra simultaneous phase rotation. -/
theorem cyclic_assignment_partition_injective {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    {first second : CyclicOrbitAssignment length sizes}
    (samePartition : ∀ a b, first.val a = first.val b ↔ second.val a = second.val b) :
    first = second := by
  apply Subtype.ext
  funext v
  let anchor := ((orbitCyclePermutation length sizes).power (first.val v).val).forward
    (orbitCycleOrigin length sizes 0)
  have firstAnchor : first.val anchor = first.val v := cyclic_assignment_anchor_position first (first.val v)
  have secondAnchor : second.val anchor = first.val v := cyclic_assignment_anchor_position second (first.val v)
  exact secondAnchor.symm.trans ((samePartition anchor v).mp firstAnchor)

theorem cyclic_assignment_partitions_equal_iff {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (first second : CyclicOrbitAssignment length sizes) :
    cyclicAssignmentPartition first = cyclicAssignmentPartition second ↔ first = second := by
  constructor
  · intro same
    apply cyclic_assignment_partition_injective
    intro a b
    have relation := congrArg (fun partition : Setoid (OrbitCycleVertex length sizes) => partition.r a b) same
    exact Iff.of_eq relation
  · intro same
    exact congrArg cyclicAssignmentPartition same

theorem cyclic_assignment_region_nonempty {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :
    ∃ v, assignment.val v = k :=
  ⟨_, cyclic_assignment_anchor_position assignment k⟩

end ReducibleFlow.Formal

