module
public import EquivariantOrbitRegionFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem setoid_relation_ext {first second : Setoid V}
    (same : ∀ a b, first.r a b ↔ second.r a b) : first = second := by
  have relation : first.r = second.r := funext (fun a => funext (fun b => propext (same a b)))
  cases first
  cases second
  cases relation
  rfl

/-- An unlabeled partition whose classes form one orbit of the stated
length: cyclic translates of the anchor class cover all vertices, are
distinct before the return, and return after exactly the stated period. -/
abbrev SingleOrbitPartition (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  {partition : Setoid V //
    (∀ a b, partition.r a b ↔ partition.r (permutation.forward a) (permutation.forward b)) ∧
    (∀ v, ∃ k : Fin (length + 1), partition.r ((permutation.power k.val).forward anchor) v) ∧
    (∀ k j : Fin (length + 1), partition.r ((permutation.power k.val).forward anchor)
      ((permutation.power j.val).forward anchor) → k = j) ∧
    partition.r ((permutation.power (length + 1)).forward anchor) anchor}

noncomputable def singleOrbitPartitionPosition {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (v : V) : Fin (length + 1) :=
  Classical.choose (partition.property.2.1 v)

theorem single_orbit_partition_position_member {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (v : V) :
    partition.val.r ((permutation.power (singleOrbitPartitionPosition partition v).val).forward anchor) v :=
  Classical.choose_spec (partition.property.2.1 v)

theorem single_orbit_partition_position_unique {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (v : V) (k : Fin (length + 1))
    (member : partition.val.r ((permutation.power k.val).forward anchor) v) :
    singleOrbitPartitionPosition partition v = k :=
  (partition.property.2.2.1 k (singleOrbitPartitionPosition partition v)
    (partition.val.trans member (partition.val.symm (single_orbit_partition_position_member partition v)))).symm

theorem single_orbit_partition_position_anchor {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) : singleOrbitPartitionPosition partition anchor = 0 :=
  single_orbit_partition_position_unique partition anchor 0 (partition.val.refl anchor)

theorem single_orbit_partition_position_next {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (v : V) :
    singleOrbitPartitionPosition partition (permutation.forward v) = singleOrbitPartitionPosition partition v + 1 := by
  let k := singleOrbitPartitionPosition partition v
  apply single_orbit_partition_position_unique
  have step := (partition.property.1 _ _).mp (single_orbit_partition_position_member partition v)
  rw [← label_power_succ_apply] at step
  by_cases beforeLast : k.val < length
  · have value : (k + 1).val = k.val + 1 := by rw [fin_next_value, Nat.mod_eq_of_lt (by omega)]
    rw [value]
    exact step
  · have last : k.val = length := by have bound := k.isLt; omega
    have value : (k + 1).val = 0 := by rw [fin_next_value, last, Nat.mod_self]
    rw [value, label_power_zero_apply]
    change partition.val.r anchor (permutation.forward v)
    change partition.val.r ((permutation.power (k.val + 1)).forward anchor) (permutation.forward v) at step
    rw [last] at step
    exact partition.val.trans (partition.val.symm partition.property.2.2.2) step

noncomputable def singleOrbitPartitionAssignment {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) : OrbitRegionAssignment permutation length anchor :=
  ⟨singleOrbitPartitionPosition partition, single_orbit_partition_position_next partition,
    single_orbit_partition_position_anchor partition⟩

theorem single_orbit_partition_position_relation {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (a b : V) :
    partition.val.r a b ↔ singleOrbitPartitionPosition partition a = singleOrbitPartitionPosition partition b := by
  constructor
  · intro same
    apply single_orbit_partition_position_unique
    exact partition.val.trans (single_orbit_partition_position_member partition b) (partition.val.symm same)
  · intro same
    have first := single_orbit_partition_position_member partition a
    have second := single_orbit_partition_position_member partition b
    rw [same] at first
    exact partition.val.trans (partition.val.symm first) second

def assignmentSingleOrbitPartition {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) : SingleOrbitPartition permutation length anchor := by
  let partition : Setoid V := ⟨fun a b => assignment.val a = assignment.val b,
    ⟨fun _ => rfl, fun same => same.symm, fun first second => first.trans second⟩⟩
  refine ⟨partition, ?_, ?_, ?_, ?_⟩
  · intro a b
    change assignment.val a = assignment.val b ↔
      assignment.val (permutation.forward a) = assignment.val (permutation.forward b)
    rw [assignment.property.1, assignment.property.1]
    grind
  · intro v
    exact ⟨assignment.val v, equivariant_assignment_anchor_position permutation length anchor assignment (assignment.val v)⟩
  · intro k j same
    change assignment.val ((permutation.power k.val).forward anchor) =
      assignment.val ((permutation.power j.val).forward anchor) at same
    simpa only [equivariant_assignment_anchor_position] using same
  · change assignment.val ((permutation.power (length + 1)).forward anchor) = assignment.val anchor
    rw [equivariant_position_power _ _ assignment.val assignment.property.1]
    have zero : finiteResidue (length + 1) (Nat.zero_lt_succ length) (length + 1) = 0 := Fin.ext (Nat.mod_self _)
    rw [zero, Fin.add_zero]

theorem single_orbit_assignment_partition_roundtrip {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :
    singleOrbitPartitionAssignment (assignmentSingleOrbitPartition assignment) = assignment := by
  apply Subtype.ext
  funext v
  exact single_orbit_partition_position_unique (assignmentSingleOrbitPartition assignment) v (assignment.val v)
    (equivariant_assignment_anchor_position permutation length anchor assignment (assignment.val v))

theorem single_orbit_partition_assignment_roundtrip {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    assignmentSingleOrbitPartition (singleOrbitPartitionAssignment partition) = partition := by
  apply Subtype.ext
  apply setoid_relation_ext
  intro a b
  exact (single_orbit_partition_position_relation partition a b).symm

noncomputable def singleOrbitPartitionLabels (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    LabelIso (SingleOrbitPartition permutation length anchor) (OrbitRegionAssignment permutation length anchor) where
  forward := singleOrbitPartitionAssignment
  backward := assignmentSingleOrbitPartition
  left_inverse := single_orbit_partition_assignment_roundtrip
  right_inverse := single_orbit_assignment_partition_roundtrip

end ReducibleFlow.Formal

