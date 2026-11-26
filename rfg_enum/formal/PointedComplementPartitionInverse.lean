module
public import PointedComplementQuotientLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_partition_map_owner_ext {first second : RootedPartitionMap V}
    (owners : first.owner = second.owner) : first = second := by
  cases first
  cases second
  cases owners
  rfl

noncomputable def complementRootedMapPointedPartition (h : V)
    (partition : RootedPartitionMap (RootComplement h)) : PointedPartition V h := by
  classical
  let owner : V → V := fun v => if different : v ≠ h then (partition.owner ⟨v, different⟩).val else h
  refine ⟨owner, ?_, ?_, ?_⟩
  · exact dif_neg (fun different => different rfl)
  · intro v different
    change (if different : v ≠ h then (partition.owner ⟨v, different⟩).val else h) ≠ h
    rw [dif_pos different]
    exact (partition.owner ⟨v, different⟩).property
  · intro v
    by_cases different : v ≠ h
    · have ownedDifferent := (partition.owner ⟨v, different⟩).property
      change owner (owner v) = owner v
      simp only [owner, dif_pos different, dif_pos ownedDifferent]
      exact congrArg Subtype.val (partition.idempotent ⟨v, different⟩)
    · have same : v = h := Classical.byContradiction different
      subst v
      simp only [owner, dif_neg (show ¬ h ≠ h from fun different => different rfl)]

theorem complement_rooted_map_pointed_inverse {h : V}
    (partition : RootedPartitionMap (RootComplement h)) :
    pointedComplementRootedMap (complementRootedMapPointedPartition h partition) = partition := by
  classical
  apply rooted_partition_map_owner_ext
  funext v
  apply Subtype.ext
  exact dif_pos v.property

theorem pointed_complement_rooted_map_inverse {h : V} (partition : PointedPartition V h) :
    complementRootedMapPointedPartition h (pointedComplementRootedMap partition) = partition := by
  classical
  apply pointed_partition_ext
  funext v
  change (if different : v ≠ h then partition.owner v else h) = partition.owner v
  by_cases different : v ≠ h
  · exact dif_pos different
  · have same : v = h := Classical.byContradiction different
    subst v
    exact (dif_neg (fun different => different rfl)).trans partition.root.symm

noncomputable def pointedComplementRootedMapLabels (h : V) :
    LabelIso (PointedPartition V h) (RootedPartitionMap (RootComplement h)) where
  forward := pointedComplementRootedMap
  backward := complementRootedMapPointedPartition h
  left_inverse := pointed_complement_rooted_map_inverse
  right_inverse := complement_rooted_map_pointed_inverse

noncomputable def pointedComplementRootChoiceLabels (h : V) :
    LabelIso (PointedPartition V h) (UnrootedRootedChoices (RootComplement h)) :=
  (pointedComplementRootedMapLabels h).trans (unrootedRootedMapLabels (RootComplement h))

end ReducibleFlow.Formal

