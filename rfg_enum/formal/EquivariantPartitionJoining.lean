module
public import EquivariantSaturatedPartitions
public import UnrootedPartitionTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w} {V : Type u} {W : Type w}

def disjointSumPartitionRelation (left : Setoid A) (right : Setoid B) : Sum A B → Sum A B → Prop
  | .inl a, .inl b => left.r a b
  | .inr a, .inr b => right.r a b
  | _, _ => False

def disjointSumSetPartition (left : Setoid A) (right : Setoid B) : Setoid (Sum A B) where
  r := disjointSumPartitionRelation left right
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      cases a with
      | inl a => exact left.refl a
      | inr a => exact right.refl a
    · intro a b same
      cases a <;> cases b <;> first
        | exact left.symm same
        | exact right.symm same
        | exact False.elim same
    · intro a b c first second
      cases a <;> cases b <;> cases c <;> first
        | exact left.trans first second
        | exact right.trans first second
        | exact False.elim first
        | exact False.elim second

def disjointSumEquivariantPartition (leftPermutation : LabelIso A A) (rightPermutation : LabelIso B B)
    (left : EquivariantSetPartition leftPermutation) (right : EquivariantSetPartition rightPermutation) :
    EquivariantSetPartition (leftPermutation.sum rightPermutation) :=
  ⟨disjointSumSetPartition left.val right.val, by
    intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact left.property a b
      | inr b => exact Iff.rfl
    | inr a =>
      cases b with
      | inl b => exact Iff.rfl
      | inr b => exact right.property a b⟩

def relabelEquivariantSetPartition (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) : EquivariantSetPartition second :=
  ⟨relabelSetoid labels partition.val,
    transported_permutation_invariant labels first second commutes partition.property⟩

noncomputable def joinEquivariantPartitions (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    EquivariantSetPartition permutation :=
  relabelEquivariantSetPartition (predicateLabelIso selected.val).symm
    ((invariantSubsetPermutation permutation selected).sum
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) permutation
    (conjugate_backward_commutes (predicateLabelIso selected.val) permutation _
      (invariant_subset_split_commutes permutation selected))
    (disjointSumEquivariantPartition _ _ left right)

theorem joined_equivariant_partition_selected_relation (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (a b : {v // selected.val v}) :
    (joinEquivariantPartitions permutation selected left right).val.r a.val b.val ↔ left.val.r a b := by
  classical
  change disjointSumPartitionRelation left.val right.val (predicateSplit selected.val a.val)
    (predicateSplit selected.val b.val) ↔ left.val.r a b
  unfold predicateSplit
  rw [dif_pos a.property, dif_pos b.property]
  rfl

theorem joined_equivariant_partition_complement_relation (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (a b : {v // ¬ selected.val v}) :
    (joinEquivariantPartitions permutation selected left right).val.r a.val b.val ↔ right.val.r a b := by
  classical
  change disjointSumPartitionRelation left.val right.val (predicateSplit selected.val a.val)
    (predicateSplit selected.val b.val) ↔ right.val.r a b
  unfold predicateSplit
  rw [dif_neg a.property, dif_neg b.property]
  rfl

theorem joined_equivariant_partition_saturated (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    PartitionSaturated (joinEquivariantPartitions permutation selected left right).val selected.val := by
  classical
  intro a b related
  change disjointSumPartitionRelation left.val right.val (predicateSplit selected.val a)
    (predicateSplit selected.val b) at related
  unfold predicateSplit at related
  by_cases first : selected.val a
  · rw [dif_pos first] at related
    by_cases second : selected.val b
    · exact ⟨fun _ => second, fun _ => first⟩
    · rw [dif_neg second] at related
      exact False.elim related
  · rw [dif_neg first] at related
    by_cases second : selected.val b
    · rw [dif_pos second] at related
      exact False.elim related
    · exact ⟨fun impossible => False.elim (first impossible), fun impossible => False.elim (second impossible)⟩

theorem restrict_join_equivariant_partition_left (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    equivariantPartitionRestriction (joinEquivariantPartitions permutation selected left right) selected = left :=
  Subtype.ext (setoid_relation_ext (joined_equivariant_partition_selected_relation permutation selected left right))

theorem restrict_join_equivariant_partition_right (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    equivariantPartitionRestriction (joinEquivariantPartitions permutation selected left right)
      (complementInvariantPredicate permutation selected) = right :=
  Subtype.ext (setoid_relation_ext (joined_equivariant_partition_complement_relation permutation selected left right))

theorem join_restrict_saturated_equivariant_partition {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    joinEquivariantPartitions permutation selected (equivariantPartitionRestriction partition selected)
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) = partition := by
  classical
  apply Subtype.ext
  apply setoid_relation_ext
  intro a b
  change disjointSumPartitionRelation _ _ (predicateSplit selected.val a) (predicateSplit selected.val b) ↔ partition.val.r a b
  unfold predicateSplit
  by_cases first : selected.val a
  · rw [dif_pos first]
    by_cases second : selected.val b
    · rw [dif_pos second]
      exact Iff.rfl
    · rw [dif_neg second]
      exact ⟨False.elim, fun related => second ((saturated a b related).mp first)⟩
  · rw [dif_neg first]
    by_cases second : selected.val b
    · rw [dif_pos second]
      exact ⟨False.elim, fun related => first ((saturated a b related).mpr second)⟩
    · rw [dif_neg second]
      exact Iff.rfl

theorem join_restrict_anchor_orbit_partition {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) :
    joinEquivariantPartitions permutation (partitionAnchorInvariantPredicate partition anchor)
      (equivariantPartitionRestriction partition (partitionAnchorInvariantPredicate partition anchor))
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation
        (partitionAnchorInvariantPredicate partition anchor))) = partition :=
  join_restrict_saturated_equivariant_partition partition _ (anchor_orbit_partition_saturated partition anchor)

end ReducibleFlow.Formal

