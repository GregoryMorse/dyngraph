module
public import DisjointColoredPartitionWeights
public import EquivariantSaturatedPartitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def joinUnrootedSplitPartitions (selected : V → Prop)
    (left : Setoid {v // selected v}) (right : Setoid {v // ¬ selected v}) : Setoid V :=
  relabelSetoid (predicateLabelIso selected).symm (disjointSumSetPartition left right)

theorem joined_unrooted_selected_relation (selected : V → Prop)
    (left : Setoid {v // selected v}) (right : Setoid {v // ¬ selected v})
    (a b : {v // selected v}) :
    (joinUnrootedSplitPartitions selected left right).r a.val b.val ↔ left.r a b := by
  change disjointSumPartitionRelation left right (predicateSplit selected a.val) (predicateSplit selected b.val) ↔ _
  unfold predicateSplit
  rw [dif_pos a.property, dif_pos b.property]
  rfl

theorem joined_unrooted_complement_relation (selected : V → Prop)
    (left : Setoid {v // selected v}) (right : Setoid {v // ¬ selected v})
    (a b : {v // ¬ selected v}) :
    (joinUnrootedSplitPartitions selected left right).r a.val b.val ↔ right.r a b := by
  change disjointSumPartitionRelation left right (predicateSplit selected a.val) (predicateSplit selected b.val) ↔ _
  unfold predicateSplit
  rw [dif_neg a.property, dif_neg b.property]
  rfl

theorem joined_unrooted_partition_saturated (selected : V → Prop)
    (left : Setoid {v // selected v}) (right : Setoid {v // ¬ selected v}) :
    PartitionSaturated (joinUnrootedSplitPartitions selected left right) selected := by
  intro a b related
  change disjointSumPartitionRelation left right (predicateSplit selected a) (predicateSplit selected b) at related
  unfold predicateSplit at related
  by_cases first : selected a
  · rw [dif_pos first] at related
    by_cases second : selected b
    · exact ⟨fun _ => second, fun _ => first⟩
    · rw [dif_neg second] at related
      exact False.elim related
  · rw [dif_neg first] at related
    by_cases second : selected b
    · rw [dif_pos second] at related
      exact False.elim related
    · exact ⟨fun impossible => False.elim (first impossible), fun impossible => False.elim (second impossible)⟩

theorem restrict_join_unrooted_left (selected : V → Prop)
    (left : Setoid {v // selected v}) (right : Setoid {v // ¬ selected v}) :
    restrictSetPartition (joinUnrootedSplitPartitions selected left right) selected = left :=
  setoid_relation_ext (joined_unrooted_selected_relation selected left right)

theorem restrict_join_unrooted_right (selected : V → Prop)
    (left : Setoid {v // selected v}) (right : Setoid {v // ¬ selected v}) :
    restrictSetPartition (joinUnrootedSplitPartitions selected left right) (fun v => ¬ selected v) = right :=
  setoid_relation_ext (joined_unrooted_complement_relation selected left right)

theorem join_restrict_saturated_unrooted_partition (partition : Setoid V) (selected : V → Prop)
    (saturated : PartitionSaturated partition selected) :
    joinUnrootedSplitPartitions selected (restrictSetPartition partition selected)
      (restrictSetPartition partition (fun v => ¬ selected v)) = partition := by
  apply setoid_relation_ext
  intro a b
  change disjointSumPartitionRelation _ _ (predicateSplit selected a) (predicateSplit selected b) ↔ partition.r a b
  unfold predicateSplit
  by_cases first : selected a
  · rw [dif_pos first]
    by_cases second : selected b
    · rw [dif_pos second]
      exact Iff.rfl
    · rw [dif_neg second]
      exact ⟨False.elim, fun related => second ((saturated a b related).mp first)⟩
  · rw [dif_neg first]
    by_cases second : selected b
    · rw [dif_pos second]
      exact ⟨False.elim, fun related => first ((saturated a b related).mpr second)⟩
    · rw [dif_neg second]
      exact Iff.rfl

end ReducibleFlow.Formal

