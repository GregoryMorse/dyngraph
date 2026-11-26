module
public import UnrootedSourcePartitionReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

theorem colored_partition_source_sign_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (partition : Setoid V) (selected : Quotient partition → Prop) :
    coloredPartitionSourceSign source partition selected =
      coloredPartitionSourceSign target (relabelSetoid labels partition)
        (transportRetainedPredicate (unrootedQuotientLabels labels partition) selected) := by
  have counts := selection_size_marked_relabel (quotientListing source partition)
    (quotientListing target (relabelSetoid labels partition)) (unrootedQuotientLabels labels partition) selected
    (transportRetainedPredicate (unrootedQuotientLabels labels partition) selected) (by
      intro block
      unfold transportRetainedPredicate
      rw [(unrootedQuotientLabels labels partition).left_inverse])
  unfold coloredPartitionSourceSign
  rw [counts]

theorem signed_colored_source_partition_term_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (ordinary correction : Nat → Int) (ku km : Nat)
    (partition : Setoid V) (selected : Quotient partition → Prop) :
    signedColoredSourcePartitionTerm source ordinary correction ku km partition selected =
      signedColoredSourcePartitionTerm target ordinary correction ku km (relabelSetoid labels partition)
        (transportRetainedPredicate (unrootedQuotientLabels labels partition) selected) := by
  unfold signedColoredSourcePartitionTerm
  rw [colored_partition_source_sign_relabel source target labels]
  apply congrArg (fun value : Int => coloredPartitionSourceSign target (relabelSetoid labels partition)
    (transportRetainedPredicate (unrootedQuotientLabels labels partition) selected) * value)
  apply weighted_sum_relabel_integer _ _ (retainedPredicateLabels (unrootedQuotientLabels labels partition))
  intro marked
  rw [signed_colored_partition_contribution_relabel source target labels ordinary correction ku km partition marked,
    colored_partition_header_number_relabel source target labels partition (unionSourceMarks marked selected)]
  rfl

theorem unrooted_split_source_marks_relabel (data : UnrootedSourceSplitRows V) :
    transportRetainedPredicate
      (unrootedQuotientLabels (predicateLabelIso data.fst).symm (disjointSumSetPartition data.snd.fst data.snd.snd))
      (disjointSumSelectedSources data.snd.fst data.snd.snd) =
        ((unrootedSourcePartitionSplitLabels V).backward data).snd := by
  funext block
  induction block using Quotient.inductionOn with
  | h vertex =>
    change disjointSumSelectedSources data.snd.fst data.snd.snd
      (Quotient.mk (disjointSumSetPartition data.snd.fst data.snd.snd) (predicateSplit data.fst vertex)) = data.fst vertex
    unfold predicateSplit
    by_cases present : data.fst vertex
    · rw [dif_pos present]
      exact propext ⟨fun _ => present, fun _ => True.intro⟩
    · rw [dif_neg present]
      exact propext ⟨False.elim, fun hit => False.elim (present hit)⟩

theorem unrooted_source_split_weight_relabel (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (ku km : Nat) (data : UnrootedSourceSplitRows V) :
    signedColoredSourcePartitionTerm vertices ordinary correction ku km
      ((unrootedSourcePartitionSplitLabels V).backward data).fst
      ((unrootedSourcePartitionSplitLabels V).backward data).snd =
        signedColoredSourcePartitionTerm
          (sumListing (subtypeListing vertices data.fst) (subtypeListing vertices (fun v => ¬ data.fst v)))
          ordinary correction ku km (disjointSumSetPartition data.snd.fst data.snd.snd)
          (disjointSumSelectedSources data.snd.fst data.snd.snd) := by
  have moved := signed_colored_source_partition_term_relabel
    (sumListing (subtypeListing vertices data.fst) (subtypeListing vertices (fun v => ¬ data.fst v))) vertices
    (predicateLabelIso data.fst).symm ordinary correction ku km
    (disjointSumSetPartition data.snd.fst data.snd.snd) (disjointSumSelectedSources data.snd.fst data.snd.snd)
  rw [unrooted_split_source_marks_relabel data] at moved
  exact moved.symm

end ReducibleFlow.Formal

