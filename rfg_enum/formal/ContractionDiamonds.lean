module
public import MergePartitions

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- If one legal pair is absorbed by merging another legal pair, the
two operations merge exactly the same cells. This includes the reciprocal
two-cycle critical pair, without requiring a chosen surviving name. -/
theorem absorbed_eligible_merge_equal {E : V → V → Prop} {R : Setoid V} {p v q w : V}
    (first : PartitionEligible E R p v) (second : PartitionEligible E R q w)
    (absorbed : (mergePartition R p v).r q w) :
    mergePartition R p v = mergePartition R q w := by
  have otherPair : (mergePartition R q w).r p v := by
    rcases absorbed with same | ⟨qGroup, wGroup⟩
    · exact False.elim (second.1.1 same)
    · rcases wGroup with wp | wv
      · rcases qGroup with qp | qv
        · exact False.elim (second.1.1 (R.trans qp (R.symm wp)))
        · exact (mergePartition R q w).trans (Or.inl (R.symm wp))
            ((mergePartition R q w).trans
              ((mergePartition R q w).symm (merge_partition_pair R q w)) (Or.inl qv))
      · have pq := partition_eligible_same_target first second (R.symm wv)
        exact (mergePartition R q w).trans (Or.inl pq)
          ((mergePartition R q w).trans (merge_partition_pair R q w) (Or.inl wv))
  apply partition_ext
  intro x y
  exact ⟨merge_partition_least R (mergePartition R q w) p v
      (fun _ _ same => Or.inl same) otherPair x y,
    merge_partition_least R (mergePartition R p v) q w
      (fun _ _ same => Or.inl same) absorbed x y⟩

/-- A second eligible vertex remains eligible after the first merge,
unless both of its endpoints were already merged together. -/
theorem partition_eligible_after_merge {E : V → V → Prop} {R : Setoid V} {p v q w : V}
    (first : PartitionEligible E R p v) (second : PartitionEligible E R q w)
    (separate : ¬ (mergePartition R p v).r q w) :
    PartitionEligible E (mergePartition R p v) q w := by
  let M := mergePartition R p v
  have wNotV : ¬ R.r w v := by
    intro same
    have pq := partition_eligible_same_target first second (R.symm same)
    exact separate (Or.inr ⟨Or.inl (R.symm pq), Or.inr same⟩)
  refine ⟨merged_partition_cross second.1 separate, ?_⟩
  intro x edge
  obtain ⟨different, a, b, ax, bw, original⟩ := edge
  have aNotW : ¬ M.r a w := fun same => different (M.trans (M.symm ax) same)
  have aNotB : ¬ R.r a b := fun same => aNotW (M.trans (Or.inl same) bw)
  have bOldW : R.r b w := by
    rcases bw with old | ⟨bGroup, wGroup⟩
    · exact old
    · rcases bGroup with bp | bv
      · rcases wGroup with wp | wv
        · exact R.trans bp (R.symm wp)
        · exact False.elim (wNotV wv)
      · have aNotV : ¬ R.r a v := fun same => aNotB (R.trans same (R.symm bv))
        have oldEdge : PartitionCross E R a v :=
          ⟨aNotV, a, b, R.refl a, bv, original⟩
        have ap := first.2 a oldEdge
        exact False.elim (aNotW (Or.inr ⟨Or.inl ap, wGroup⟩))
  have oldEdge : PartitionCross E R a w :=
    ⟨fun same => aNotW (Or.inl same), a, b, R.refl a, bOldW, original⟩
  exact M.trans (M.symm ax) (Or.inl (second.2 a oldEdge))

/-- The rewrite relation has a one-step diamond, with equality allowed
when the two first steps merge the same pair of cells. -/
theorem partition_step_diamond {E : V → V → Prop} {R S T : Setoid V}
    (left : PartitionStep E R S) (right : PartitionStep E R T) :
    S = T ∨ ∃ U, PartitionStep E S U ∧ PartitionStep E T U := by
  classical
  obtain ⟨p, v, first, rfl⟩ := left
  obtain ⟨q, w, second, rfl⟩ := right
  by_cases absorbed : (mergePartition R p v).r q w
  · exact Or.inl (absorbed_eligible_merge_equal first second absorbed)
  · have otherSeparate : ¬ (mergePartition R q w).r p v := by
      intro same
      have equal := absorbed_eligible_merge_equal second first same
      exact absorbed (equal ▸ merge_partition_pair R q w)
    exact Or.inr ⟨mergePartition (mergePartition R p v) q w,
      ⟨q, w, partition_eligible_after_merge first second absorbed, rfl⟩,
      ⟨p, v, partition_eligible_after_merge second first otherSeparate,
        merge_partition_commute R p v q w⟩⟩

theorem partition_step_path_join {E : V → V → Prop} {R S T : Setoid V}
    (step : PartitionStep E R S) (path : Reach (PartitionStep E) R T) :
    ∃ U, Reach (PartitionStep E) S U ∧ (T = U ∨ PartitionStep E T U) := by
  induction path with
  | refl => exact ⟨S, Reach.refl, Or.inr step⟩
  | @tail P T _ last ih =>
      obtain ⟨U, fromS, next⟩ := ih
      rcases next with equal | nextStep
      · subst U
        exact ⟨T, .tail fromS last, Or.inl rfl⟩
      · rcases partition_step_diamond nextStep last with equal | diamond
        · subst U
          exact ⟨T, fromS, Or.inl rfl⟩
        · obtain ⟨J, fromU, fromT⟩ := diamond
          exact ⟨J, .tail fromS fromU, Or.inr fromT⟩

/-- All finite contraction paths have a common descendant; this is
proved directly from the checked one-step diamond. -/
theorem partition_reduction_confluent {E : V → V → Prop} {R S T : Setoid V}
    (left : Reach (PartitionStep E) R S) (right : Reach (PartitionStep E) R T) :
    ∃ U, Reach (PartitionStep E) S U ∧ Reach (PartitionStep E) T U := by
  induction left with
  | refl => exact ⟨T, right, Reach.refl⟩
  | @tail P S _ last ih =>
      obtain ⟨J, fromP, fromT⟩ := ih
      obtain ⟨U, fromS, next⟩ := partition_step_path_join last fromP
      refine ⟨U, fromS, ?_⟩
      rcases next with equal | nextStep
      · subst U
        exact fromT
      · exact .tail fromT nextStep

end ReducibleFlow.Formal

