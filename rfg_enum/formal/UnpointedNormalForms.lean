module
public import ContractionDiamonds
public import ProductCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {A : Type w}

theorem filtered_length_mono {xs : List A} {P Q : A → Prop}
    (included : ∀ a, Q a → P a) :
    (xs.filter (fun a => @decide (Q a) (Classical.propDecidable _))).length ≤
      (xs.filter (fun a => @decide (P a) (Classical.propDecidable _))).length := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
      by_cases qa : Q a
      · have pa := included a qa
        simpa only [List.filter_cons, qa, pa, decide_true, if_true, List.length_cons]
          using Nat.add_le_add_right ih 1
      · by_cases pa : P a
        · simp only [List.filter_cons, qa, pa, decide_true, decide_false,
            Bool.false_eq_true, if_false, if_true, List.length_cons]
          omega
        · simpa only [List.filter_cons, qa, pa, decide_false, Bool.false_eq_true, if_false] using ih

theorem filtered_length_strict {xs : List A} {P Q : A → Prop}
    (included : ∀ a, Q a → P a) (witness : ∃ a, a ∈ xs ∧ P a ∧ ¬ Q a) :
    (xs.filter (fun a => @decide (Q a) (Classical.propDecidable _))).length <
      (xs.filter (fun a => @decide (P a) (Classical.propDecidable _))).length := by
  classical
  induction xs with
  | nil => obtain ⟨a, member, _⟩ := witness; cases member
  | cons a xs ih =>
      have monotone : (xs.filter (fun x => decide (Q x))).length ≤
          (xs.filter (fun x => decide (P x))).length := filtered_length_mono included
      obtain ⟨b, member, pb, notQb⟩ := witness
      rcases List.mem_cons.mp member with same | tail
      · subst b
        have notQa : ¬ Q a := notQb
        simp only [List.filter_cons, pb, decide_true, notQa, decide_false,
          Bool.false_eq_true, if_false, if_true, List.length_cons]
        omega
      · have strict := ih ⟨b, tail, pb, notQb⟩
        by_cases qa : Q a
        · have pa := included a qa
          simpa only [List.filter_cons, qa, pa, decide_true, if_true, List.length_cons]
            using Nat.add_lt_add_right strict 1
        · by_cases pa : P a
          · simp only [List.filter_cons, qa, pa, decide_true, decide_false,
              Bool.false_eq_true, if_false, if_true, List.length_cons]
            omega
          · simpa only [List.filter_cons, qa, pa, decide_false, Bool.false_eq_true, if_false]
              using strict

/-- Number of ordered pairs of original labels in different current
cells. Each genuine contraction strictly decreases this finite rank. -/
noncomputable def partitionRank (vertices : FiniteListing V) (R : Setoid V) : Nat := by
  classical
  exact ((productListing vertices vertices).elements.filter
    (fun pair => @decide (¬ R.r pair.1 pair.2) (Classical.propDecidable _))).length

theorem partition_step_rank {E : V → V → Prop} (vertices : FiniteListing V)
    {R S : Setoid V} (step : PartitionStep E R S) :
    partitionRank vertices S < partitionRank vertices R := by
  classical
  obtain ⟨p, v, eligible, rfl⟩ := step
  unfold partitionRank
  apply filtered_length_strict
  · intro pair separate same
    exact separate (Or.inl same)
  · exact ⟨(p, v), (productListing vertices vertices).complete _, eligible.1.1,
      fun separate => separate (merge_partition_pair R p v)⟩

theorem partition_path_rank (vertices : FiniteListing V) {E : V → V → Prop}
    {R S : Setoid V} (path : Reach (PartitionStep E) R S) :
    partitionRank vertices S ≤ partitionRank vertices R := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ last ih => exact Nat.le_trans (Nat.le_of_lt (partition_step_rank vertices last)) ih

theorem partition_steps_acyclic (vertices : FiniteListing V) (E : V → V → Prop) :
    Acyclic (PartitionStep E) := by
  intro R S step back
  have strict := partition_step_rank vertices step
  have bounded := partition_path_rank vertices back
  omega

def PartitionNormal (E : V → V → Prop) (R : Setoid V) : Prop :=
  ∀ p v, ¬ PartitionEligible E R p v

theorem partition_normal_no_step {E : V → V → Prop} {R S : Setoid V}
    (normal : PartitionNormal E R) (step : PartitionStep E R S) : False := by
  obtain ⟨p, v, eligible, _⟩ := step
  exact normal p v eligible

theorem partition_normal_path {E : V → V → Prop} {R S : Setoid V}
    (normal : PartitionNormal E R) (path : Reach (PartitionStep E) R S) : R = S := by
  induction path with
  | refl => rfl
  | tail _ last ih =>
      subst_vars
      exact False.elim (partition_normal_no_step normal last)

/-- Finite termination provides an actual reachable normal partition. -/
theorem partition_normal_exists (vertices : FiniteListing V) (E : V → V → Prop)
    (R : Setoid V) : ∃ N, Reach (PartitionStep E) R N ∧ PartitionNormal E N := by
  classical
  have bounded : ∀ rank R, partitionRank vertices R = rank →
      ∃ N, Reach (PartitionStep E) R N ∧ PartitionNormal E N := by
    intro rank
    induction rank using Nat.strongRecOn with
    | ind rank ih =>
        intro R measured
        by_cases normal : PartitionNormal E R
        · exact ⟨R, Reach.refl, normal⟩
        · have next : ∃ p v, PartitionEligible E R p v := by
            apply Classical.byContradiction
            intro absent
            exact normal (fun p v eligible => absent ⟨p, v, eligible⟩)
          obtain ⟨p, v, eligible⟩ := next
          have step : PartitionStep E R (mergePartition R p v) := ⟨p, v, eligible, rfl⟩
          have smaller := partition_step_rank vertices step
          rw [measured] at smaller
          obtain ⟨N, path, terminal⟩ := ih _ smaller (mergePartition R p v) rfl
          exact ⟨N, reach_trans (reach_edge step) path, terminal⟩
  exact bounded _ R rfl

theorem partition_normal_unique {E : V → V → Prop} {R S T : Setoid V}
    (left : Reach (PartitionStep E) R S) (leftNormal : PartitionNormal E S)
    (right : Reach (PartitionStep E) R T) (rightNormal : PartitionNormal E T) : S = T := by
  obtain ⟨U, fromS, fromT⟩ := partition_reduction_confluent left right
  exact (partition_normal_path leftNormal fromS).trans (partition_normal_path rightNormal fromT).symm

/-- Uniqueness is equality of merged original-label blocks, stronger
than uniqueness up to arbitrary names for the quotient vertices. -/
theorem unpointed_unique_terminal_partition (vertices : FiniteListing V)
    (E : V → V → Prop) (R : Setoid V) :
    ∃ N, Reach (PartitionStep E) R N ∧ PartitionNormal E N ∧
      ∀ T, Reach (PartitionStep E) R T → PartitionNormal E T → T = N := by
  obtain ⟨N, path, normal⟩ := partition_normal_exists vertices E R
  exact ⟨N, path, normal, fun T toT terminal => partition_normal_unique toT terminal path normal⟩

end ReducibleFlow.Formal

