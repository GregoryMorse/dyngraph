module
public import ForestConnectivity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {selected : V → Prop}

def ForestDescendant (forest : ParentForest V selected) (v x : V) : Prop :=
  Reach (ParentForestArc forest) v x

theorem forest_descendant_parent_iff (forest : ParentForest V selected) {v q : V}
    (chosen : selected q) (different : q ≠ v) :
    ForestDescendant forest v (forest.parent q) ↔ ForestDescendant forest v q := by
  constructor
  · intro before
    exact Reach.tail before ⟨chosen, rfl⟩
  · intro path
    cases path with
    | refl => exact False.elim (different rfl)
    | tail before edge => exact edge.2 ▸ before

theorem forest_descendant_excludes_root (forest : ParentForest V selected) {v r : V}
    (chosen : selected v) (root : ¬ selected r) : ¬ ForestDescendant forest v r := by
  intro path
  cases path with
  | refl => exact root chosen
  | tail _ edge => exact root edge.1

def PartitionRespects (R : Setoid V) (P : V → Prop) : Prop :=
  ∀ x y, R.r x y → (P x ↔ P y)

theorem merge_partition_respects {R : Setoid V} {p q : V} {P : V → Prop}
    (old : PartitionRespects R P) (pair : P p ↔ P q) :
    PartitionRespects (mergePartition R p q) P := by
  have toParent : ∀ x, MergeGroup R p q x → (P x ↔ P p) := by
    intro x group
    rcases group with atParent | atTarget
    · exact old x p atParent
    · exact (old x q atTarget).trans pair.symm
  intro x y same
  rcases same with oldSame | group
  · exact old x y oldSame
  · exact (toParent x group.1).trans (toParent y group.2).symm

/-- Every forest edge is either already contracted or its descendant
cut remains unbroken by the current original-label partition. -/
def ForestCutInvariant (forest : ParentForest V selected) (R : Setoid V) : Prop :=
  ∀ v, selected v → R.r (forest.parent v) v ∨ PartitionRespects R (ForestDescendant forest v)

theorem forest_cut_invariant_discrete (forest : ParentForest V selected) :
    ForestCutInvariant forest (discretePartition V) := by
  intro v _
  exact Or.inr (fun _ _ same => same ▸ Iff.rfl)

theorem forest_cut_invariant_merge (forest : ParentForest V selected) {R : Setoid V}
    (invariant : ForestCutInvariant forest R) {q : V} (chosen : selected q) :
    ForestCutInvariant forest (mergePartition R (forest.parent q) q) := by
  intro v picked
  rcases invariant v picked with absorbed | cut
  · exact Or.inl (Or.inl absorbed)
  · by_cases same : q = v
    · subst q
      exact Or.inl (merge_partition_pair R (forest.parent v) v)
    · exact Or.inr (merge_partition_respects cut (forest_descendant_parent_iff forest chosen same))

theorem forest_unabsorbed_target_not_root (forest : ParentForest V selected) {R : Setoid V}
    (invariant : ForestCutInvariant forest R) {v r : V} (chosen : selected v)
    (unabsorbed : ¬ R.r (forest.parent v) v) (root : ¬ selected r) : ¬ R.r r v := by
  intro same
  have cut := (invariant v chosen).resolve_left unabsorbed
  exact forest_descendant_excludes_root forest chosen root ((cut r v same).mpr Reach.refl)

end ReducibleFlow.Formal

