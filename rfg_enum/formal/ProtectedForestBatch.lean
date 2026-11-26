module
public import ProtectedForestCuts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Every unselected original label survives as a root of its own
current quotient cell: no step removes the cell containing that label. -/
def RootSafePartitionStep (E : V → V → Prop) (selected : V → Prop) (R S : Setoid V) : Prop :=
  ∃ p v, PartitionEligible E R p v ∧
    (∀ r, ¬ selected r → ¬ R.r r v) ∧ S = mergePartition R p v

theorem root_safe_partition_step {E : V → V → Prop} {selected : V → Prop} {R S : Setoid V}
    (step : RootSafePartitionStep E selected R S) : PartitionStep E R S := by
  obtain ⟨p, v, eligible, _, next⟩ := step
  exact ⟨p, v, eligible, next⟩

theorem root_safe_partition_path {E : V → V → Prop} {selected : V → Prop} {R S : Setoid V}
    (path : Reach (RootSafePartitionStep E selected) R S) : Reach (PartitionStep E) R S :=
  reach_mono (fun _ _ step => root_safe_partition_step step) path

/-- The batch construction retains all descendant-cut invariants.
Thus legal merges of the selected predecessor forest can never remove
an unselected root, even when a current cell contains several labels. -/
theorem contract_root_safe_forest_batch {E : V → V → Prop} {selected : V → Prop}
    (forest : ParentForest V selected) {R0 T : Setoid V}
    (eligible : ∀ v, selected v → PartitionEligible E R0 (forest.parent v) v)
    (targetPair : ∀ v, selected v → T.r (forest.parent v) v)
    (targets : List V) {R : Setoid V} (prior : Reach (PartitionStep E) R0 R)
    (contained : ∀ a b, R.r a b → T.r a b) (cuts : ForestCutInvariant forest R) :
    ∃ N, Reach (RootSafePartitionStep E selected) R N ∧
      (∀ a b, N.r a b → T.r a b) ∧ ForestCutInvariant forest N ∧
      ∀ v, v ∈ targets → selected v → N.r (forest.parent v) v := by
  classical
  induction targets generalizing R with
  | nil => exact ⟨R, Reach.refl, contained, cuts, fun _ member => False.elim (List.not_mem_nil member)⟩
  | cons v targets ih =>
    by_cases chosen : selected v
    · by_cases merged : R.r (forest.parent v) v
      · obtain ⟨N, path, inside, finalCuts, covered⟩ := ih prior contained cuts
        refine ⟨N, path, inside, finalCuts, ?_⟩
        intro w member picked
        rcases List.mem_cons.mp member with same | tail
        · subst w
          exact partition_path_coarsens (root_safe_partition_path path) _ _ merged
        · exact covered w tail picked
      · have current := (partition_path_eligible_or_absorbed (eligible v chosen) prior).resolve_left merged
        have safe : ∀ r, ¬ selected r → ¬ R.r r v :=
          fun _ root => forest_unabsorbed_target_not_root forest cuts chosen merged root
        have step : RootSafePartitionStep E selected R (mergePartition R (forest.parent v) v) :=
          ⟨forest.parent v, v, current, safe, rfl⟩
        have nextInside := merge_partition_least R T (forest.parent v) v contained (targetPair v chosen)
        have nextCuts := forest_cut_invariant_merge forest cuts chosen
        obtain ⟨N, path, inside, finalCuts, covered⟩ :=
          ih (reach_trans prior (reach_edge (root_safe_partition_step step))) nextInside nextCuts
        refine ⟨N, reach_trans (reach_edge step) path, inside, finalCuts, ?_⟩
        intro w member picked
        rcases List.mem_cons.mp member with same | tail
        · subst w
          exact partition_path_coarsens (root_safe_partition_path path) _ _ (merge_partition_pair R _ v)
        · exact covered w tail picked
    · obtain ⟨N, path, inside, finalCuts, covered⟩ := ih prior contained cuts
      refine ⟨N, path, inside, finalCuts, ?_⟩
      intro w member picked
      rcases List.mem_cons.mp member with same | tail
      · exact False.elim (chosen (same ▸ picked))
      · exact covered w tail picked

theorem compatible_forest_root_safe_path (vertices : FiniteListing V) {E : V → V → Prop}
    {selected : V → Prop} (forest : ParentForest V selected) (owners : ForestOwners forest)
    (compatible : ForestCompatible E forest) :
    Reach (RootSafePartitionStep E selected) (discretePartition V) (forestPartition owners) := by
  have eligible : ∀ v, selected v → PartitionEligible E (discretePartition V) (forest.parent v) v := by
    intro v chosen
    have original : E (forest.parent v) v := (compatible _ _ chosen).mpr ⟨chosen, rfl⟩
    have different : forest.parent v ≠ v := fun same =>
      forest.acyclic v v ⟨chosen, same.symm⟩ Reach.refl
    refine ⟨partition_cross_original different original, ?_⟩
    intro x cross
    obtain ⟨_, a, b, ax, bv, edge⟩ := cross
    have toV : E x v := ax ▸ bv ▸ edge
    exact ((compatible x v chosen).mp toV).2
  obtain ⟨N, path, contained, _, covered⟩ :=
    contract_root_safe_forest_batch forest eligible
      (fun _ chosen => forest_parent_same_cell owners chosen) vertices.elements
      (R := discretePartition V) Reach.refl (fun _ _ same => congrArg owners.owner same)
      (forest_cut_invariant_discrete forest)
  have equal := covered_forest_partition forest vertices owners contained
    (fun v chosen => covered v (vertices.complete v) chosen)
  exact equal ▸ path

end ReducibleFlow.Formal

