module
public import PredecessorForests

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem partition_path_coarsens {E : V → V → Prop} {R S : Setoid V}
    (path : Reach (PartitionStep E) R S) : ∀ a b, R.r a b → S.r a b := by
  induction path with
  | refl => exact fun _ _ same => same
  | tail _ step ih =>
      obtain ⟨p, v, _, rfl⟩ := step
      exact fun a b same => Or.inl (ih a b same)

theorem partition_path_eligible_or_absorbed {E : V → V → Prop} {R S : Setoid V} {p v : V}
    (eligible : PartitionEligible E R p v) (path : Reach (PartitionStep E) R S) :
    S.r p v ∨ PartitionEligible E S p v := by
  classical
  induction path with
  | refl => exact Or.inr eligible
  | @tail P S _ step ih =>
      obtain ⟨q, w, next, rfl⟩ := step
      rcases ih with absorbed | previous
      · exact Or.inl (Or.inl absorbed)
      · by_cases absorbed : (mergePartition P q w).r p v
        · exact Or.inl absorbed
        · exact Or.inr (partition_eligible_after_merge next previous absorbed)

/-- Process a finite batch of original eligible pairs. A pair already
inside a merged block is skipped; otherwise it is still a legal T2 pair.
Every merge remains inside the prescribed target partition. -/
theorem contract_eligible_batch {E : V → V → Prop} {R0 T : Setoid V}
    (selected : V → Prop) (parent : V → V)
    (eligible : ∀ v, selected v → PartitionEligible E R0 (parent v) v)
    (targetPair : ∀ v, selected v → T.r (parent v) v)
    (targets : List V) {R : Setoid V} (prior : Reach (PartitionStep E) R0 R)
    (contained : ∀ a b, R.r a b → T.r a b) :
    ∃ N, Reach (PartitionStep E) R N ∧
      (∀ a b, N.r a b → T.r a b) ∧
      ∀ v, v ∈ targets → selected v → N.r (parent v) v := by
  classical
  induction targets generalizing R with
  | nil => exact ⟨R, Reach.refl, contained, fun _ member => False.elim (List.not_mem_nil member)⟩
  | cons v targets ih =>
      by_cases chosen : selected v
      · by_cases merged : R.r (parent v) v
        · obtain ⟨N, path, inside, covered⟩ := ih prior contained
          refine ⟨N, path, inside, ?_⟩
          intro w member picked
          rcases List.mem_cons.mp member with same | tail
          · subst w
            exact partition_path_coarsens path _ _ merged
          · exact covered w tail picked
        · have current : PartitionEligible E R (parent v) v :=
            (partition_path_eligible_or_absorbed (eligible v chosen) prior).resolve_left merged
          have step : PartitionStep E R (mergePartition R (parent v) v) := ⟨parent v, v, current, rfl⟩
          have nextInside : ∀ a b, (mergePartition R (parent v) v).r a b → T.r a b :=
            merge_partition_least R T (parent v) v contained (targetPair v chosen)
          obtain ⟨N, path, inside, covered⟩ := ih (reach_trans prior (reach_edge step)) nextInside
          refine ⟨N, reach_trans (reach_edge step) path, inside, ?_⟩
          intro w member picked
          rcases List.mem_cons.mp member with same | tail
          · subst w
            exact partition_path_coarsens path _ _ (merge_partition_pair R (parent v) v)
          · exact covered w tail picked
      · obtain ⟨N, path, inside, covered⟩ := ih prior contained
        refine ⟨N, path, inside, ?_⟩
        intro w member picked
        rcases List.mem_cons.mp member with same | tail
        · exact False.elim (chosen (same ▸ picked))
        · exact covered w tail picked

theorem partition_relation_of_reach (R : Setoid V) {F : V → V → Prop}
    (edges : ∀ a b, F a b → R.r a b) {a b : V} (path : Reach F a b) : R.r a b := by
  induction path with
  | refl => exact R.refl _
  | tail _ edge ih => exact R.trans ih (edges _ _ edge)

/-- Covering all selected parent pairs recovers exactly the independent
forest's owner partition; it cannot accidentally merge distinct roots. -/
theorem covered_forest_partition {selected : V → Prop} (forest : ParentForest V selected)
    (vertices : FiniteListing V) (owners : ForestOwners forest) {N : Setoid V}
    (contained : ∀ a b, N.r a b → (forestPartition owners).r a b)
    (covered : ∀ v, selected v → N.r (forest.parent v) v) : N = forestPartition owners := by
  have toOwner : ∀ v, N.r (owners.owner v) v := fun v =>
    partition_relation_of_reach N (F := ParentForestArc forest)
      (fun a b arc => arc.2.symm ▸ covered b arc.1)
      (forest_owner_path forest vertices owners v)
  apply partition_ext
  intro a b
  refine ⟨contained a b, ?_⟩
  intro same
  change owners.owner a = owners.owner b at same
  exact N.trans (N.symm (toOwner a)) (same.symm ▸ toOwner b)

/-- The simultaneous forest quotient is reached by actual legal
unpointed T2 contractions, not just by identifying the same labels. -/
theorem selected_forest_contraction_path (vertices : FiniteListing V)
    {E : V → V → Prop} {selected : V → Prop} (data : SelectedPredecessors E selected)
    (loopless : Loopless E) (strong : Strong E) (proper : ∃ r, ¬ selected r)
    (owners : ForestOwners (selectedPredecessorForest data loopless strong proper)) :
    Reach (PartitionStep E) (discretePartition V) (forestPartition owners) := by
  let forest := selectedPredecessorForest data loopless strong proper
  have actualEligible : ∀ v, selected v → PartitionEligible E (discretePartition V) (data.parent v) v := by
    intro v chosen
    refine ⟨partition_cross_original (data.predecessor v chosen).2.1 (data.predecessor v chosen).1, ?_⟩
    intro x cross
    obtain ⟨_, a, b, ax, bv, edge⟩ := cross
    have original : E x v := ax ▸ bv ▸ edge
    have forced := selected_incoming_forced data loopless chosen original
    exact forced.2
  obtain ⟨N, path, contained, covered⟩ := contract_eligible_batch selected data.parent actualEligible
    (fun v chosen => forest_parent_same_cell owners chosen) vertices.elements
    (R := discretePartition V) Reach.refl (fun a b same => congrArg owners.owner same)
  have equal := covered_forest_partition forest vertices owners contained
    (fun v chosen => covered v (vertices.complete v) chosen)
  exact equal ▸ path

theorem selected_forest_header_iff (vertices : FiniteListing V)
    {E : V → V → Prop} {selected : V → Prop} (data : SelectedPredecessors E selected)
    (loopless : Loopless E) (strong : Strong E) (proper : ∃ r, ¬ selected r)
    (owners : ForestOwners (selectedPredecessorForest data loopless strong proper)) :
    HasUnpointedHeader E ↔ HasUnpointedHeader (PartitionGraph E (forestPartition owners)) := by
  have path := selected_forest_contraction_path vertices data loopless strong proper owners
  exact (unpointed_header_hu_iff vertices strong).trans
    ((unpointed_hu_iso_iff (discretePartitionGraphIso E loopless)).trans
      ((partition_path_header_iff vertices strong path).trans
        (unpointed_header_hu_iff (quotientListing vertices (forestPartition owners))
          (partition_graph_strong _ strong)).symm))

end ReducibleFlow.Formal

