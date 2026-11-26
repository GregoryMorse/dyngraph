module
public import ForestContraction

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ForestRoot {selected : V → Prop} (_forest : ParentForest V selected) := {r : V // ¬ selected r}

def ForestRootGraph (E : V → V → Prop) {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (a b : ForestRoot forest) : Prop :=
  a ≠ b ∧ ∃ x, owners.owner x = a.val ∧ E x b.val

def SelectedForestLeaf {selected : V → Prop} (forest : ParentForest V selected) (v : V) : Prop :=
  selected v ∧ ∀ w, ¬ ParentForestArc forest v w

def ForestCompatible (E : V → V → Prop) {selected : V → Prop} (forest : ParentForest V selected) : Prop :=
  ∀ a b, selected b → (E a b ↔ ParentForestArc forest a b)

theorem selected_forest_compatible {E : V → V → Prop} {selected : V → Prop}
    (data : SelectedPredecessors E selected) (loopless : Loopless E) (strong : Strong E)
    (proper : ∃ r, ¬ selected r) : ForestCompatible E (selectedPredecessorForest data loopless strong proper) := by
  intro a b chosen
  exact ⟨selected_incoming_forced data loopless chosen, forced_parent_edge data⟩

theorem forest_edges_split {E : V → V → Prop} {selected : V → Prop} {forest : ParentForest V selected}
    (compatible : ForestCompatible E forest) (a b : V) :
    E a b ↔ ParentForestArc forest a b ∨ (¬ selected b ∧ E a b) := by
  classical
  constructor
  · intro edge
    by_cases chosen : selected b
    · exact Or.inl ((compatible a b chosen).mp edge)
    · exact Or.inr ⟨chosen, edge⟩
  · intro edge
    rcases edge with forced | root
    · exact (compatible a b forced.1).mpr forced
    · exact root.2

noncomputable def forestQuotientRoot {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) : Quotient (forestPartition owners) → ForestRoot forest :=
  Quotient.lift (fun v => ⟨owners.owner v, owners.root v⟩)
    (fun _ _ same => Subtype.ext same)

def forestRootQuotient {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) : Quotient (forestPartition owners) :=
  Quotient.mk (forestPartition owners) r.val

theorem forest_root_quotient_roundtrip {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) :
    forestQuotientRoot owners (forestRootQuotient owners r) = r :=
  Subtype.ext (owners.fixed r.val r.property)

theorem forest_quotient_root_roundtrip {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (v : Quotient (forestPartition owners)) :
    forestRootQuotient owners (forestQuotientRoot owners v) = v := by
  induction v using Quotient.inductionOn with
  | h v => exact Quotient.sound (owners.fixed (owners.owner v) (owners.root v))

theorem forest_quotient_root_edges {E : V → V → Prop} {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (compatible : ForestCompatible E forest)
    (a b : Quotient (forestPartition owners)) :
    PartitionGraph E (forestPartition owners) a b ↔
      ForestRootGraph E owners (forestQuotientRoot owners a) (forestQuotientRoot owners b) := by
  induction a using Quotient.inductionOn with
  | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
          rw [partition_graph_mk_iff]
          constructor
          · intro ⟨different, x, y, xa, yb, edge⟩
            have targetRoot : ¬ selected y := by
              intro chosen
              have forced := (compatible x y chosen).mp edge
              have same : owners.owner x = owners.owner y :=
                forced.2 ▸ (owners.parent y chosen).symm
              exact different (xa.symm.trans (same.trans yb))
            have yValue : y = owners.owner b := (owners.fixed y targetRoot).symm.trans yb
            have toRoot : E x (owners.owner b) := yValue ▸ edge
            exact ⟨fun same => different (congrArg Subtype.val same), x, xa, toRoot⟩
          · intro ⟨different, x, xa, edge⟩
            exact ⟨fun same => different (Subtype.ext same), x, owners.owner b, xa,
              owners.fixed (owners.owner b) (owners.root b), edge⟩

noncomputable def forestRootGraphIso {E : V → V → Prop} {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (compatible : ForestCompatible E forest) :
    GraphIso (PartitionGraph E (forestPartition owners)) (ForestRootGraph E owners) where
  forward := forestQuotientRoot owners
  backward := forestRootQuotient owners
  left_inverse := forest_quotient_root_roundtrip owners
  right_inverse := forest_root_quotient_roundtrip owners
  edge_iff := forest_quotient_root_edges owners compatible

theorem parent_forest_edges_retained {E : V → V → Prop} {selected : V → Prop} {forest : ParentForest V selected}
    (compatible : ForestCompatible E forest) : ∀ a b, ParentForestArc forest a b → E a b :=
  fun a b arc => (compatible a b arc.1).mpr arc

theorem forest_root_arc_lift {E : V → V → Prop} {selected : V → Prop} {forest : ParentForest V selected}
    (vertices : FiniteListing V) (owners : ForestOwners forest) (compatible : ForestCompatible E forest)
    {a b : ForestRoot forest} (edge : ForestRootGraph E owners a b) : Reach E a.val b.val := by
  obtain ⟨_, x, xa, original⟩ := edge
  have path := reach_mono (parent_forest_edges_retained compatible) (forest_owner_path forest vertices owners x)
  rw [xa] at path
  exact .tail path original

theorem forest_selected_leaf_exit {E : V → V → Prop} {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (compatible : ForestCompatible E forest) (strong : Strong E)
    {v : V} (leaf : SelectedForestLeaf forest v) : ∃ root : ForestRoot forest, E v root.val := by
  have helper : ∀ target, ¬ selected target → Reach E v target →
      ∃ root : ForestRoot forest, E v root.val := by
    intro target unselected path
    obtain ⟨xs, walk⟩ := reach_has_walk path
    cases walk with
    | nil => exact False.elim (unselected leaf.1)
    | @cons _ w _ _ first _ =>
        classical
        by_cases chosen : selected w
        · exact False.elim (leaf.2 w ((compatible v w chosen).mp first))
        · exact ⟨⟨w, chosen⟩, first⟩
  exact helper (owners.owner v) (owners.root v) (strong v (owners.owner v))

/-- The exact strong-connectivity condition used by the leaf-row sieve:
the root quotient must be strong, and each selected forest leaf must
send an optional edge to some unselected root (possibly its own). -/
theorem forest_strong_iff (vertices : FiniteListing V) {E : V → V → Prop}
    {selected : V → Prop} (forest : ParentForest V selected) (owners : ForestOwners forest)
    (compatible : ForestCompatible E forest) :
    Strong E ↔ Strong (ForestRootGraph E owners) ∧
      ∀ v, SelectedForestLeaf forest v → ∃ root : ForestRoot forest, E v root.val := by
  constructor
  · intro strong
    exact ⟨graph_iso_strong (forestRootGraphIso owners compatible)
      (partition_graph_strong _ strong), fun _ leaf => forest_selected_leaf_exit owners compatible strong leaf⟩
  · intro ⟨quotientStrong, leaves⟩
    have toRoot : ∀ v, ∃ root : ForestRoot forest, Reach E v root.val := by
      intro v
      obtain ⟨t, sink, path⟩ := dag_reaches_sink vertices forest.acyclic v
      have original := reach_mono (parent_forest_edges_retained compatible) path
      classical
      by_cases chosen : selected t
      · obtain ⟨root, edge⟩ := leaves t ⟨chosen, sink⟩
        exact ⟨root, .tail original edge⟩
      · exact ⟨⟨t, chosen⟩, original⟩
    intro a b
    obtain ⟨r, first⟩ := toRoot a
    let target : ForestRoot forest := ⟨owners.owner b, owners.root b⟩
    have between : Reach E r.val target.val :=
      reach_lift Subtype.val (fun _ _ edge => forest_root_arc_lift vertices owners compatible edge)
        (quotientStrong r target)
    have last := reach_mono (parent_forest_edges_retained compatible) (forest_owner_path forest vertices owners b)
    exact reach_trans first (reach_trans between last)

theorem compatible_forest_contraction_path (vertices : FiniteListing V) {E : V → V → Prop}
    {selected : V → Prop} (forest : ParentForest V selected) (owners : ForestOwners forest)
    (compatible : ForestCompatible E forest) :
    Reach (PartitionStep E) (discretePartition V) (forestPartition owners) := by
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
  obtain ⟨N, path, contained, covered⟩ := contract_eligible_batch selected forest.parent eligible
    (fun _ chosen => forest_parent_same_cell owners chosen) vertices.elements
    (R := discretePartition V) Reach.refl (fun _ _ same => congrArg owners.owner same)
  have equal := covered_forest_partition forest vertices owners contained
    (fun v chosen => covered v (vertices.complete v) chosen)
  exact equal ▸ path

/-- Existential validity transfers to the ordinary graph on unselected
roots, including its exact optional-arc source capacities. -/
theorem compatible_forest_header_iff (vertices : FiniteListing V) {E : V → V → Prop}
    {selected : V → Prop} (forest : ParentForest V selected) (owners : ForestOwners forest)
    (compatible : ForestCompatible E forest) (loopless : Loopless E) (strong : Strong E) :
    HasUnpointedHeader E ↔ HasUnpointedHeader (ForestRootGraph E owners) := by
  have path := compatible_forest_contraction_path vertices forest owners compatible
  have rootStrong : Strong (ForestRootGraph E owners) :=
    (forest_strong_iff vertices forest owners compatible).mp strong |>.1
  exact (unpointed_header_hu_iff vertices strong).trans
    ((unpointed_hu_iso_iff (discretePartitionGraphIso E loopless)).trans
      ((partition_path_header_iff vertices strong path).trans
        ((unpointed_hu_iso_iff (forestRootGraphIso owners compatible)).trans
          (unpointed_header_hu_iff (subtypeListing vertices (fun r => ¬ selected r)) rootStrong).symm)))

end ReducibleFlow.Formal

