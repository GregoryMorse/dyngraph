module
public import ForestConnectivity

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SelectedStrongGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧
    ∀ v, selected v → ∃ p, UniquePredecessor E p v}

/-- Optional arcs may target only unselected roots and may not be loops.
The forced forest arcs and these optional arcs have disjoint target types. -/
structure RawInverseForest (V : Type u) (selected : V → Prop) where
  forest : ParentForest V selected
  optional : V → V → Prop
  rootTargets : ∀ a b, optional a b → ¬ selected b ∧ a ≠ b

def expandedForest {selected : V → Prop} (data : RawInverseForest V selected) (a b : V) : Prop :=
  ParentForestArc data.forest a b ∨ data.optional a b

theorem expanded_forest_compatible {selected : V → Prop} (data : RawInverseForest V selected) :
    ForestCompatible (expandedForest data) data.forest := by
  intro a b chosen
  exact ⟨fun edge => edge.resolve_right (fun optional => (data.rootTargets a b optional).1 chosen), Or.inl⟩

theorem expanded_forest_loopless {selected : V → Prop} (data : RawInverseForest V selected) :
    Loopless (expandedForest data) := by
  intro v edge
  rcases edge with forced | optional
  · exact data.forest.acyclic v v forced Reach.refl
  · exact (data.rootTargets v v optional).2 rfl

theorem expanded_forest_predecessor {selected : V → Prop} (data : RawInverseForest V selected)
    {v : V} (chosen : selected v) :
    UniquePredecessor (expandedForest data) (data.forest.parent v) v := by
  refine ⟨Or.inl ⟨chosen, rfl⟩, ?_, ?_⟩
  · intro same
    exact data.forest.acyclic v v ⟨chosen, same.symm⟩ Reach.refl
  · intro x edge
    exact Or.inl ((expanded_forest_compatible data x v chosen).mp edge).2

def InverseForestValid (vertices : FiniteListing V) {selected : V → Prop}
    (data : RawInverseForest V selected) : Prop :=
  let owners := resolveForestOwners data.forest vertices
  Strong (ForestRootGraph (expandedForest data) owners) ∧
    ∀ v, SelectedForestLeaf data.forest v →
      ∃ root : ForestRoot data.forest, expandedForest data v root.val

def InverseForestFamily (vertices : FiniteListing V) (selected : V → Prop) :=
  {data : RawInverseForest V selected // InverseForestValid vertices data}

def compileInverseForest (vertices : FiniteListing V) {selected : V → Prop}
    (data : InverseForestFamily vertices selected) : SelectedStrongGraph V selected :=
  ⟨expandedForest data.val, expanded_forest_loopless data.val,
    (forest_strong_iff vertices data.val.forest (resolveForestOwners data.val.forest vertices)
      (expanded_forest_compatible data.val)).mpr data.property,
    fun v chosen => ⟨data.val.forest.parent v, expanded_forest_predecessor data.val chosen⟩⟩

noncomputable def graphPredecessors {selected : V → Prop} (graph : SelectedStrongGraph V selected) :
    SelectedPredecessors graph.val selected := by
  classical
  exact {
    parent := fun v => if chosen : selected v then Classical.choose (graph.property.2.2 v chosen) else v
    fixed := fun v root => by simp [root]
    predecessor := fun v chosen => by
      simpa only [dif_pos chosen] using Classical.choose_spec (graph.property.2.2 v chosen)
  }

noncomputable def extractRawInverseForest {selected : V → Prop}
    (proper : ∃ root, ¬ selected root) (graph : SelectedStrongGraph V selected) :
    RawInverseForest V selected where
  forest := selectedPredecessorForest (graphPredecessors graph) graph.property.1 graph.property.2.1 proper
  optional := fun a b => ¬ selected b ∧ graph.val a b
  rootTargets := fun _a b edge => ⟨edge.1, fun same => graph.property.1 b (same ▸ edge.2)⟩

theorem extract_expand_graph {selected : V → Prop} (proper : ∃ root, ¬ selected root)
    (graph : SelectedStrongGraph V selected) : expandedForest (extractRawInverseForest proper graph) = graph.val := by
  funext a b
  apply propext
  exact (forest_edges_split (selected_forest_compatible (graphPredecessors graph)
    graph.property.1 graph.property.2.1 proper) a b).symm

noncomputable def extractInverseForest (vertices : FiniteListing V) {selected : V → Prop}
    (proper : ∃ root, ¬ selected root) (graph : SelectedStrongGraph V selected) :
    InverseForestFamily vertices selected := by
  let data := extractRawInverseForest proper graph
  have strong : Strong (expandedForest data) := extract_expand_graph proper graph ▸ graph.property.2.1
  exact ⟨data, (forest_strong_iff vertices data.forest (resolveForestOwners data.forest vertices)
    (expanded_forest_compatible data)).mp strong⟩

theorem compile_extract_inverse_forest (vertices : FiniteListing V) {selected : V → Prop}
    (proper : ∃ root, ¬ selected root) (graph : SelectedStrongGraph V selected) :
    compileInverseForest vertices (extractInverseForest vertices proper graph) = graph :=
  Subtype.ext (extract_expand_graph proper graph)

theorem unique_predecessor_parent {E : V → V → Prop} {p q v : V}
    (first : UniquePredecessor E p v) (second : UniquePredecessor E q v) : p = q := by
  rcases second.2.2 p first.1 with same | removed
  · exact same
  · exact False.elim (first.2.1 removed)

theorem parent_forest_ext {selected : V → Prop} {first second : ParentForest V selected}
    (same : first.parent = second.parent) : first = second := by
  cases first
  cases second
  cases same
  rfl

theorem raw_inverse_forest_ext {selected : V → Prop} {first second : RawInverseForest V selected}
    (parents : first.forest.parent = second.forest.parent) (optional : first.optional = second.optional) : first = second := by
  have forests := parent_forest_ext parents
  cases first
  cases second
  cases forests
  cases optional
  rfl

theorem extract_compile_inverse_forest (vertices : FiniteListing V) {selected : V → Prop}
    (proper : ∃ root, ¬ selected root) (data : InverseForestFamily vertices selected) :
    extractInverseForest vertices proper (compileInverseForest vertices data) = data := by
  apply Subtype.ext
  apply raw_inverse_forest_ext
  · funext v
    change (graphPredecessors (compileInverseForest vertices data)).parent v = data.val.forest.parent v
    classical
    by_cases chosen : selected v
    · exact unique_predecessor_parent
        ((graphPredecessors (compileInverseForest vertices data)).predecessor v chosen)
        (expanded_forest_predecessor data.val chosen)
    · exact ((graphPredecessors (compileInverseForest vertices data)).fixed v chosen).trans
        (data.val.forest.fixed v chosen).symm
  · funext a b
    apply propext
    change (¬ selected b ∧ expandedForest data.val a b) ↔ data.val.optional a b
    constructor
    · intro ⟨root, edge⟩
      exact edge.resolve_left (fun forced => root forced.1)
    · intro optional
      exact ⟨(data.val.rootTargets a b optional).1, Or.inr optional⟩

noncomputable def selectedStrongGraphListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (SelectedStrongGraph V selected) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

/-- Finiteness follows from the actual graph/forest inverse maps. This
listing witnesses finite cardinality, not the production recurrence. -/
noncomputable def inverseForestListing (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (InverseForestFamily vertices selected) :=
  listingFromCover ((selectedStrongGraphListing vertices selected).elements.map (extractInverseForest vertices proper))
    (fun data => List.mem_map.mpr ⟨compileInverseForest vertices data,
      (selectedStrongGraphListing vertices selected).complete _, extract_compile_inverse_forest vertices proper data⟩)

theorem selected_graph_inverse_forest_count (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) :
    finiteCardinality ⟨selectedStrongGraphListing vertices selected⟩ =
      finiteCardinality ⟨inverseForestListing vertices selected proper⟩ :=
  cardinality_bijection _ _ (extractInverseForest vertices proper) (compileInverseForest vertices)
    (compile_extract_inverse_forest vertices proper) (extract_compile_inverse_forest vertices proper)

end ReducibleFlow.Formal

