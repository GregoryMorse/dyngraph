module
public import GrammarChildLabels
public import AcyclicFibers

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Each proper cone is acyclic; for a non-root cone, its root can be
added back as a source. The quotient is the independently supplied
sibling-focus DAG and its fibers are the smaller child cones. -/
theorem grammar_cone_acyclic {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (x : V) :
    Acyclic (inside (grammarRelation data resolved) (ProperTreeCone data.tree x)) ∧
    (x ≠ h → Acyclic (inside (grammarRelation data resolved) (TreeCone data.tree x))) := by
  let wf := finite_acyclic_wellFounded vertices complete (acyclic_reverse data.tree.acyclic)
  apply wf.induction x
  intro p ih
  let E := inside (grammarRelation data resolved) (ProperTreeCone data.tree p)
  let label := coneChildRoot data.tree vertices complete p
  have mapping : ∀ a b, E a b → label a = label b ∨
      GrammarFocusArc (h := h) data.focus (label a) (label b) :=
    fun _ _ edge => grammar_proper_edge_labels data vertices complete resolved edge
  have fibers : ∀ c, Acyclic (inside E (fun v => label v = c)) := by
    intro c a b edge back
    have firstSpec := cone_child_root_spec data.tree vertices complete edge.2.2.1
    have child : TreeChild data.tree p c := edge.1 ▸ firstSpec.1
    have fiberSubset : ∀ v, label v = c → ProperTreeCone data.tree p v → TreeCone data.tree c v := by
      intro v same proper
      have spec := cone_child_root_spec data.tree vertices complete proper
      exact same ▸ spec.2
    have childAcyclic := (ih c ⟨child.1, child.2.symm⟩).2 child.1
    have includeFiber : ∀ u v, inside E (fun w => label w = c) u v →
        inside (grammarRelation data resolved) (TreeCone data.tree c) u v := by
      intro u v e
      exact ⟨fiberSubset u e.1 e.2.2.1, fiberSubset v e.2.1 e.2.2.2.1, e.2.2.2.2⟩
    exact childAcyclic a b (includeFiber a b edge) (reach_mono includeFiber back)
  have properAcyclic : Acyclic E := acyclic_of_acyclic_fibers label data.acyclicFocus mapping fibers
  refine ⟨properAcyclic, ?_⟩
  intro notRoot
  have noIncoming : ∀ a, ¬ inside (grammarRelation data resolved) (TreeCone data.tree p) a p := by
    intro a edge
    exact grammar_no_cone_root_incoming data vertices complete resolved notRoot edge.1 edge.2.2
  apply acyclic_add_source noIncoming
  intro a b edge back
  have includeDeleted : ∀ u v,
      deleteVertex (inside (grammarRelation data resolved) (TreeCone data.tree p)) p u v → E u v := by
    intro u v e
    exact ⟨⟨e.2.2.1, e.1⟩, ⟨e.2.2.2.1, e.2.1⟩, e.2.2.2.2⟩
  exact properAcyclic a b (includeDeleted a b edge) (reach_mono includeDeleted back)

theorem grammar_flat {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    Acyclic (deleteVertex (grammarRelation data resolved) h) := by
  have acyclic := (grammar_cone_acyclic data vertices complete resolved h).1
  intro a b edge back
  have includeDeleted : ∀ u v, deleteVertex (grammarRelation data resolved) h u v →
      inside (grammarRelation data resolved) (ProperTreeCone data.tree h) u v := by
    intro u v e
    exact ⟨⟨data.tree.flow u, e.1⟩, ⟨data.tree.flow v, e.2.1⟩, e.2.2⟩
  exact acyclic a b (includeDeleted a b edge) (reach_mono includeDeleted back)

end ReducibleFlow.Formal

