module
public import Reversal

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Vertex restriction preserves reducibility when the actual surviving
vertex type is still a flow graph.  The deleted vertices need not be sinks. -/
theorem induced_reducible {E : V → V → Prop} {S : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (root : {v // S v}) (flow : Flow (inducedRelation E S) root)
    (valid : T1T2Collapse E root.val) : T1T2Collapse (inducedRelation E S) root := by
  have confinedFlow : FlowOn E S root.val := by
    intro v member
    exact (reach_induced_iff root ⟨v, member⟩).mp (flow ⟨v, member⟩)
  exact region_standalone_collapse vertices (fun v _ => complete v) root confinedFlow
    (hu_under_deletion (fun _ _ edge => edge.2.2) (collapse_hu valid))

/-- The sink-deletion statement is a special case of vertex restriction;
its surviving-root reachability hypothesis is retained explicitly. -/
theorem sink_deletion_reducible {E : V → V → Prop} {sink : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (_sink : ∀ v, ¬ E sink v)
    (root : {v // v ≠ sink})
    (flow : Flow (inducedRelation E (fun v => v ≠ sink)) root)
    (valid : T1T2Collapse E root.val) :
    T1T2Collapse (inducedRelation E (fun v => v ≠ sink)) root :=
  induced_reducible vertices complete root flow valid

theorem everywhere_induced_strong {E : V → V → Prop} {S : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (everywhere : ∀ root, T1T2Collapse E root)
    (survivingStrong : Strong (inducedRelation E S)) :
    ∀ root, T1T2Collapse (inducedRelation E S) root :=
  fun root => induced_reducible vertices complete root (survivingStrong root) (everywhere root.val)

/-- Return deletion is valid whenever the remaining graph is strong.
This proves the manuscript's unique-in/unique-out special case, and does
not require either degree hypothesis. -/
theorem return_deletion_everywhere {E : V → V → Prop} {r : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (everywhere : ∀ root, T1T2Collapse E root)
    (survivingStrong : Strong (inducedRelation E (fun v => v ≠ r))) :
    ∀ root, T1T2Collapse (inducedRelation E (fun v => v ≠ r)) root :=
  everywhere_induced_strong vertices complete everywhere survivingStrong

end ReducibleFlow.Formal

