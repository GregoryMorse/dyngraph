module
public import RootedGraphBurnsideModel
public import BasicIdentities
public import RegionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem transported_relation_loopless (labels : LabelIso V V) (edges : V → V → Prop)
    (loopless : Loopless edges) : Loopless (transportedRelation labels edges) :=
  fun vertex => loopless (labels.backward vertex)

theorem transported_relation_root_source (root : V) (labels : RootFixingLabelIso root) (edges : V → V → Prop)
    (source : Source edges root) : Source (transportedRelation labels.val edges) root := by
  intro vertex incoming
  change edges (labels.val.backward vertex) (labels.val.backward root) at incoming
  rw [label_iso_backward_root labels.val labels.property] at incoming
  exact source (labels.val.backward vertex) incoming

theorem rooted_reducible_family_stable (vertices : FiniteListing V) (root : V) :
    RootedRelabelingStable root (RootedReducible root) := by
  intro labels edges valid
  have flow := iso_flow (transportedRelationIso labels.val edges) valid.1
  change Flow (transportedRelation labels.val edges) (labels.val.forward root) at flow
  rw [labels.property] at flow
  have hu := iso_hu (transportedRelationIso labels.val edges) (collapse_hu valid.2)
  change HUreducible (transportedRelation labels.val edges) (labels.val.forward root) at hu
  rw [labels.property] at hu
  exact ⟨flow, (finite_collapse_iff_hu vertices.elements vertices.complete flow).mpr hu⟩

theorem rooted_source_family_stable (vertices : FiniteListing V) (root : V) :
    RootedRelabelingStable root (RootedSource root) := by
  intro labels edges valid
  exact ⟨rooted_reducible_family_stable vertices root labels edges valid.1,
    transported_relation_root_source root labels edges valid.2⟩

theorem rooted_loopless_family_stable (root : V) (family : (V → V → Prop) → Prop)
    (stable : RootedRelabelingStable root family) :
    RootedRelabelingStable root (fun edges => Loopless edges ∧ family edges) :=
  fun labels edges valid => ⟨transported_relation_loopless labels.val edges valid.1, stable labels edges valid.2⟩

theorem strong_rooted_family_stable (vertices : FiniteListing V) (root : V) :
    RootedRelabelingStable root (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) := by
  intro labels edges valid
  exact (transportStrongRootedGraph labels.val vertices labels.property ⟨edges, valid⟩).property

theorem actual_simple_reducible_burnside_average (vertices : FiniteListing V) (root : V) :
    finiteCardinality (simple_orbits_finite vertices.elements vertices.complete root) =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges)
          labels.val).elements.length)).sum / (rootFixingLabelIsoListing vertices root).elements.length := by
  have counted := rooted_graph_family_burnside_average vertices root
    (fun edges => Loopless edges ∧ RootedReducible root edges)
    (rooted_loopless_family_stable root (RootedReducible root) (rooted_reducible_family_stable vertices root))
  exact (cardinality_from_listing (simple_orbits_finite vertices.elements vertices.complete root)
    (rootedGraphFamilyOrbitListing vertices root (fun edges => Loopless edges ∧ RootedReducible root edges))).trans counted

theorem actual_loopless_source_burnside_average (vertices : FiniteListing V) (root : V) :
    (rootedGraphFamilyOrbitListing vertices root (fun edges => Loopless edges ∧ RootedSource root edges)).elements.length =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
          labels.val).elements.length)).sum / (rootFixingLabelIsoListing vertices root).elements.length :=
  rooted_graph_family_burnside_average vertices root (fun edges => Loopless edges ∧ RootedSource root edges)
    (rooted_loopless_family_stable root (RootedSource root) (rooted_source_family_stable vertices root))

theorem actual_strong_rooted_burnside_average (vertices : FiniteListing V) (root : V) :
    (rootedGraphFamilyOrbitListing vertices root
      (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root)).elements.length =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root)
          labels.val).elements.length)).sum / (rootFixingLabelIsoListing vertices root).elements.length :=
  rooted_graph_family_burnside_average vertices root
    (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) (strong_rooted_family_stable vertices root)

end ReducibleFlow.Formal


