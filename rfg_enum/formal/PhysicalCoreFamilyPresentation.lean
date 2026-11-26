module
public import CanonicalPhysicalInflationExtraction

@[expose] public section

/-! Whole fixed-header/physical-mark original graphs are extracted into
surviving-label core descriptors and independent inflation data. These
presentations do not assume correctness of the assembled graph. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def OriginalMarkedStrongGraph (V : Type u) (h : V) (marks : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h ∧
    ∀ a, marks a → T1T2Collapse E a}

noncomputable def originalMarkedStrongState (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) : MarkedStrongState where
  carrier := V
  vertices := vertices
  relation := graph.val
  header := h
  marks := marks
  strong := graph.property.1
  headerValid := graph.property.2.2.1

noncomputable def physicalCoreDescriptorState (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (survivors : V → Prop) (headerIn : survivors h)
    (graph : StrongRootedGraph {a // survivors a} ⟨h, headerIn⟩) : MarkedStrongState where
  carrier := {a // survivors a}
  vertices := subtypeListing vertices survivors
  relation := graph.val
  header := ⟨h, headerIn⟩
  marks a := marks a.val
  strong := graph.property.1
  headerValid := graph.property.2.2

structure PhysicalCoreDescriptor (vertices : FiniteListing V) (h : V) (marks : V → Prop) where
  survivors : V → Prop
  headerIn : survivors h
  marksIn : ∀ a, marks a → survivors a
  graph : StrongRootedGraph {a // survivors a} ⟨h, headerIn⟩
  markedValid : ∀ a : {a // survivors a}, marks a.val → T1T2Collapse graph.val a
  shape : CoreSelfcoreShape (physicalCoreDescriptorState vertices h marks survivors headerIn graph)

noncomputable def PhysicalCoreDescriptor.state {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : MarkedStrongState :=
  physicalCoreDescriptorState vertices h marks core.survivors core.headerIn core.graph

noncomputable def originalPhysicalCoreDescriptor (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) :
    PhysicalCoreDescriptor vertices h marks := by
  let original := originalMarkedStrongState vertices h marks graph
  let core := canonicalPhysicalEntryCore original
  refine ⟨CanonicalCoreVisible original, canonical_core_header_visible original,
    (fun a marked => canonical_core_mark_visible original a marked),
    ⟨core.relation, core.strong, ?_, core.headerValid⟩, ?_, ?_⟩
  · intro a edge
    exact edge.1 rfl
  · have valid : original.AllMarksValid := graph.property.2.2.2
    exact (canonical_physical_entry_core_joint_validity original).mp valid
  · exact canonical_physical_entry_core_shape original

structure PhysicalCoreFamilyPresentation (vertices : FiniteListing V) (h : V) (marks : V → Prop) where
  core : PhysicalCoreDescriptor vertices h marks
  frame : CanonicalCoreInflationFrame core.state V
  verticesEq : frame.vertices = vertices
  entryEq : frame.entry = Subtype.val
  cells : SingleEntryInflationData core.state.relation frame.label frame.entry

noncomputable def originalPhysicalCorePresentation (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) :
    PhysicalCoreFamilyPresentation vertices h marks := by
  let original := originalMarkedStrongState vertices h marks graph
  exact ⟨originalPhysicalCoreDescriptor vertices h marks graph,
    canonicalPhysicalInflationFrame original, rfl, rfl,
    canonicalPhysicalOriginalInflationData original graph.property.2.1⟩

theorem physical_core_presentation_marks_iff {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) (a : V) :
    presentation.core.state.marks (presentation.frame.label a) ↔ marks a := by
  constructor
  · intro marked
    have singleton := canonical_inflation_frame_mark_singleton presentation.frame
      (presentation.frame.label a) marked a rfl
    rw [presentation.entryEq] at singleton
    exact singleton.symm ▸ marked
  · intro marked
    let q : {a // presentation.core.survivors a} := ⟨a, presentation.core.marksIn a marked⟩
    have same : presentation.frame.label a = q := by
      have sectionEq := presentation.frame.entry_in q
      rw [presentation.entryEq] at sectionEq
      exact sectionEq
    change marks (presentation.frame.label a).val
    rw [same]
    exact marked

/-- All source graph properties, including validity of EVERY original
physical mark, follow from the independent core and inflation data. -/
noncomputable def physicalCorePresentationGraph {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) : OriginalMarkedStrongGraph V h marks := by
  let inflated := presentation.frame.inflated presentation.cells
  have rootEq : inflated.header = h := by
    change presentation.frame.entry presentation.core.state.header = h
    rw [presentation.entryEq]
    rfl
  have markedCore : presentation.core.state.AllMarksValid := presentation.core.markedValid
  have valid := (canonical_inflation_frame_joint_validity_iff presentation.frame presentation.cells).mp markedCore
  refine ⟨inflated.relation, inflated.strong,
    single_entry_inflation_loopless presentation.cells, rootEq ▸ inflated.headerValid, ?_⟩
  intro a marked
  exact valid a ((physical_core_presentation_marks_iff presentation a).mpr marked)

theorem original_physical_core_presentation_graph_roundtrip (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) :
    physicalCorePresentationGraph (originalPhysicalCorePresentation vertices h marks graph) = graph := by
  apply Subtype.ext
  exact canonical_physical_original_inflation_reconstructs
    (originalMarkedStrongState vertices h marks graph) graph.property.2.1

end ReducibleFlow.Formal

